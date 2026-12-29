import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ThreeQubitSingularSlice

open scoped RealInnerProductSpace

/-- In odd dimension, a continuous antipodal determinant path on a unit
semicircle meets zero. The two input matrices need not be independent. -/
theorem exists_singular_combination (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ (c • A + s • B).det = 0 := by
  let f : ℝ → ℝ := fun t => ((Real.cos t) • A + (Real.sin t) • B).det
  have hcont : Continuous f := by
    unfold f
    simp only [Matrix.det_fin_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hzero : f 0 = A.det := by simp [f]
  have hpi : f Real.pi = -A.det := by
    norm_num [f, Matrix.det_neg]
  have hmem : (0 : ℝ) ∈ f '' Set.Icc 0 Real.pi := by
    by_cases h : 0 ≤ A.det
    · apply intermediate_value_Icc' Real.pi_pos.le hcont.continuousOn
      rw [hzero, hpi]
      exact ⟨by linarith, h⟩
    · apply intermediate_value_Icc Real.pi_pos.le hcont.continuousOn
      rw [hzero, hpi]
      exact ⟨by linarith, by linarith⟩
  obtain ⟨t, _, ht⟩ := hmem
  exact ⟨Real.cos t, Real.sin t, by rw [add_comm, Real.sin_sq_add_cos_sq], ht⟩

/-- Every plane given by orthogonal unit vectors contains a unit direction
where the matrix slice of a linear tensor is singular. -/
theorem exists_singular_unit_in_plane
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : V →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ) (u v : V)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
      ‖c • u + s • v‖ = 1 ∧ (T (c • u + s • v)).det = 0 := by
  obtain ⟨c, s, hcs, hdet⟩ := exists_singular_combination (T u) (T v)
  refine ⟨c, s, hcs, ?_, ?_⟩
  · have hnorm : ‖c • u + s • v‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, hu, hv, real_inner_smul_left,
        real_inner_smul_right, huv]
      simpa [sq_abs] using hcs
    nlinarith only [hnorm, norm_nonneg (c • u + s • v)]
  · simpa using hdet

/-- Starting from two unit orthogonal vectors perpendicular to an axis, pick
two mutually orthogonal singular directions, the first perpendicular to the
axis. The third supplied vector completes the starting plane. -/
theorem exists_two_orthogonal_singular
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : V →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ) (a u v w : V)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : ⟪u, v⟫ = 0) (huw : ⟪u, w⟫ = 0) (hvw : ⟪v, w⟫ = 0)
    (hau : ⟪a, u⟫ = 0) (hav : ⟪a, v⟫ = 0) :
    ∃ z y : V, ‖z‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪a, z⟫ = 0 ∧ ⟪z, y⟫ = 0 ∧
      (T z).det = 0 ∧ (T y).det = 0 := by
  obtain ⟨c, s, hcs, hz, hzdet⟩ := exists_singular_unit_in_plane T u v hu hv huv
  let z := c • u + s • v
  let r := (-s) • u + c • v
  have hr2 : ‖r‖ ^ 2 = 1 := by
    dsimp [r]
    rw [norm_add_sq_real, norm_smul, norm_smul, hu, hv, real_inner_smul_left,
      real_inner_smul_right, huv]
    simpa [sq_abs, add_comm] using hcs
  have hr : ‖r‖ = 1 := by nlinarith only [hr2, norm_nonneg r]
  have hrw : ⟪r, w⟫ = 0 := by
    simp [r, inner_add_left, real_inner_smul_left, huw, hvw]
  have hzw : ⟪z, w⟫ = 0 := by
    simp [z, inner_add_left, real_inner_smul_left, huw, hvw]
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm, huv]
  have hzr : ⟪z, r⟫ = 0 := by
    simp [z, r, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hu, hv, huv, hvu]
    ring
  obtain ⟨d, e, _, hy, hydet⟩ := exists_singular_unit_in_plane T r w hr hw hrw
  refine ⟨z, d • r + e • w, hz, hy, ?_, ?_, hzdet, hydet⟩
  · simp [z, inner_add_right, real_inner_smul_right, hau, hav]
  · simp [inner_add_right, real_inner_smul_right, hzr, hzw]

/-- An arbitrary axis in real Euclidean three-space admits two orthogonal
unit directions with singular slices, the first perpendicular to the axis. -/
theorem exists_two_orthogonal_singular_euclidean
    (T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ)
    (a : EuclideanSpace ℝ (Fin 3)) :
    ∃ z y : EuclideanSpace ℝ (Fin 3), ‖z‖ = 1 ∧ ‖y‖ = 1 ∧
      ⟪a, z⟫ = 0 ∧ ⟪z, y⟫ = 0 ∧ (T z).det = 0 ∧ (T y).det = 0 := by
  let V := EuclideanSpace ℝ (Fin 3)
  rcases eq_or_ne a 0 with rfl | ha
  · let b := EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)
    exact exists_two_orthogonal_singular T 0 (b 0) (b 1) (b 2)
      (b.orthonormal.norm_eq_one _) (b.orthonormal.norm_eq_one _) (b.orthonormal.norm_eq_one _)
      (b.orthonormal.inner_eq_zero (by decide)) (b.orthonormal.inner_eq_zero (by decide))
      (b.orthonormal.inner_eq_zero (by decide)) (by simp) (by simp)
  · have haNorm : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    let n : V := ‖a‖⁻¹ • a
    have hn : ‖n‖ = 1 := by
      simp [n, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg a)), haNorm]
    have haEq : ‖a‖ • n = a := by simp [n, smul_smul, mul_inv_cancel₀ haNorm]
    let single : Set (Fin 3) := {2}
    have hsingle : Orthonormal ℝ (single.restrict (fun _ => n)) := by
      apply orthonormal_iff_ite.mpr
      intro i j
      have hi : i.val = 2 := Set.mem_singleton_iff.mp i.property
      have hj : j.val = 2 := Set.mem_singleton_iff.mp j.property
      have heq : i = j := Subtype.ext (hi.trans hj.symm)
      simp [heq, Set.restrict, real_inner_self_eq_norm_sq, hn]
    obtain ⟨b, hb⟩ := hsingle.exists_orthonormalBasis_extension_of_card_eq
      (by simp [V])
    have hb₂ : b 2 = n := hb 2 (by simp [single])
    have h0 : ⟪a, b 0⟫ = 0 := by
      rw [← haEq, ← hb₂, real_inner_smul_left, b.orthonormal.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0),
        mul_zero]
    have h1 : ⟪a, b 1⟫ = 0 := by
      rw [← haEq, ← hb₂, real_inner_smul_left, b.orthonormal.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1),
        mul_zero]
    exact exists_two_orthogonal_singular T a (b 0) (b 1) (b 2)
      (b.orthonormal.norm_eq_one _) (b.orthonormal.norm_eq_one _) (b.orthonormal.norm_eq_one _)
      (b.orthonormal.inner_eq_zero (by decide)) (b.orthonormal.inner_eq_zero (by decide))
      (b.orthonormal.inner_eq_zero (by decide)) h0 h1

end ThreeQubitSingularSlice

#print axioms ThreeQubitSingularSlice.exists_singular_combination
#print axioms ThreeQubitSingularSlice.exists_singular_unit_in_plane

#print axioms ThreeQubitSingularSlice.exists_two_orthogonal_singular

#print axioms ThreeQubitSingularSlice.exists_two_orthogonal_singular_euclidean
