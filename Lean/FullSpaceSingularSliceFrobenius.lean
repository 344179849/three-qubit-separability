import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith

namespace ThreeQubitSingularSlice

open scoped BigOperators RealInnerProductSpace

local notation "V" => EuclideanSpace ℝ (Fin 3)

private theorem sum_inner_sq (b : OrthonormalBasis (Fin 3) ℝ V) (x : V) :
    (∑ i, ⟪b i, x⟫ ^ 2) = ‖x‖ ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner x

/-- The sum of squared column norms of a real linear map is independent of the
orthonormal basis on its domain. -/
theorem sum_sq_norm_map_basis_eq (A : V →ₗ[ℝ] V)
    (b d : OrthonormalBasis (Fin 3) ℝ V) :
    (∑ i, ‖A (b i)‖ ^ 2) = ∑ i, ‖A (d i)‖ ^ 2 := by
  have h (e : OrthonormalBasis (Fin 3) ℝ V) :
      (∑ i, ‖A (e i)‖ ^ 2) = ∑ j, ‖LinearMap.adjoint A (d j)‖ ^ 2 := by
    calc
      _ = ∑ i, ∑ j, ⟪d j, A (e i)⟫ ^ 2 := by simp only [sum_inner_sq]
      _ = ∑ j, ∑ i, ⟪e i, LinearMap.adjoint A (d j)⟫ ^ 2 := by
        rw [Finset.sum_comm]
        simp only [LinearMap.adjoint_inner_right, real_inner_comm]
      _ = _ := by simp only [sum_inner_sq]
  exact (h b).trans (h d).symm

/-- With a unit vector in the kernel, only two columns can contribute to the
Frobenius bound even when the stated basis is not adapted to the kernel. -/
theorem sum_sq_norm_map_le_two_of_unit_kernel (A : V →ₗ[ℝ] V)
    (d : OrthonormalBasis (Fin 3) ℝ V) (q : V) (L : ℝ)
    (hq : ‖q‖ = 1) (hker : A q = 0) (hL : ∀ x : V, ‖x‖ = 1 → ‖A x‖ ≤ L) :
    (∑ i, ‖A (d i)‖ ^ 2) ≤ 2 * L ^ 2 := by
  let single : Set (Fin 3) := {2}
  have hsingle : Orthonormal ℝ (single.restrict (fun _ => q)) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    have hi : i.val = 2 := Set.mem_singleton_iff.mp i.property
    have hj : j.val = 2 := Set.mem_singleton_iff.mp j.property
    have heq : i = j := Subtype.ext (hi.trans hj.symm)
    subst j
    change ⟪q, q⟫ = if i = i then (1 : ℝ) else 0
    rw [if_pos rfl, real_inner_self_eq_norm_sq, hq, one_pow]
  obtain ⟨b, hb⟩ := hsingle.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb₂ : b 2 = q := hb 2 (by simp [single])
  have h0 := hL (b 0) (b.orthonormal.norm_eq_one 0)
  have h1 := hL (b 1) (b.orthonormal.norm_eq_one 1)
  have h0sq := (sq_le_sq₀ (norm_nonneg (A (b 0))) ((norm_nonneg _).trans h0)).mpr h0
  have h1sq := (sq_le_sq₀ (norm_nonneg (A (b 1))) ((norm_nonneg _).trans h1)).mpr h1
  rw [sum_sq_norm_map_basis_eq A d b, Fin.sum_univ_three, hb₂, hker, norm_zero]
  nlinarith only [h0sq, h1sq]

/-- All three columns may contribute for an arbitrary map. -/
theorem sum_sq_norm_map_le_three (A : V →ₗ[ℝ] V)
    (d : OrthonormalBasis (Fin 3) ℝ V) (L : ℝ)
    (hL : ∀ x : V, ‖x‖ = 1 → ‖A x‖ ≤ L) :
    (∑ i, ‖A (d i)‖ ^ 2) ≤ 3 * L ^ 2 := by
  have h (i : Fin 3) := hL (d i) (d.orthonormal.norm_eq_one i)
  have hsq (i : Fin 3) :=
    (sq_le_sq₀ (norm_nonneg (A (d i))) ((norm_nonneg _).trans (h i))).mpr (h i)
  rw [Fin.sum_univ_three]
  linarith only [hsq 0, hsq 1, hsq 2]


/-- Averaging the antipodal affine slice bounds keeps the two-body and
three-body contributions from the same witness together. -/
theorem sum_sq_norm_antipodal_le (M T : V →ₗ[ℝ] V) (p : ℝ)
    (d : OrthonormalBasis (Fin 3) ℝ V)
    (hplus : ∀ x : V, ‖x‖ = 1 → ‖(M + T) x‖ ≤ 1 + p)
    (hminus : ∀ x : V, ‖x‖ = 1 → ‖(M - T) x‖ ≤ 1 - p) :
    (∑ i, ‖M (d i)‖ ^ 2) + (∑ i, ‖T (d i)‖ ^ 2) ≤ 3 + 3 * p ^ 2 := by
  have hp := sum_sq_norm_map_le_three (M + T) d (1 + p) hplus
  have hm := sum_sq_norm_map_le_three (M - T) d (1 - p) hminus
  have hpar :
      (∑ i, ‖(M + T) (d i)‖ ^ 2) + (∑ i, ‖(M - T) (d i)‖ ^ 2) =
        2 * ((∑ i, ‖M (d i)‖ ^ 2) + (∑ i, ‖T (d i)‖ ^ 2)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.add_apply, LinearMap.sub_apply, norm_add_sq_real, norm_sub_sq_real]
    ring
  nlinarith only [hp, hm, hpar]

/-- The squared column norms of the Euclidean map equal the entrywise
Frobenius square of the matrix. -/
theorem sum_sq_norm_matrix_eq (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (∑ j, ‖Matrix.toEuclideanLin A (EuclideanSpace.basisFun (Fin 3) ℝ j)‖ ^ 2) =
      ∑ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [EuclideanSpace.basisFun_apply, Matrix.toEuclideanLin_apply, WithLp.equiv_single,
    Matrix.mulVec_single_one, PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]


/-- Combining the rank-two bounds on the two singular directions with the
antipodal bound on the third direction retains the squared second projection. -/
theorem affine_slice_energy_of_three_axes
    {a m C Fz Fy Fu py pu : ℝ}
    (hC : C = Fz + Fy + Fu) (hproj : py ^ 2 + pu ^ 2 = a)
    (hz : Fz ≤ 2 * (1 - a))
    (hy : Fy ≤ 2 * (1 - a) + 2 * py ^ 2)
    (hu : m + Fu ≤ 3 + 3 * pu ^ 2) :
    a + m + C + py ^ 2 ≤ 7 := by
  linarith only [hC, hproj, hz, hy, hu]

end ThreeQubitSingularSlice

#print axioms ThreeQubitSingularSlice.sum_sq_norm_map_basis_eq
#print axioms ThreeQubitSingularSlice.sum_sq_norm_map_le_two_of_unit_kernel
#print axioms ThreeQubitSingularSlice.sum_sq_norm_map_le_three

#print axioms ThreeQubitSingularSlice.sum_sq_norm_antipodal_le
#print axioms ThreeQubitSingularSlice.sum_sq_norm_matrix_eq

#print axioms ThreeQubitSingularSlice.affine_slice_energy_of_three_axes
