import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection

/-!
# M7-B geometry: equal-projection frame and Parseval

This module provides the equal-projection frame and its Parseval form for the
three-body conditional coefficient bridge.

The frame is an orthonormal basis `b` with `⟪v, b i⟫ = ‖v‖ / √3` for every
`i`.  Parseval then gives `∑ i, (⟪v, b i⟫)^2 = ‖v‖^2`.
-/

open scoped RealInnerProductSpace BigOperators
open Submodule

/-- A three-dimensional orthonormal basis in which the given vector
has equal, nonnegative coordinates. -/
theorem exists_equal_projection_frame (v : EuclideanSpace ℝ (Fin 3)) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
      ∀ i, ⟪v, b i⟫ = ‖v‖ / Real.sqrt 3 := by
  let t : ℝ := ‖v‖ / Real.sqrt 3
  let p : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 _).symm (fun _ => t)
  have ht : 3 * t ^ 2 = ‖v‖ ^ 2 := by
    dsimp [t]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  have hpinner : ⟪p, p⟫ = 3 * t ^ 2 := by
    rw [show p = (WithLp.equiv 2 _).symm (fun _ => t) from rfl,
      EuclideanSpace.inner_piLp_equiv_symm]
    simp [dotProduct, Fin.sum_univ_three, pow_two]
  have hnorm : ‖p‖ = ‖v‖ := by
    have hs : ‖p‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hpinner, ht]
    nlinarith [norm_nonneg p, norm_nonneg v]
  let R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    reflection (ℝ ∙ (p - v))ᗮ
  have hR : R p = v := reflection_sub hnorm
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  refine ⟨b.map R, fun i => ?_⟩
  change ⟪v, R (b i)⟫ = t
  rw [← hR, R.inner_map_map, show b i = EuclideanSpace.single i 1 from
    EuclideanSpace.basisFun_apply (Fin 3) ℝ i, EuclideanSpace.inner_single_right]
  simp [p]

/-- Parseval form of the equal-projection frame. -/
theorem exists_equal_projection_frame_parseval (v : EuclideanSpace ℝ (Fin 3)) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
      (∀ i, ⟪v, b i⟫ = ‖v‖ / Real.sqrt 3) ∧
      (∑ i, (⟪v, b i⟫) ^ 2 = ‖v‖ ^ 2) := by
  obtain ⟨b, hb⟩ := exists_equal_projection_frame v
  refine ⟨b, hb, ?_⟩
  have h := b.sum_sq_norm_inner v
  simpa [real_inner_comm, Real.norm_eq_abs, sq_abs, mul_comm] using h

#print axioms exists_equal_projection_frame
#print axioms exists_equal_projection_frame_parseval
