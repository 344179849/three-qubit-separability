import FullSpaceSingularSlice
import FullSpaceAffineSliceEllipse
import FullSpaceFirstSiteBudget

/-!
# M8 W-specific ellipse bridge: definitions

For fixed unit site-2/site-3 vectors `x y`, the affine slice is

`xᵀ T(z) y = b + ⟪l, z⟫`

with

`b = ∑ j k Re t_{0,j,k} x_j y_k`,
`l_i = ∑ j k Re t_{i,j,k} x_j y_k`.

This module defines `b` and `l`; the reindexing identity and the application of
`inner_sq_le_of_affine_unit_bound` are the next step.
-/

namespace ThreeQubitPauliCoordinates

open scoped RealInnerProductSpace BigOperators
open ThreeQubitMatrixBridge Matrix

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- Constant two-body part `b = xᵀ M y` of the affine slice. -/
noncomputable def firstSitePairBilin (W : Witness) (x y : Fin 3 → ℝ) : ℝ :=
  ∑ j : Fin 3, ∑ k : Fin 3,
    (pauliCoeff W (0, j.succ, k.succ)).re * (x j * y k)

/-- Vector `l` with `⟪l, z⟫ = xᵀ T₁(z) y`. -/
noncomputable def firstSiteLinearVec (W : Witness) (x y : Fin 3 → ℝ) : V :=
  (WithLp.equiv 2 _).symm
    (fun i => ∑ j : Fin 3, ∑ k : Fin 3,
      (pauliCoeff W (i.succ, j.succ, k.succ)).re * (x j * y k))

/-- Inner rearrangement: `⟪l, z⟫ = xᵀ T₁(z) y`. -/
theorem firstSiteLinearVec_inner (W : Witness) (x y : Fin 3 → ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) :
    ⟪firstSiteLinearVec W x y, z⟫ =
      ∑ j : Fin 3, ∑ k : Fin 3,
        firstSiteLinearSlice W z j k * (x j * y k) := by
  unfold firstSiteLinearVec firstSiteLinearSlice
  rw [show z = (WithLp.equiv 2 _).symm (fun i => z i) from
    ((WithLp.equiv 2 _).symm_apply_apply z).symm]
  rw [EuclideanSpace.inner_piLp_equiv_symm]
  simp only [dotProduct, star_trivial]
  calc
    (∑ i : Fin 3, z i * (∑ j : Fin 3, ∑ k : Fin 3,
        (pauliCoeff W (i.succ, j.succ, k.succ)).re * (x j * y k)))
        = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            z i * ((pauliCoeff W (i.succ, j.succ, k.succ)).re * (x j * y k)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
    _ = ∑ j : Fin 3, ∑ k : Fin 3, ∑ i : Fin 3,
            z i * ((pauliCoeff W (i.succ, j.succ, k.succ)).re * (x j * y k)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_comm]
    _ = ∑ j : Fin 3, ∑ k : Fin 3,
          (∑ i : Fin 3, (pauliCoeff W (i.succ, j.succ, k.succ)).re * z i) *
            (x j * y k) := by
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          ring
/-- From the affine slice bound to the ellipse support bound. -/
theorem firstSite_ellipse_bound (W : Witness) (hW : admissible W)
    (x y : Fin 3 → ℝ) (hx : (∑ i, x i ^ 2) = 1) (hy : (∑ i, y i ^ 2) = 1)
    (x' : EuclideanSpace ℝ (Fin 3)) :
    ⟪firstSiteLinearVec W x y, x'⟫ ^ 2 ≤
      (1 - ‖siteVec W‖ ^ 2) * ‖x'‖ ^ 2 + ⟪siteVec W, x'⟫ ^ 2 := by
  apply ThreeQubitSingularSlice.inner_sq_le_of_affine_unit_bound
    (firstSiteLinearVec W x y) (siteVec W) x' (firstSitePairBilin W x y)
  intro z hz
  have hzsum : (∑ i : Fin 3, z i ^ 2) = 1 := by
    have h : ‖z‖ ^ 2 = ∑ i : Fin 3, ‖z i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) z
    rw [hz] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hb := firstSiteSlice_bound W hW x y z hx hy hzsum
  have hleft : firstSitePairBilin W x y + ⟪firstSiteLinearVec W x y, z⟫ =
      ∑ j : Fin 3, ∑ k : Fin 3,
        firstSiteSliceMatrix W z j k * (x j * y k) := by
    rw [firstSiteLinearVec_inner]
    unfold firstSitePairBilin firstSiteSliceMatrix firstSiteLinearSlice
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hright : firstSiteAffineCoeff W z = 1 + ⟪siteVec W, z⟫ := by
    unfold firstSiteAffineCoeff siteVec
    rw [show z = (WithLp.equiv 2 _).symm (fun i => z i) from
      ((WithLp.equiv 2 _).symm_apply_apply z).symm]
    rw [EuclideanSpace.inner_piLp_equiv_symm]
    simp [dotProduct, mul_comm]
  rw [← hleft, hright] at hb
  exact hb

end ThreeQubitPauliCoordinates

#print axioms ThreeQubitPauliCoordinates.firstSiteLinearVec_inner
#print axioms ThreeQubitPauliCoordinates.firstSite_ellipse_bound
