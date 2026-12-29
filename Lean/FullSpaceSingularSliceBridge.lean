import FullSpaceSingularSlice
import FullSpaceSingularSliceFrobenius

/-!
# M8 bridge: bilinear slice bound to operator norm and Euclidean kernels

This module turns the first-site bilinear bound

`|∑_{j,k} T(z)_{jk} x_j y_k| ≤ 1 + v·z`

into the operator-norm bound `‖(M ± T(z)) y‖ ≤ 1 ± v·z`, and converts the unit
kernel coordinates of `T(z)` into a Euclidean unit kernel vector.

The exact signature of the elliptic estimate still to be connected is recorded
at the bottom as a comment.
-/

namespace ThreeQubitPauliCoordinates

open scoped RealInnerProductSpace BigOperators
open ThreeQubitMatrixBridge Matrix

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- Matrix bilinear form as a Euclidean inner product. -/
theorem bilinear_eq_inner (A : Matrix (Fin 3) (Fin 3) ℝ) (x y : Fin 3 → ℝ) :
    (∑ j : Fin 3, ∑ k : Fin 3, A j k * (x j * y k)) =
      ⟪(WithLp.equiv 2 _).symm x,
        Matrix.toEuclideanLin A ((WithLp.equiv 2 _).symm y)⟫ := by
  rw [Matrix.toEuclideanLin_apply_piLp_equiv_symm, EuclideanSpace.inner_piLp_equiv_symm]
  simp only [dotProduct, Matrix.mulVec]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  simp
  ring

/-- A bilinear bound for all unit vectors gives the operator-norm bound. -/
theorem norm_apply_le_of_bilinear_bound (A : V →ₗ[ℝ] V) (L : ℝ)
    (h : ∀ x y : V, ‖x‖ = 1 → ‖y‖ = 1 → |⟪x, A y⟫| ≤ L) :
    ∀ y : V, ‖y‖ = 1 → ‖A y‖ ≤ L := by
  intro y hy
  by_cases hAy : A y = 0
  · have hL : 0 ≤ L := by
      have h0 := h (EuclideanSpace.single 0 1) y
        (by simp [EuclideanSpace.norm_single]) hy
      rw [hAy, inner_zero_right, abs_zero] at h0
      exact h0
    rw [hAy, norm_zero]
    exact hL
  · have hpos : 0 < ‖A y‖ := norm_pos_iff.mpr hAy
    let x : V := (‖A y‖)⁻¹ • A y
    have hx : ‖x‖ = 1 := by
      dsimp [x]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg (A y)),
        inv_mul_cancel₀ (ne_of_gt hpos)]
    have hinner : ⟪x, A y⟫ = ‖A y‖ := by
      have hsq : (∑ i : Fin 3, (A y i)^2) = ‖A y‖^2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp [Real.norm_eq_abs, sq_abs]
      dsimp [x]
      calc
        (∑ i, A y i * (‖A y‖⁻¹ * A y i)) = ‖A y‖⁻¹ * ∑ i, (A y i)^2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = ‖A y‖⁻¹ * ‖A y‖^2 := by rw [hsq]
        _ = ‖A y‖ := by
          field_simp [ne_of_gt hpos]
          ring
    have hh := h x y hx hy
    rw [hinner, abs_of_nonneg (norm_nonneg _)] at hh
    exact hh

/-- Unit kernel coordinates become a Euclidean unit kernel vector. -/
theorem exists_euclidean_unit_kernel (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hdet : M.det = 0) :
    ∃ e : V, ‖e‖ = 1 ∧ Matrix.toEuclideanLin M e = 0 := by
  obtain ⟨v, hv, hker⟩ := exists_unit_kernel_of_det_zero M hdet
  let e : V := (WithLp.equiv 2 _).symm v
  refine ⟨e, ?_, ?_⟩
  · have hsq : ‖e‖ ^ 2 = 1 := by
      dsimp [e]
      rw [PiLp.norm_sq_eq_of_L2]
      simpa using hv
    nlinarith only [hsq, norm_nonneg e]
  · dsimp [e]
    simp [e, hker]

end ThreeQubitPauliCoordinates

#print axioms ThreeQubitPauliCoordinates.bilinear_eq_inner
#print axioms ThreeQubitPauliCoordinates.norm_apply_le_of_bilinear_bound
#print axioms ThreeQubitPauliCoordinates.exists_euclidean_unit_kernel

/-! ## Exact signature of the elliptic estimate to be connected

The three-axis algebra `affine_slice_energy_of_three_axes` consumes

`hz : Fz ≤ 2*(1-a)`,
`hy : Fy ≤ 2*(1-a) + 2*py^2`,
`hu : m + Fu ≤ 3 + 3*pu^2`,
`hproj : py^2 + pu^2 = a`, `hC : C = Fz + Fy + Fu`,

with `a = ‖v‖^2`.  The still-missing elliptic estimate is the pair of bounds
that produces `hz`, `hy` from the two singular axes and `hu` from the third
axis; this module does not assert it.
-/