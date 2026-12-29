import FullSpaceFirstSiteEvenPair
import FullSpaceSingularSliceAxis
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# M8: first-site linear Pauli slice and singular kernel directions

For the same witness `W`, this module defines the first-site affine Pauli slice

`T(z)_{jk} = Re t_{0,j,k} + ∑_i Re t_{i,j,k} z_i`

and its linear part `T₁(z)`.  The affine slice is connected to the existing
directional bound; the linear part is fed to
`exists_two_orthogonal_singular_euclidean`, producing two orthogonal unit
directions with singular linear slices, and each zero determinant is turned
into a unit kernel vector.
-/

namespace ThreeQubitPauliCoordinates

open scoped RealInnerProductSpace BigOperators
open ThreeQubitMatrixBridge Matrix

/-- Linear part of the first-site Pauli slice. -/
noncomputable def firstSiteLinearSlice (W : Witness)
    (z : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun j k => ∑ i : Fin 3, (pauliCoeff W (i.succ, j.succ, k.succ)).re * z i

/-- Affine first-site Pauli slice `T(z) = T₀ + T₁(z)`. -/
noncomputable def firstSiteSliceMatrix (W : Witness)
    (z : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun j k => (pauliCoeff W (0, j.succ, k.succ)).re +
    firstSiteLinearSlice W z j k

/-- Affine normalization `c(z) = 1 + v·z`. -/
noncomputable def firstSiteAffineCoeff (W : Witness)
    (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 + ∑ i : Fin 3, siteV W i * z i

/-- The linear part as a linear map in `z`. -/
noncomputable def firstSiteSliceLinearMap (W : Witness) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun z := firstSiteLinearSlice W z
  map_add' z₁ z₂ := by
    ext j k
    simp [firstSiteLinearSlice, Finset.sum_add_distrib, mul_add]
  map_smul' c z := by
    ext j k
    simp [firstSiteLinearSlice, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

/-- The already-proved directional slice bound, in affine slice notation. -/
theorem firstSiteSlice_bound (W : Witness) (hW : admissible W)
    (x y : Fin 3 → ℝ) (z : EuclideanSpace ℝ (Fin 3))
    (hx : (∑ i, x i ^ 2) = 1) (hy : (∑ i, y i ^ 2) = 1)
    (hz : (∑ i, z i ^ 2) = 1) :
    |∑ j : Fin 3, ∑ k : Fin 3,
      firstSiteSliceMatrix W z j k * (x j * y k)| ≤ firstSiteAffineCoeff W z := by
  simpa [firstSiteSliceMatrix, firstSiteLinearSlice, firstSiteAffineCoeff] using
    firstSite_affine_slice_bound W hW x y z hx hy hz

/-- Two orthogonal unit singular directions for the linear part of the same `W`. -/
theorem exists_singular_slice_pair (W : Witness) (a : EuclideanSpace ℝ (Fin 3)) :
    ∃ z y : EuclideanSpace ℝ (Fin 3), ‖z‖ = 1 ∧ ‖y‖ = 1 ∧
      ⟪a, z⟫ = 0 ∧ ⟪z, y⟫ = 0 ∧
      (firstSiteLinearSlice W z).det = 0 ∧ (firstSiteLinearSlice W y).det = 0 :=
  ThreeQubitSingularSlice.exists_two_orthogonal_singular_euclidean
    (firstSiteSliceLinearMap W) a

/-- A zero determinant yields a unit kernel vector. -/
theorem exists_unit_kernel_of_det_zero (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hdet : M.det = 0) :
    ∃ v : Fin 3 → ℝ, (∑ i : Fin 3, (v i) ^ 2) = 1 ∧ M *ᵥ v = 0 := by
  obtain ⟨v, hvne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hsum_pos : 0 < ∑ i : Fin 3, (v i) ^ 2 := by
    by_contra h
    push_neg at h
    have hsum0 : ∑ i : Fin 3, (v i) ^ 2 = 0 := by
      apply le_antisymm h
      exact Finset.sum_nonneg (fun i _ => sq_nonneg (v i))
    apply hvne
    funext i
    have hi : (v i) ^ 2 = 0 := by
      have hle := Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
      nlinarith only [hle, hsum0]
    exact pow_eq_zero hi
  let n : ℝ := Real.sqrt (∑ i : Fin 3, (v i) ^ 2)
  have hnpos : 0 < n := Real.sqrt_pos.2 hsum_pos
  have hn2 : n ^ 2 = ∑ i : Fin 3, (v i) ^ 2 := Real.sq_sqrt (le_of_lt hsum_pos)
  let w : Fin 3 → ℝ := fun i => v i / n
  have hw_sum : (∑ i : Fin 3, (w i) ^ 2) = 1 := by
    simp only [w, div_pow, ← Finset.sum_div, hn2]
    exact div_self (ne_of_gt hsum_pos)
  have hw_eq : w = (1 / n) • v := by
    funext i
    simp [w, div_eq_mul_inv, mul_comm]
  have hw_kernel : M *ᵥ w = 0 := by
    rw [hw_eq, Matrix.mulVec_smul, hv, smul_zero]
  exact ⟨w, hw_sum, hw_kernel⟩

/-- The full first-site singular data: two orthogonal unit directions, singular
linear slices, and unit kernel vectors for the same witness. -/
theorem exists_singular_kernel_pair (W : Witness) (a : EuclideanSpace ℝ (Fin 3)) :
    ∃ (z y : EuclideanSpace ℝ (Fin 3)) (vz vy : Fin 3 → ℝ),
      ‖z‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪a, z⟫ = 0 ∧ ⟪z, y⟫ = 0 ∧
      (firstSiteLinearSlice W z).det = 0 ∧ (firstSiteLinearSlice W y).det = 0 ∧
      (∑ i : Fin 3, (vz i) ^ 2) = 1 ∧ (∑ i : Fin 3, (vy i) ^ 2) = 1 ∧
      firstSiteLinearSlice W z *ᵥ vz = 0 ∧ firstSiteLinearSlice W y *ᵥ vy = 0 := by
  obtain ⟨z, y, hz, hy, haz, hzy, hdz, hdy⟩ := exists_singular_slice_pair W a
  obtain ⟨vz, hvz, hkz⟩ := exists_unit_kernel_of_det_zero _ hdz
  obtain ⟨vy, hvy, hky⟩ := exists_unit_kernel_of_det_zero _ hdy
  exact ⟨z, y, vz, vy, hz, hy, haz, hzy, hdz, hdy, hvz, hvy, hkz, hky⟩

end ThreeQubitPauliCoordinates

#print axioms ThreeQubitPauliCoordinates.firstSiteSlice_bound
#print axioms ThreeQubitPauliCoordinates.exists_singular_slice_pair
#print axioms ThreeQubitPauliCoordinates.exists_unit_kernel_of_det_zero
#print axioms ThreeQubitPauliCoordinates.exists_singular_kernel_pair
