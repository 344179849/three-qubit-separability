import FullSpaceSliceSectorParseval
import FullSpaceSingularSliceEllipse
import FullSpaceSingularSliceBridge

namespace ThreeQubitPauliCoordinates

open ThreeQubitMatrixBridge
open scoped BigOperators RealInnerProductSpace

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℝ
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ

private theorem site_projection_eq (W : Witness) (z : V) :
    ⟪siteVec W, z⟫ = ∑ i : Fin 3, siteV W i * z i := by
  change ⟪(WithLp.equiv 2 _).symm (fun i => siteV W i),
    (WithLp.equiv 2 _).symm (fun i => z i)⟫ = _
  rw [EuclideanSpace.inner_piLp_equiv_symm]
  simp [dotProduct, mul_comm]

private theorem unit_coordinates (x : V) (hx : ‖x‖ = 1) :
    (∑ i : Fin 3, x i ^ 2) = 1 := by
  have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
  simpa [hx, Real.norm_eq_abs, sq_abs] using h.symm

private theorem slice_add_constant (W : Witness) (z : V) :
    firstSiteSliceMatrix W z = firstSiteSliceMatrix W 0 + firstSiteLinearSlice W z := by
  ext i j
  simp [firstSiteSliceMatrix, firstSiteLinearSlice, Matrix.add_apply]

private theorem affine_map_norm (W : Witness) (hW : admissible W) (z : V)
    (hz : ‖z‖ = 1) :
    ∀ y : V, ‖y‖ = 1 → ‖Matrix.toEuclideanLin (firstSiteSliceMatrix W z) y‖ ≤
      1 + ⟪siteVec W, z⟫ := by
  apply norm_apply_le_of_bilinear_bound
  intro x y hx hy
  have h := firstSiteSlice_bound W hW (fun i => x i) (fun i => y i) z
    (unit_coordinates x hx) (unit_coordinates y hy) (unit_coordinates z hz)
  rw [bilinear_eq_inner, firstSiteAffineCoeff, ← site_projection_eq] at h
  exact h

/-- The two singular axes have the rank-two Frobenius coefficient for the
ellipse bound of the same admissible Pauli witness. -/
theorem firstSite_singular_frobenius_le (W : Witness) (hW : admissible W) (z : V)
    (hz : ‖z‖ = 1) (hdet : (firstSiteLinearSlice W z).det = 0) :
    firstSiteLinearSliceEnergy W z ≤
      2 * (1 - siteOne W) + 2 * ⟪siteVec W, z⟫ ^ 2 := by
  let A : Mat := firstSiteLinearSlice W z
  let K : ℝ := 1 - siteOne W + ⟪siteVec W, z⟫ ^ 2
  have hellipse (x y : V) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
      ⟪x, Matrix.toEuclideanLin A y⟫ ^ 2 ≤ K := by
    have h := firstSite_ellipse_bound W hW (fun i => x i) (fun i => y i)
      (unit_coordinates x hx) (unit_coordinates y hy) z
    rw [firstSiteLinearVec_inner, bilinear_eq_inner, siteVec_norm_sq, hz, one_pow, mul_one] at h
    exact h
  have hK : 0 ≤ K := by
    have he : ‖stdBasis 0‖ = 1 :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one 0
    have h := hellipse (stdBasis 0) (stdBasis 0) he he
    exact (sq_nonneg _).trans h
  have hnorm : ∀ y : V, ‖y‖ = 1 → ‖Matrix.toEuclideanLin A y‖ ≤ Real.sqrt K := by
    apply norm_apply_le_of_bilinear_bound
    intro x y hx hy
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, Real.sq_sqrt hK]
    exact hellipse x y hx hy
  obtain ⟨q, hq, hker⟩ := exists_euclidean_unit_kernel A hdet
  have hsq := ThreeQubitSingularSlice.sum_sq_norm_map_le_two_of_unit_kernel
    (Matrix.toEuclideanLin A) stdBasis q (Real.sqrt K) hq hker hnorm
  rw [ThreeQubitSingularSlice.sum_sq_norm_matrix_eq, Real.sq_sqrt hK] at hsq
  change firstSiteLinearSliceEnergy W z ≤ 2 * K at hsq
  change firstSiteLinearSliceEnergy W z ≤
    2 * (1 - siteOne W + ⟪siteVec W, z⟫ ^ 2) at hsq
  linarith only [hsq]

/-- The third-axis estimate retains the complementary pair matrix by
averaging the original two antipodal affine slices. -/
theorem firstSite_antipodal_frobenius_le (W : Witness) (hW : admissible W) (z : V)
    (hz : ‖z‖ = 1) :
    pair23 W + firstSiteLinearSliceEnergy W z ≤ 3 + 3 * ⟪siteVec W, z⟫ ^ 2 := by
  let M : Mat := firstSiteSliceMatrix W 0
  let A : Mat := firstSiteLinearSlice W z
  have hplus : firstSiteSliceMatrix W z = M + A := slice_add_constant W z
  have hminus : firstSiteSliceMatrix W (-z) = M - A := by
    have hlin : firstSiteLinearSlice W (-z) = -firstSiteLinearSlice W z :=
      (firstSiteSliceLinearMap W).map_neg z
    rw [slice_add_constant, hlin, sub_eq_add_neg]
  have hnP := affine_map_norm W hW z hz
  have hnM := affine_map_norm W hW (-z) (by simpa using hz)
  rw [hplus, map_add] at hnP
  rw [hminus, map_sub, inner_neg_right, ← sub_eq_add_neg] at hnM
  have h := ThreeQubitSingularSlice.sum_sq_norm_antipodal_le
    (Matrix.toEuclideanLin M) (Matrix.toEuclideanLin A) ⟪siteVec W, z⟫ stdBasis hnP hnM
  rw [ThreeQubitSingularSlice.sum_sq_norm_matrix_eq,
    ThreeQubitSingularSlice.sum_sq_norm_matrix_eq] at h
  change (∑ i : Fin 3, ∑ j : Fin 3, (firstSiteSliceMatrix W 0 i j) ^ 2) +
    firstSiteLinearSliceEnergy W z ≤ _ at h
  rw [firstSite_pair_frobenius_eq] at h
  exact h

/-- The affine slice estimate on the first site of an admissible witness. -/
theorem firstSite_affine_energy_le (W : Witness) (hW : admissible W) :
    siteOne W + pair23 W + threeBodyEnergy W ≤ 7 :=
  firstSite_affine_energy_of_directional W
    (firstSite_singular_frobenius_le W hW) (firstSite_antipodal_frobenius_le W hW)

end ThreeQubitPauliCoordinates

namespace ThreeQubitDirectedExclusion

open ThreeQubitMatrixBridge ThreeQubitPauliCoordinates

/-- The three-site affine-slice input for any admissible witness. -/
theorem all_site_affine_energy_le (W : Witness) (hW : admissible W) (i : Fin 3) :
    siteOneBody W i + siteComplementPair W i + threeBodyEnergy W ≤ 7 :=
  all_site_affine_energy_of_first_site firstSite_affine_energy_le W hW i

end ThreeQubitDirectedExclusion

#print axioms ThreeQubitPauliCoordinates.firstSite_singular_frobenius_le
#print axioms ThreeQubitPauliCoordinates.firstSite_antipodal_frobenius_le
#print axioms ThreeQubitPauliCoordinates.firstSite_affine_energy_le
#print axioms ThreeQubitDirectedExclusion.all_site_affine_energy_le

namespace ThreeQubitDirectedExclusion

open ThreeQubitMatrixBridge ThreeQubitPauliCoordinates

/-- Directed exclusion using the stationary budget and the three affine
slice bounds derived from the actual matrix witness. -/
theorem directed_exclusion_31_4_with_matrix_slices
    (SingCompat : Witness → Fin 3 → SingularFrame → KernelVector → KernelVector → Prop)
    (W : Witness) (hW : admissible W)
    (hmax : ∀ V, admissible V → matrixEnergy V ≤ matrixEnergy W)
    (hS8 :
      ∀ (V : Witness), admissible V →
        (∀ U, admissible U → matrixEnergy U ≤ matrixEnergy V) →
        ∀ (i : Fin 3) (F : SingularFrame) (x y : KernelVector),
          SingCompat V i F x y →
          matrixEnergy V - 7 ≤ oneBodyEnergy V +
            max 0 (3 * siteOneBody V i - (matrixEnergy V - 7) * Real.sqrt (siteOneBody V i)))
    (hCompat :
      ∀ (V : Witness), admissible V →
        (∀ U, admissible U → matrixEnergy U ≤ matrixEnergy V) →
        ∀ i : Fin 3, ∃ F : SingularFrame, ∃ x : KernelVector, ∃ y : KernelVector,
          SingCompat V i F x y)
    (hFilter :
      ∀ (V : Witness), admissible V →
        (∀ U, admissible U → matrixEnergy U ≤ matrixEnergy V) →
        ∀ i : Fin 3,
          threeBodyEnergy V ≤ 7 + siteComplementPair V i - 7 * siteOneBody V i) :
    matrixEnergy W < 31 / 4 :=
  directed_exclusion_31_4_with_matrix_budget SingCompat W hW hmax hS8 hCompat hFilter
    (fun V hV _ => all_site_affine_energy_le V hV)

end ThreeQubitDirectedExclusion

#print axioms ThreeQubitDirectedExclusion.directed_exclusion_31_4_with_matrix_slices
