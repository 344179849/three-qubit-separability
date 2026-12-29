import FullSpacePauliMoments
import FullSpaceEqualProjectionParseval

/-!
# M7-B first-site budget from the directional norm

This file reuses `site_budget_of_directional_norm` (equal-projection frame +
Parseval) and prepares the real 15 non-identity conditional coefficients of the
first site:

`g_p = condCoeff W (fun i => if i = 0 then 1 else 0) p.1 p.2`,
`D_p = (Re t_{1,p.1,p.2}, Re t_{2,p.1,p.2}, Re t_{3,p.1,p.2})`,
`v = (Re t_{1,0,0}, Re t_{2,0,0}, Re t_{3,0,0})`,

indexed by `p : Fin 4 × Fin 4` with `p ≠ (0,0)`.
-/

namespace ThreeQubitPauliCoordinates

open scoped RealInnerProductSpace BigOperators
open ThreeQubitMatrixBridge

/-- Non-identity pair index: all `(j,k) : Fin 4 × Fin 4` except `(0,0)`. -/
def SiteCoeffIndex : Type := {p : Fin 4 × Fin 4 // p ≠ (0, 0)}

instance : Fintype SiteCoeffIndex := by
  unfold SiteCoeffIndex
  infer_instance

/-- Constant part of the 15 conditional coefficients. -/
noncomputable def siteCoeffG (W : Witness) (p : SiteCoeffIndex) : ℝ :=
  condCoeff W (fun i => if i = 0 then 1 else 0) p.1.1 p.1.2

/-- Linear part of the 15 conditional coefficients. -/
noncomputable def siteCoeffD (W : Witness) (p : SiteCoeffIndex) :
    EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 _).symm
    (fun l => (pauliCoeff W (Fin.succ l, p.1.1, p.1.2)).re)

/-- First-site one-body vector `v`, embedded in `EuclideanSpace`. -/
noncomputable def siteVec (W : Witness) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 _).symm (fun l => siteV W l)

/-- Summing the directional conditional norm over an equal-projection orthonormal
basis yields the scalar budget for one station. -/
theorem site_budget_of_directional_norm {ι : Type*} [Fintype ι]
    (E : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (g : ι → ℝ)
    (D : ι → EuclideanSpace ℝ (Fin 3))
    (hNorm : ∀ z : EuclideanSpace ℝ (Fin 3), ‖z‖ = 1 →
      (∑ i, (g i + ⟪D i, z⟫)^2) ≤ 3 * (1 + ⟪v, z⟫)^2)
    (hStat : ∀ z : EuclideanSpace ℝ (Fin 3),
      2 * (∑ i, g i * ⟪D i, z⟫) = (E - 1) * ⟪v, z⟫) :
    3 * (∑ i, (g i)^2) + (∑ i, ‖D i‖^2) + (E - 7) * Real.sqrt (3 * ‖v‖^2) ≤
      9 + 3 * ‖v‖^2 := by
  obtain ⟨b, hb, hb_sq⟩ := exists_equal_projection_frame_parseval v
  have hb_norm (j : Fin 3) : ‖b j‖ = 1 := b.orthonormal.norm_eq_one j
  have hParseval (w : EuclideanSpace ℝ (Fin 3)) :
      (∑ j, ⟪w, b j⟫^2) = ‖w‖^2 := by
    simpa [real_inner_comm, Real.norm_eq_abs, sq_abs, mul_comm] using b.sum_sq_norm_inner w
  have hproj : (∑ j : Fin 3, ⟪v, b j⟫) = Real.sqrt (3 * ‖v‖^2) := by
    simp_rw [hb]
    rw [Fin.sum_univ_three, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
      Real.sqrt_sq (norm_nonneg v)]
    have hs : Real.sqrt (3 : ℝ) ≠ 0 := by positivity
    field_simp
    calc
      _ = 3 * ‖v‖ := by ring
      _ = (Real.sqrt 3)^2 * ‖v‖ := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      _ = _ := by ring
  have hpoint (j : Fin 3) :
      (∑ i, (g i)^2) + (∑ i, ⟪D i, b j⟫^2) + (E - 7) * ⟪v, b j⟫ ≤
        3 + 3 * ⟪v, b j⟫^2 := by
    have hExpand :
        (∑ i, (g i + ⟪D i, b j⟫)^2) =
          (∑ i, (g i)^2) + (∑ i, ⟪D i, b j⟫^2) + 2 * (∑ i, g i * ⟪D i, b j⟫) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have h := hNorm (b j) (hb_norm j)
    rw [hExpand, hStat] at h
    nlinarith only [h]
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) => hpoint j)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hD : (∑ j : Fin 3, ∑ i, ⟪D i, b j⟫^2) = ∑ i, ‖D i‖^2 := by
    rw [Finset.sum_comm]
    simp_rw [hParseval]
  rw [hD, hproj, hb_sq] at hsum
  norm_num at hsum ⊢
  exact hsum

theorem siteVec_norm_sq (W : Witness) : ‖siteVec W‖ ^ 2 = siteOne W := by
  unfold siteVec
  rw [PiLp.norm_sq_eq_of_L2]
  simpa [pow_two] using siteV_sq_sum W

/-- Partition the fifteen nonconstant two-site indices into their three supports. -/
theorem sum_siteCoeffIndex (f : Fin 4 × Fin 4 → ℝ) :
    (∑ p : SiteCoeffIndex, f p.1) = (∑ j : Fin 3, f (j.succ, 0)) +
      (∑ k : Fin 3, f (0, k.succ)) + (∑ j : Fin 3, ∑ k : Fin 3, f (j.succ, k.succ)) := by
  change (∑ p : {p : Fin 4 × Fin 4 // p ≠ (0, 0)}, f p.1) = _
  rw [← Finset.sum_subtype
    (Finset.univ.filter (fun p : Fin 4 × Fin 4 => p ≠ (0, 0))) (by simp) f]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp [Fin.sum_univ_succ, Fin.succ_ne_zero, Prod.mk.injEq] <;> ring

private theorem embedded_inner_eq (f : Fin 3 → ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    ⟪(WithLp.equiv 2 _).symm f, z⟫ = ∑ i : Fin 3, f i * z i := by
  change ⟪(WithLp.equiv 2 _).symm f, (WithLp.equiv 2 _).symm (fun i => z i)⟫ = _
  rw [EuclideanSpace.inner_piLp_equiv_symm]
  simp [dotProduct, mul_comm]

/-- The conditional coefficient norm gives the first-site directional estimate
for the full fifteen-component \(g+Dz\), using the same witness in every term. -/
theorem firstSite_directional_norm (W : Witness) (hW : admissible W)
    (z : EuclideanSpace ℝ (Fin 3)) (hz : ‖z‖ = 1) :
    (∑ p : SiteCoeffIndex, (siteCoeffG W p + ⟪siteCoeffD W p, z⟫)^2) ≤
      3 * (1 + ⟪siteVec W, z⟫)^2 := by
  have hz2 : (∑ i : Fin 3, (z i)^2) = 1 := by
    have h := embedded_inner_eq (fun i => z i) z
    change ⟪z,z⟫ = _ at h
    rw [real_inner_self_eq_norm_sq, hz] at h
    simpa [pow_two] using h.symm
  have hz3 : (z 0)^2 + (z 1)^2 + (z 2)^2 = 1 := by
    simpa only [Fin.sum_univ_three] using hz2
  obtain ⟨q, hq0, hq1, hq2, hq3⟩ := exists_bloch_qubit (z 0) (z 1) (z 2) hz3
  have hq (i : Fin 3) : qubitPauliMoment q i.succ = z i := by
    fin_cases i
    · exact hq1
    · exact hq2
    · exact hq3
  let B := condCoeff W (qubitPauliMoment q)
  have hb := firstSite_conditional_norm_of_blockPositive W hW.1 hW.2.1 q
  change (∑ i : Fin 3, ∑ k : Fin 3, (B k.succ i.succ)^2) +
    (∑ k : Fin 3, (B k.succ 0)^2) + (∑ i : Fin 3, (B 0 i.succ)^2) ≤ 3 * (B 0 0)^2 at hb
  have B0 : B 0 0 = 1 + ⟪siteVec W, z⟫ := by
    unfold B siteVec
    rw [condCoeff_zero_zero W hW _ hq0, embedded_inner_eq]
    simp only [hq]
  have Bp (p : SiteCoeffIndex) :
      B p.1.1 p.1.2 = siteCoeffG W p + ⟪siteCoeffD W p, z⟫ := by
    unfold B siteCoeffG siteCoeffD
    rw [embedded_inner_eq]
    simp only [condCoeff, Fin.sum_univ_succ, hq0, mul_one, Fin.succ_ne_zero, if_false,
      if_true, mul_zero, Finset.sum_const_zero, add_zero, hq]
  have hsum : (∑ p : SiteCoeffIndex, (B p.1.1 p.1.2)^2) ≤ 3 * (B 0 0)^2 := by
    rw [sum_siteCoeffIndex (fun p => (B p.1 p.2)^2)]
    rw [Finset.sum_comm] at hb
    linarith only [hb]
  simpa only [Bp, B0] using hsum

/-- The three coordinate stationarity equations give the first-site linear
stationarity identity in any real direction. -/
theorem firstSite_directional_stationarity (W : Witness) (hW : admissible W)
    (hmax : ∀ V, admissible V → matrixEnergy V ≤ matrixEnergy W)
    (z : EuclideanSpace ℝ (Fin 3)) :
    2 * (∑ p : SiteCoeffIndex, siteCoeffG W p * ⟪siteCoeffD W p, z⟫) =
      (matrixEnergy W - 1) * ⟪siteVec W, z⟫ := by
  have gCoeff (p : SiteCoeffIndex) :
      siteCoeffG W p = (pauliCoeff W (0, p.1.1, p.1.2)).re := by
    simp [siteCoeffG, condCoeff, mul_ite]
  have coord (i : Fin 3) :
      2 * (∑ p : SiteCoeffIndex, siteCoeffG W p *
        (pauliCoeff W (i.succ, p.1.1, p.1.2)).re) =
      (matrixEnergy W - 1) * siteV W i := by
    simp_rw [gCoeff]
    change 2 * (∑ p : {p : Fin 4 × Fin 4 // p ≠ (0, 0)},
      (pauliCoeff W (0, p.1.1, p.1.2)).re * (pauliCoeff W (i.succ, p.1.1, p.1.2)).re) = _
    rw [← Finset.sum_subtype
      (p := fun p : Fin 4 × Fin 4 => p ≠ (0, 0))
      (Finset.univ.filter (fun p : Fin 4 × Fin 4 => p ≠ (0, 0))) (by simp)
      (fun p => (pauliCoeff W (0, p.1, p.2)).re * (pauliCoeff W (i.succ, p.1, p.2)).re)]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hh := first_site_stationarity W hW hmax i.succ (Fin.succ_ne_zero i)
    simpa [siteV, mul_comm] using hh
  simp only [siteVec, siteCoeffD, embedded_inner_eq]
  calc
    _ = ∑ i : Fin 3, (2 * (∑ p : SiteCoeffIndex, siteCoeffG W p *
        (pauliCoeff W (i.succ, p.1.1, p.1.2)).re)) * z i := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ = _ := by simp only [coord, Finset.mul_sum, mul_assoc]

/-- The first-site budget stated directly in the witness's fifteen conditional
Pauli coefficients. -/
theorem firstSite_budget_in_coefficients (W : Witness) (hW : admissible W)
    (hmax : ∀ V, admissible V → matrixEnergy V ≤ matrixEnergy W) :
    3 * (∑ p : SiteCoeffIndex, (siteCoeffG W p)^2) + (∑ p : SiteCoeffIndex, ‖siteCoeffD W p‖^2) +
        (matrixEnergy W - 7) * Real.sqrt (3 * ‖siteVec W‖^2) ≤
      9 + 3 * ‖siteVec W‖^2 :=
  site_budget_of_directional_norm (matrixEnergy W) (siteVec W) (siteCoeffG W) (siteCoeffD W)
    (firstSite_directional_norm W hW) (firstSite_directional_stationarity W hW hmax)

private theorem sum_four (f : Fin 4 → ℝ) :
    (∑ i, f i) = f 0 + ∑ i : Fin 3, f i.succ := Fin.sum_univ_succ f

theorem siteCoeffG_sq_sum (W : Witness) :
    (∑ p : SiteCoeffIndex, (siteCoeffG W p) ^ 2) =
      oneBodyEnergy W - siteOne W + pair23 W := by
  have hG (p : SiteCoeffIndex) :
      siteCoeffG W p = (pauliCoeff W (0, p.1.1, p.1.2)).re := by
    simp [siteCoeffG, condCoeff, mul_ite]
  simp_rw [hG]
  rw [sum_siteCoeffIndex (fun p => (pauliCoeff W (0, p.1, p.2)).re ^ 2),
    oneBodyEnergy_eq_site_sectors]
  simp [siteTwo, siteThree, pair23, PauliMultiIndex, Fintype.sum_prod_type, sum_four,
    Fin.succ_ne_zero]
  ring

theorem siteCoeffD_sq_sum (W : Witness) :
    (∑ p : SiteCoeffIndex, ‖siteCoeffD W p‖ ^ 2) =
      twoBodyEnergy W - pair23 W + threeBodyEnergy W := by
  have hD (p : SiteCoeffIndex) :
      ‖siteCoeffD W p‖ ^ 2 =
        ∑ i : Fin 3, (pauliCoeff W (i.succ, p.1.1, p.1.2)).re ^ 2 := by
    unfold siteCoeffD
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]
  simp_rw [hD]
  rw [Finset.sum_comm]
  have hSplit (i : Fin 3) := sum_siteCoeffIndex (fun p =>
    (pauliCoeff W (i.succ, p.1, p.2)).re ^ 2)
  simp_rw [hSplit]
  rw [twoBodyEnergy_eq_pair_sectors]
  simp [pair12, pair13, threeBodyEnergy, sectorEnergy, Finset.sum_filter, supportSize,
    PauliMultiIndex, Fintype.sum_prod_type, sum_four, Fin.succ_ne_zero,
    Finset.sum_add_distrib]

theorem firstSite_budget_in_sectors (W : Witness) (hW : admissible W)
    (hmax : ∀ V, admissible V → matrixEnergy V ≤ matrixEnergy W) :
    3 * (oneBodyEnergy W - siteOne W + pair23 W) +
      (twoBodyEnergy W - pair23 W + threeBodyEnergy W) +
      (matrixEnergy W - 7) * Real.sqrt (3 * siteOne W) ≤ 9 + 3 * siteOne W := by
  simpa only [siteCoeffG_sq_sum, siteCoeffD_sq_sum, siteVec_norm_sq]
    using firstSite_budget_in_coefficients W hW hmax

end ThreeQubitPauliCoordinates

#print axioms ThreeQubitPauliCoordinates.site_budget_of_directional_norm
#print axioms ThreeQubitPauliCoordinates.sum_siteCoeffIndex
#print axioms ThreeQubitPauliCoordinates.firstSite_directional_norm
#print axioms ThreeQubitPauliCoordinates.firstSite_directional_stationarity
#print axioms ThreeQubitPauliCoordinates.firstSite_budget_in_coefficients
#print axioms ThreeQubitPauliCoordinates.siteVec_norm_sq
#print axioms ThreeQubitPauliCoordinates.siteCoeffG_sq_sum
#print axioms ThreeQubitPauliCoordinates.siteCoeffD_sq_sum
#print axioms ThreeQubitPauliCoordinates.firstSite_budget_in_sectors
