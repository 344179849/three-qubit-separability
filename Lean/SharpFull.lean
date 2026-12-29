import SharpPair

namespace ThreeQubitPauliCoordinates

open ThreeQubitMatrixBridge
open scoped BigOperators RealInnerProductSpace

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℝ

noncomputable section

private def embed (f : Fin 3 → ℝ) : V := (WithLp.equiv 2 _).symm f

private theorem embed_inner (f : Fin 3 → ℝ) (x : V) :
    ⟪embed f, x⟫ = ∑ j, f j * x j := by
  change ⟪(WithLp.equiv 2 _).symm f, (WithLp.equiv 2 _).symm (fun i => x i)⟫ = _
  rw [EuclideanSpace.inner_piLp_equiv_symm]
  simp [dotProduct, mul_comm]

private theorem coord_unit (x : V) (hx : ‖x‖ = 1) : (∑ i, x i ^ 2) = 1 := by
  have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
  simpa [hx, Real.norm_eq_abs, sq_abs] using h.symm

private theorem bloch (x : V) (hx : ‖x‖ = 1) :
    ∃ q : QubitVector, qubitPauliMoment q = Fin.cases 1 (fun i => x i) := by
  have h := coord_unit x hx
  rw [Fin.sum_univ_three] at h
  obtain ⟨q, h0, h1, h2, h3⟩ := exists_bloch_qubit (x 0) (x 1) (x 2) h
  refine ⟨q, ?_⟩
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private def coeff (W : Witness) (z : V) (j k : Fin 4) : ℝ :=
  ∑ i : Fin 3, (pauliCoeff W (i.succ, j, k)).re * z i

private def vecA (W : Witness) (z : V) : V :=
  embed fun j => (pauliCoeff W (0, j.succ, 0)).re + coeff W z j.succ 0

private def vecB (W : Witness) (z : V) : V :=
  embed fun j => (pauliCoeff W (0, 0, j.succ)).re + coeff W z 0 j.succ

private def vecQ (W : Witness) (z : V) : V :=
  embed fun j => coeff W z j.succ 0

private def vecH (W : Witness) (z : V) : V :=
  embed fun j => coeff W z 0 j.succ

private theorem split_sum (B : Fin 4 → Fin 4 → ℝ) (x y : V) :
    (∑ j, ∑ k, B j k * (Fin.cases 1 (fun i => x i) j * Fin.cases 1 (fun i => y i) k)) =
    B 0 0 + (∑ j : Fin 3, B j.succ 0 * x j) + (∑ k : Fin 3, B 0 k.succ * y k) +
      ∑ j : Fin 3, ∑ k : Fin 3, B j.succ k.succ * (x j * y k) := by
  have sum4 (f : Fin 4 → ℝ) : (∑ i, f i) = f 0 + ∑ i : Fin 3, f i.succ := Fin.sum_univ_succ f
  simp only [sum4, Fin.cases_zero, Fin.cases_succ, one_mul, mul_one, Finset.sum_add_distrib]
  ring

private theorem form_nonneg (W : Witness) (hW : admissible W) (z x y : V)
    (hz : ‖z‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    0 ≤ 1 + ⟪siteVec W,z⟫ + ⟪vecA W z,x⟫ + ⟪vecB W z,y⟫ +
    ⟪x, Matrix.toEuclideanLin (firstSiteSliceMatrix W z) y⟫ := by
  obtain ⟨qz, hqz⟩ := bloch z hz
  obtain ⟨qx, hqx⟩ := bloch x hx
  obtain ⟨qy, hqy⟩ := bloch y hy
  have h := hW.2.1 qz qx qy
  rw [quadraticForm_firstSite_conditional W hW.1, hqx, hqy, split_sum] at h
  have h0 : qubitPauliMoment qz 0 = 1 := by rw [hqz]; rfl
  simp only [condCoeff_zero_zero W hW _ h0, condCoeff_zero_succ W _ h0,
    condCoeff_succ_zero W _ h0, condCoeff_succ_succ W _ h0] at h
  simp only [hqz, Fin.cases_succ] at h
  have hB := bilinear_eq_inner (firstSiteSliceMatrix W z) (fun i => x i) (fun i => y i)
  change _ = ⟪x, Matrix.toEuclideanLin (firstSiteSliceMatrix W z) y⟫ at hB
  rw [← hB]
  unfold vecA vecB
  rw [embed_inner, embed_inner]
  have hv : ⟪siteVec W,z⟫ = ∑ j, siteV W j * z j := embed_inner _ z
  rw [hv]
  exact h

private theorem v_bound (W : Witness) (hW : admissible W) : ‖siteVec W‖ ≤ 1 := by
  by_contra! hn
  let v := siteVec W
  have hp : 0 < ‖v‖ := lt_trans zero_lt_one hn
  let z := (-‖v‖⁻¹) • v
  have hz : ‖z‖ = 1 := by
    unfold z
    rw [norm_smul, norm_neg, norm_inv, Real.norm_eq_abs,
      abs_of_pos hp, inv_mul_cancel₀ hp.ne']
  have hs := coord_unit z hz
  have h := (abs_nonneg _).trans (firstSiteSlice_bound W hW _ _ z hs hs hs)
  have hv : ⟪v,z⟫ = ∑ j, siteV W j * z j := embed_inner _ z
  unfold firstSiteAffineCoeff at h
  rw [← hv, show z = -‖v‖⁻¹ • v from rfl, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at h
  have he : -‖v‖⁻¹ * ‖v‖^2 = -‖v‖ := by field_simp; ring
  rw [he] at h
  change 1 < ‖v‖ at hn
  linarith

private def slopeE (W : Witness) (z : V) : ℝ :=
  ∑ p : SiteCoeffIndex, ⟪siteCoeffD W p,z⟫^2

private theorem slope_split (W : Witness) (z : V) :
    slopeE W z = ‖vecQ W z‖^2 + ‖vecH W z‖^2 + firstSiteLinearSliceEnergy W z := by
  have hp (p : SiteCoeffIndex) : ⟪siteCoeffD W p,z⟫ = coeff W z p.1.1 p.1.2 :=
    embed_inner _ _
  unfold slopeE
  simp_rw [hp]
  rw [sum_siteCoeffIndex (fun p => (coeff W z p.1 p.2)^2)]
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [vecQ, vecH, embed, Real.norm_eq_abs,
    sq_abs]
  rfl

private theorem sharp_singular_axis (W : Witness) (hW : admissible W) (z : V)
    (hz : ‖z‖ = 1) (hP : (firstSiteLinearSlice W z).det = 0) :
    slopeE W z ≤ 2 - 2 * ‖siteVec W‖^2 + 3 * ⟪siteVec W,z⟫^2 := by
  apply sharp_chord (siteVec W) z hz (v_bound W hW)
  intro u l hplus hminus
  rw [slope_split]
  apply sharp_pair (1 + ⟪siteVec W,u⟫) ⟪siteVec W,z⟫ l
    (vecA W u) (vecB W u) (vecQ W z) (vecH W z)
    (firstSiteSliceMatrix W u) (firstSiteLinearSlice W z) hP
  intro t ht x y hx hy
  have hunit : ‖u + (t*l) • z‖ = 1 := by
    rcases sq_eq_one_iff.mp ht with ht|ht
    · simpa only [ht, one_mul] using hplus
    · simpa only [ht, neg_one_mul, neg_smul, sub_eq_add_neg] using hminus
  have hs := form_nonneg W hW _ x y hunit hx hy
  have hc (i j : Fin 4) :
      coeff W (u + (t*l) • z) i j = coeff W u i j + (t*l)*coeff W z i j := by
    simp only [coeff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    ring
  have ha : vecA W (u + (t*l) • z) = vecA W u + (t*l) • vecQ W z := by
    ext j
    change _ + coeff W (u + (t*l) • z) j.succ 0 =
      (_ + coeff W u j.succ 0) + (t*l) * coeff W z j.succ 0
    rw [hc, add_assoc]
  have hb : vecB W (u + (t*l) • z) = vecB W u + (t*l) • vecH W z := by
    ext j
    change _ + coeff W (u + (t*l) • z) 0 j.succ =
      (_ + coeff W u 0 j.succ) + (t*l) * coeff W z 0 j.succ
    rw [hc, add_assoc]
  have hm : firstSiteSliceMatrix W (u + (t*l) • z) =
      firstSiteSliceMatrix W u + (t*l) • firstSiteLinearSlice W z := by
    ext j k
    change _ + coeff W (u + (t*l) • z) j.succ k.succ =
      (_ + coeff W u j.succ k.succ) + (t*l) * coeff W z j.succ k.succ
    rw [hc, add_assoc]
  rw [ha, hb, hm, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] at hs
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right] at hs
  linarith only [hs]

private theorem sharp_third_axis (W : Witness) (hW : admissible W) (z : V)
    (hz : ‖z‖ = 1) :
    (∑ p : SiteCoeffIndex, siteCoeffG W p ^ 2) + slopeE W z ≤
      3 + 3 * ⟪siteVec W,z⟫^2 := by
  have h := add_le_add (firstSite_directional_norm W hW z hz)
    (firstSite_directional_norm W hW (-z) (by simpa using hz))
  simp only [inner_neg_right, ← Finset.sum_add_distrib] at h
  have hsum (a b : ℝ) : (a+b)^2 + (a + -b)^2 = 2*a^2 + 2*b^2 := by ring
  simp only [hsum, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  unfold slopeE
  linarith only [h]

theorem sharp_full (W : Witness) (hW : admissible W) : matrixEnergy W ≤ 7 := by
  obtain ⟨b, _, hd0, hd1, _, _⟩ := exists_firstSite_singular_basis W
  have h0 := sharp_singular_axis W hW (b 0) (b.orthonormal.norm_eq_one 0) hd0
  have h1 := sharp_singular_axis W hW (b 1) (b.orthonormal.norm_eq_one 1) hd1
  have h2 := sharp_third_axis W hW (b 2) (b.orthonormal.norm_eq_one 2)
  have hD : (∑ i, slopeE W (b i)) = twoBodyEnergy W - pair23 W + threeBodyEnergy W := by
    unfold slopeE
    rw [Finset.sum_comm, ← siteCoeffD_sq_sum]
    apply Finset.sum_congr rfl
    intro p _
    simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm (b _) (siteCoeffD W p)]
      using b.sum_sq_norm_inner (siteCoeffD W p)
  have hv := firstSite_one_body_eq_sum_projections W b
  rw [Fin.sum_univ_three] at hD hv
  rw [siteCoeffG_sq_sum] at h2
  rw [matrixEnergy_eq_sectors hW]
  linarith only [h0, h1, h2, hD, hv, siteVec_norm_sq W]

theorem sharp_trace (W : Witness) (hW : admissible W) :
    (Matrix.trace (W * W)).re ≤ 64 := by
  have h := sharp_full W hW
  have ht : (Matrix.trace W).re = 8 := by rw [hW.2.2]; norm_num
  rw [matrixEnergy_eq_trace hW.1, ht] at h
  linarith only [h]

theorem sharp_greatest : IsGreatest (matrixEnergy '' {W | admissible W}) 7 := by
  constructor
  · exact ⟨cornerWitness, cornerWitness_admissible, cornerWitness_energy⟩
  · rintro _ ⟨W,hW,rfl⟩
    exact sharp_full W hW

end
end ThreeQubitPauliCoordinates

#print axioms ThreeQubitPauliCoordinates.sharp_full

#print axioms ThreeQubitPauliCoordinates.sharp_trace
#print axioms ThreeQubitPauliCoordinates.sharp_greatest

