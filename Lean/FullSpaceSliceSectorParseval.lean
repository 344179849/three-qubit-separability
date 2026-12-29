import FullSpaceSingularSlice
import FullSpaceSingularSliceFrobenius
import FullSpacePauliStationaryBudget

namespace ThreeQubitPauliCoordinates

open scoped BigOperators RealInnerProductSpace
open ThreeQubitMatrixBridge

local notation "V" => EuclideanSpace ℝ (Fin 3)

private theorem sum_four_sector (f : Fin 4 → ℝ) :
    (∑ i, f i) = f 0 + ∑ i : Fin 3, f i.succ := Fin.sum_univ_succ f

/-- Entrywise Frobenius energy of a pure Pauli slice. -/
noncomputable def firstSiteLinearSliceEnergy (W : Witness) (z : V) : ℝ :=
  ∑ j : Fin 3, ∑ k : Fin 3, (firstSiteLinearSlice W z j k) ^ 2

/-- The constant part of the affine slice has exactly the complementary
two-body energy of the same witness. -/
theorem firstSite_pair_frobenius_eq (W : Witness) :
    (∑ j : Fin 3, ∑ k : Fin 3, (firstSiteSliceMatrix W 0 j k) ^ 2) = pair23 W := by
  simp [firstSiteSliceMatrix, firstSiteLinearSlice, pair23, PauliMultiIndex,
    Fintype.sum_prod_type, sum_four_sector, Fin.succ_ne_zero]

/-- For each pair of output indices, the three slice values along any
orthonormal basis have the energy of the three original Pauli coefficients. -/
private theorem firstSite_entry_parseval (W : Witness)
    (b : OrthonormalBasis (Fin 3) ℝ V) (j k : Fin 3) :
    (∑ i : Fin 3, (firstSiteLinearSlice W (b i) j k) ^ 2) =
      ∑ i : Fin 3, (pauliCoeff W (i.succ, j.succ, k.succ)).re ^ 2 := by
  let v : V := (WithLp.equiv 2 _).symm
    (fun i : Fin 3 => (pauliCoeff W (i.succ, j.succ, k.succ)).re)
  have hv : ‖v‖ ^ 2 = ∑ i : Fin 3, (pauliCoeff W (i.succ, j.succ, k.succ)).re ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [v, Real.norm_eq_abs, sq_abs]
  have h (i : Fin 3) : ⟪b i, v⟫ = firstSiteLinearSlice W (b i) j k := by
    rw [real_inner_comm]
    change ⟪(WithLp.equiv 2 _).symm
      (fun l : Fin 3 => (pauliCoeff W (l.succ, j.succ, k.succ)).re),
      (WithLp.equiv 2 _).symm (fun l => b i l)⟫ = _
    rw [EuclideanSpace.inner_piLp_equiv_symm]
    simp [firstSiteLinearSlice, dotProduct, mul_comm]
  simpa only [Real.norm_eq_abs, sq_abs, h, hv] using b.sum_sq_norm_inner v

/-- The three orthonormal directions recover the three-body energy exactly. -/
theorem firstSite_three_body_eq_sum_slices (W : Witness)
    (b : OrthonormalBasis (Fin 3) ℝ V) :
    (∑ i : Fin 3, firstSiteLinearSliceEnergy W (b i)) = threeBodyEnergy W := by
  unfold firstSiteLinearSliceEnergy
  rw [Finset.sum_comm]
  calc
    _ = ∑ j : Fin 3, ∑ k : Fin 3, ∑ i : Fin 3, (firstSiteLinearSlice W (b i) j k) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = ∑ j : Fin 3, ∑ k : Fin 3, ∑ i : Fin 3,
        (pauliCoeff W (i.succ, j.succ, k.succ)).re ^ 2 := by
      simp_rw [firstSite_entry_parseval]
    _ = _ := by
      simp [threeBodyEnergy, sectorEnergy, Finset.sum_filter, supportSize,
        PauliMultiIndex, Fintype.sum_prod_type, sum_four_sector, Fin.succ_ne_zero]
      calc
        _ = ∑ j : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3,
            (pauliCoeff W (i.succ, j.succ, k.succ)).re ^ 2 := by
          apply Finset.sum_congr rfl
          intro j _
          exact Finset.sum_comm
        _ = _ := Finset.sum_comm


/-- The same orthonormal basis resolves the first-site one-body norm. -/
theorem firstSite_one_body_eq_sum_projections (W : Witness)
    (b : OrthonormalBasis (Fin 3) ℝ V) :
    (∑ i : Fin 3, ⟪siteVec W, b i⟫ ^ 2) = siteOne W := by
  simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm (b _) (siteVec W), siteVec_norm_sq]
    using b.sum_sq_norm_inner (siteVec W)

/-- Complete two chosen real orthogonal unit vectors in their given order. -/
theorem exists_basis_extending_singular_pair (z y : V)
    (hz : ‖z‖ = 1) (hy : ‖y‖ = 1) (hzy : ⟪z, y⟫ = 0) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ V, b 0 = z ∧ b 1 = y := by
  let s : Set (Fin 3) := {i | i = 0 ∨ i = 1}
  let v : Fin 3 → V := fun i => if i = 0 then z else y
  have hs : Orthonormal ℝ (s.restrict v) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    have hi : i.val = 0 ∨ i.val = 1 := i.property
    have hj : j.val = 0 ∨ j.val = 1 := j.property
    have hrev : ⟪y, z⟫ = 0 := by rw [real_inner_comm, hzy]
    change ⟪v i.val, v j.val⟫ = if i = j then (1 : ℝ) else 0
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · have hij : i = j := Subtype.ext (hi.trans hj.symm)
      simp only [hi, hj, v, if_pos rfl, if_pos hij]
      rw [real_inner_self_eq_norm_sq, hz, one_pow]
    · have hij : i ≠ j := by
        intro heq
        have hv := congrArg Subtype.val heq
        rw [hi, hj] at hv
        exact (by decide : (0 : Fin 3) ≠ 1) hv
      simp [hi, hj, v, hij, hzy]
    · have hij : i ≠ j := by
        intro heq
        have hv := congrArg Subtype.val heq
        rw [hi, hj] at hv
        exact (by decide : (1 : Fin 3) ≠ 0) hv
      simp [hi, hj, v, hij, hrev]
    · have hij : i = j := Subtype.ext (hi.trans hj.symm)
      simp only [hi, hj, v, if_neg (by decide : (1 : Fin 3) ≠ 0), if_pos hij]
      rw [real_inner_self_eq_norm_sq, hy, one_pow]
  obtain ⟨b, hb⟩ := hs.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, by simpa [v] using hb 0 (Or.inl rfl), by simpa [v] using hb 1 (Or.inr rfl)⟩

/-- The chosen singular directions, their orthonormal completion, and both
energy identities all use the same witness. -/
theorem exists_firstSite_singular_basis (W : Witness) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ V,
      ⟪siteVec W, b 0⟫ = 0 ∧
      (firstSiteLinearSlice W (b 0)).det = 0 ∧
      (firstSiteLinearSlice W (b 1)).det = 0 ∧
      (∑ i : Fin 3, firstSiteLinearSliceEnergy W (b i)) = threeBodyEnergy W ∧
      ⟪siteVec W, b 1⟫ ^ 2 + ⟪siteVec W, b 2⟫ ^ 2 = siteOne W := by
  obtain ⟨z, y, hz, hy, haz, hzy, hzdet, hydet⟩ := exists_singular_slice_pair W (siteVec W)
  obtain ⟨b, hb0, hb1⟩ := exists_basis_extending_singular_pair z y hz hy hzy
  have h0 : ⟪siteVec W, b 0⟫ = 0 := hb0.symm ▸ haz
  have hproj := firstSite_one_body_eq_sum_projections W b
  rw [Fin.sum_univ_three, h0, zero_pow (by decide : 2 ≠ 0), zero_add] at hproj
  exact ⟨b, h0, hb0.symm ▸ hzdet, hb1.symm ▸ hydet,
    firstSite_three_body_eq_sum_slices W b, hproj⟩


/-- The precise Hildebrand input follows once the two directional estimates
have been proved for this same witness. -/
theorem firstSite_affine_energy_of_directional (W : Witness)
    (hSing : ∀ z : V, ‖z‖ = 1 → (firstSiteLinearSlice W z).det = 0 →
      firstSiteLinearSliceEnergy W z ≤
        2 * (1 - siteOne W) + 2 * ⟪siteVec W, z⟫ ^ 2)
    (hAnti : ∀ z : V, ‖z‖ = 1 →
      pair23 W + firstSiteLinearSliceEnergy W z ≤ 3 + 3 * ⟪siteVec W, z⟫ ^ 2) :
    siteOne W + pair23 W + threeBodyEnergy W ≤ 7 := by
  obtain ⟨b, h0, hd0, hd1, hC, hproj⟩ := exists_firstSite_singular_basis W
  have hz := hSing (b 0) (b.orthonormal.norm_eq_one 0) hd0
  have hy := hSing (b 1) (b.orthonormal.norm_eq_one 1) hd1
  have hu := hAnti (b 2) (b.orthonormal.norm_eq_one 2)
  rw [h0, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hz
  rw [Fin.sum_univ_three] at hC
  have hsharp := ThreeQubitSingularSlice.affine_slice_energy_of_three_axes
    hC.symm hproj hz hy hu
  linarith only [hsharp, sq_nonneg ⟪siteVec W, b 1⟫]

end ThreeQubitPauliCoordinates

#print axioms ThreeQubitPauliCoordinates.firstSite_pair_frobenius_eq
#print axioms ThreeQubitPauliCoordinates.firstSite_three_body_eq_sum_slices

#print axioms ThreeQubitPauliCoordinates.firstSite_one_body_eq_sum_projections
#print axioms ThreeQubitPauliCoordinates.exists_basis_extending_singular_pair
#print axioms ThreeQubitPauliCoordinates.exists_firstSite_singular_basis

#print axioms ThreeQubitPauliCoordinates.firstSite_affine_energy_of_directional

namespace ThreeQubitDirectedExclusion

open ThreeQubitMatrixBridge ThreeQubitPauliCoordinates

/-- An admissible first-site estimate gives the three affine slice inputs
needed for the directed exclusion. No maximality is needed for the transport. -/
theorem all_site_affine_energy_of_first_site
    (hFirst : ∀ V : Witness, admissible V →
      siteOne V + pair23 V + threeBodyEnergy V ≤ 7)
    (W : Witness) (hW : admissible W) (i : Fin 3) :
    siteOneBody W i + siteComplementPair W i + threeBodyEnergy W ≤ 7 := by
  fin_cases i
  · exact hFirst W hW
  · have h12 : admissible (relabel swap12 W) :=
      ⟨relabel_hermitian hW.1, swap12_blockPositive hW.2.1,
        (relabel_trace _ _).trans hW.2.2⟩
    simpa only [siteOneBody, siteComplementPair, threeBodyEnergy, siteOne_relabel_swap12,
      pair23_relabel_swap12, sectorEnergy_relabel_swap12] using hFirst (relabel swap12 W) h12
  · have h13 : admissible (relabel swap13 W) :=
      ⟨relabel_hermitian hW.1, swap13_blockPositive hW.2.1,
        (relabel_trace _ _).trans hW.2.2⟩
    simpa only [siteOneBody, siteComplementPair, threeBodyEnergy, siteOne_relabel_swap13,
      pair23_relabel_swap13, sectorEnergy_relabel_swap13] using hFirst (relabel swap13 W) h13

end ThreeQubitDirectedExclusion

#print axioms ThreeQubitDirectedExclusion.all_site_affine_energy_of_first_site
