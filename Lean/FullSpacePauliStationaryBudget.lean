import FullSpaceFirstSiteBudget
import FullSpacePauliDirectedExclusion

/-!
# M7-B site transport and global stationary budget

This module moves the first-site sector budget to the second and third sites via
`swap12`/`swap13`, merges the three site budgets into the global stationary
budget, and discharges `hBudget` in `directed_exclusion_31_4`.

It imports `FullSpaceFirstSiteBudget` for the first-site theorem and
`FullSpacePauliDirectedExclusion` for the directed exclusion statement.
-/

namespace ThreeQubitPauliCoordinates

open ThreeQubitMatrixBridge
open scoped BigOperators

private def pauliSwap12 : PauliMultiIndex ≃ PauliMultiIndex where
  toFun r := (r.2.1, r.1, r.2.2)
  invFun r := (r.2.1, r.1, r.2.2)
  left_inv := by rintro ⟨i, j, k⟩; rfl
  right_inv := by rintro ⟨i, j, k⟩; rfl

private def pauliSwap13 : PauliMultiIndex ≃ PauliMultiIndex where
  toFun r := (r.2.2, r.2.1, r.1)
  invFun r := (r.2.2, r.2.1, r.1)
  left_inv := by rintro ⟨i, j, k⟩; rfl
  right_inv := by rintro ⟨i, j, k⟩; rfl

private theorem sum_coeff_sq_relabel (W V : Witness) (e : PauliMultiIndex ≃ PauliMultiIndex)
    (P Q : PauliMultiIndex → Prop) [DecidablePred P] [DecidablePred Q]
    (hCoeff : ∀ r, pauliCoeff V (e r) = pauliCoeff W r)
    (hSupport : ∀ r, P (e r) ↔ Q r) :
    (∑ r : PauliMultiIndex, if P r then (pauliCoeff V r).re ^ 2 else 0) =
      ∑ r : PauliMultiIndex, if Q r then (pauliCoeff W r).re ^ 2 else 0 := by
  symm
  apply Fintype.sum_equiv e
  intro r
  rw [hCoeff r]
  by_cases h : Q r
  · rw [if_pos h, if_pos ((hSupport r).mpr h)]
  · rw [if_neg h, if_neg (fun hp => h ((hSupport r).mp hp))]

private theorem pauliSwap12_coeff (W : Witness) (r : PauliMultiIndex) :
    pauliCoeff (relabel swap12 W) (pauliSwap12 r) = pauliCoeff W r := by
  rcases r with ⟨i, j, k⟩
  exact pauliCoeff_relabel_swap12 W i j k

private theorem pauliSwap13_coeff (W : Witness) (r : PauliMultiIndex) :
    pauliCoeff (relabel swap13 W) (pauliSwap13 r) = pauliCoeff W r := by
  rcases r with ⟨i, j, k⟩
  exact pauliCoeff_relabel_swap13 W i j k

theorem sectorEnergy_relabel_swap12 (W : Witness) (n : ℕ) :
    sectorEnergy (relabel swap12 W) n = sectorEnergy W n := by
  simp only [sectorEnergy, Finset.sum_filter]
  apply sum_coeff_sq_relabel W _ pauliSwap12 _ _ (pauliSwap12_coeff W)
  rintro ⟨i, j, k⟩
  simp [pauliSwap12, supportSize, Nat.add_comm]

theorem sectorEnergy_relabel_swap13 (W : Witness) (n : ℕ) :
    sectorEnergy (relabel swap13 W) n = sectorEnergy W n := by
  simp only [sectorEnergy, Finset.sum_filter]
  apply sum_coeff_sq_relabel W _ pauliSwap13 _ _ (pauliSwap13_coeff W)
  rintro ⟨i, j, k⟩
  simp [pauliSwap13, supportSize, add_comm, add_left_comm, add_assoc]

theorem siteOne_relabel_swap12 (W : Witness) : siteOne (relabel swap12 W) = siteTwo W := by
  unfold siteOne siteTwo
  apply sum_coeff_sq_relabel W _ pauliSwap12 _ _ (pauliSwap12_coeff W)
  rintro ⟨i, j, k⟩
  simp [pauliSwap12, and_comm, and_left_comm, and_assoc]

theorem siteOne_relabel_swap13 (W : Witness) : siteOne (relabel swap13 W) = siteThree W := by
  unfold siteOne siteThree
  apply sum_coeff_sq_relabel W _ pauliSwap13 _ _ (pauliSwap13_coeff W)
  rintro ⟨i, j, k⟩
  simp [pauliSwap13, and_comm, and_left_comm, and_assoc]

theorem pair23_relabel_swap12 (W : Witness) : pair23 (relabel swap12 W) = pair13 W := by
  unfold pair23 pair13
  apply sum_coeff_sq_relabel W _ pauliSwap12 _ _ (pauliSwap12_coeff W)
  rintro ⟨i, j, k⟩
  simp [pauliSwap12, and_comm, and_left_comm, and_assoc]

theorem pair23_relabel_swap13 (W : Witness) : pair23 (relabel swap13 W) = pair12 W := by
  unfold pair23 pair12
  apply sum_coeff_sq_relabel W _ pauliSwap13 _ _ (pauliSwap13_coeff W)
  rintro ⟨i, j, k⟩
  simp [pauliSwap13, and_comm, and_left_comm, and_assoc]

end ThreeQubitPauliCoordinates

namespace ThreeQubitDirectedExclusion

open ThreeQubitMatrixBridge ThreeQubitPauliCoordinates
open scoped BigOperators

private theorem relabel_swap12_admissible {W : Witness} (hW : admissible W) :
    admissible (relabel swap12 W) :=
  ⟨relabel_hermitian hW.1, swap12_blockPositive hW.2.1, (relabel_trace _ _).trans hW.2.2⟩

private theorem relabel_swap13_admissible {W : Witness} (hW : admissible W) :
    admissible (relabel swap13 W) :=
  ⟨relabel_hermitian hW.1, swap13_blockPositive hW.2.1, (relabel_trace _ _).trans hW.2.2⟩

/-- The scalar budget at each site of a single admissible witness. -/
def SiteBudget (W : Witness) (i : Fin 3) : Prop :=
  3 * (oneBodyEnergy W - siteOneBody W i + siteComplementPair W i) +
    (twoBodyEnergy W - siteComplementPair W i + threeBodyEnergy W) +
    (matrixEnergy W - 7) * Real.sqrt (3 * siteOneBody W i) ≤
    9 + 3 * siteOneBody W i

theorem siteBudget_relabel_swap12 (W : Witness) :
    SiteBudget (relabel swap12 W) 0 ↔ SiteBudget W 1 := by
  simp only [SiteBudget, siteOneBody, siteComplementPair, oneBodyEnergy, twoBodyEnergy,
    threeBodyEnergy, sectorEnergy_relabel_swap12, siteOne_relabel_swap12,
    pair23_relabel_swap12, relabel_matrixEnergy]

theorem siteBudget_relabel_swap13 (W : Witness) :
    SiteBudget (relabel swap13 W) 0 ↔ SiteBudget W 2 := by
  simp only [SiteBudget, siteOneBody, siteComplementPair, oneBodyEnergy, twoBodyEnergy,
    threeBodyEnergy, sectorEnergy_relabel_swap13, siteOne_relabel_swap13,
    pair23_relabel_swap13, relabel_matrixEnergy]

/-- Applying the same first-site theorem after each factor swap gives all three
site budgets on the original witness. -/
theorem all_site_budgets_of_first_site
    (hFirst : ∀ (V : Witness), admissible V →
      (∀ U, admissible U → matrixEnergy U ≤ matrixEnergy V) → SiteBudget V 0)
    (W : Witness) (hW : admissible W)
    (hmax : ∀ V, admissible V → matrixEnergy V ≤ matrixEnergy W) :
    ∀ i : Fin 3, SiteBudget W i := by
  intro i
  fin_cases i
  · exact hFirst W hW hmax
  · exact (siteBudget_relabel_swap12 W).mp
      (hFirst (relabel swap12 W) (relabel_swap12_admissible hW) (relabel_max_swap12 hmax))
  · exact (siteBudget_relabel_swap13 W).mp
      (hFirst (relabel swap13 W) (relabel_swap13_admissible hW) (relabel_max_swap13 hmax))

/-- Summing the three site inequalities gives the exact budget used by
`directed_exclusion_31_4`. -/
theorem global_budget_of_site_budgets (W : Witness) (hW : admissible W)
    (hSite : ∀ i : Fin 3, SiteBudget W i) :
    5 * matrixEnergy W - 2 * oneBodyEnergy W - 2 * threeBodyEnergy W +
      (matrixEnergy W - 7) * (∑ i : Fin 3, Real.sqrt (3 * siteOneBody W i)) ≤ 27 := by
  have hA := sum_siteOneBody W
  have hB := sum_siteComplementPair W
  have hE := matrixEnergy_eq_sectors hW
  have h0 := hSite 0
  have h1 := hSite 1
  have h2 := hSite 2
  unfold SiteBudget at h0 h1 h2
  rw [Fin.sum_univ_three] at hA hB ⊢
  nlinarith only [h0, h1, h2, hA, hB, hE]

/-- The only remaining input for this budget is the first-site theorem on
arbitrary admissible maximizers. -/
theorem global_budget_of_first_site
    (hFirst : ∀ (V : Witness), admissible V →
      (∀ U, admissible U → matrixEnergy U ≤ matrixEnergy V) → SiteBudget V 0)
    (W : Witness) (hW : admissible W)
    (hmax : ∀ V, admissible V → matrixEnergy V ≤ matrixEnergy W) :
    5 * matrixEnergy W - 2 * oneBodyEnergy W - 2 * threeBodyEnergy W +
      (matrixEnergy W - 7) * (∑ i : Fin 3, Real.sqrt (3 * siteOneBody W i)) ≤ 27 :=
  global_budget_of_site_budgets W hW (all_site_budgets_of_first_site hFirst W hW hmax)

/-- The concrete global stationary budget requires only admissibility and
maximality of the same matrix witness. -/
theorem global_stationary_budget
    (W : Witness) (hW : admissible W)
    (hmax : ∀ V, admissible V → matrixEnergy V ≤ matrixEnergy W) :
    5 * matrixEnergy W - 2 * oneBodyEnergy W - 2 * threeBodyEnergy W +
      (matrixEnergy W - 7) * (∑ i : Fin 3, Real.sqrt (3 * siteOneBody W i)) ≤ 27 := by
  apply global_budget_of_first_site _ W hW hmax
  intro V hV hVmax
  exact ThreeQubitPauliCoordinates.firstSite_budget_in_sectors V hV hVmax

/-- The directed exclusion with its matrix stationary budget discharged. -/
theorem directed_exclusion_31_4_with_matrix_budget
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
          threeBodyEnergy V ≤ 7 + siteComplementPair V i - 7 * siteOneBody V i)
    (hSlice :
      ∀ (V : Witness), admissible V →
        (∀ U, admissible U → matrixEnergy U ≤ matrixEnergy V) →
        ∀ i : Fin 3,
          siteOneBody V i + siteComplementPair V i + threeBodyEnergy V ≤ 7) :
    matrixEnergy W < 31 / 4 :=
  directed_exclusion_31_4 SingCompat W hW hmax hS8 hCompat
    global_stationary_budget hFilter hSlice

end ThreeQubitDirectedExclusion

#print axioms ThreeQubitPauliCoordinates.sectorEnergy_relabel_swap12
#print axioms ThreeQubitPauliCoordinates.sectorEnergy_relabel_swap13
#print axioms ThreeQubitPauliCoordinates.siteOne_relabel_swap12
#print axioms ThreeQubitPauliCoordinates.siteOne_relabel_swap13
#print axioms ThreeQubitPauliCoordinates.pair23_relabel_swap12
#print axioms ThreeQubitPauliCoordinates.pair23_relabel_swap13
#print axioms ThreeQubitDirectedExclusion.siteBudget_relabel_swap12
#print axioms ThreeQubitDirectedExclusion.siteBudget_relabel_swap13
#print axioms ThreeQubitDirectedExclusion.all_site_budgets_of_first_site
#print axioms ThreeQubitDirectedExclusion.global_budget_of_site_budgets
#print axioms ThreeQubitDirectedExclusion.global_budget_of_first_site
#print axioms ThreeQubitDirectedExclusion.global_stationary_budget
#print axioms ThreeQubitDirectedExclusion.directed_exclusion_31_4_with_matrix_budget
