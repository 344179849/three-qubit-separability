import FullSpacePauliRelabel

/-!
# M6: site-resolved one-body and complementary-pair two-body sectors

The Pauli one-body sector is split into the three lattice sites, and the
two-body sector into the three complementary site pairs.  Their sums recover
`oneBodyEnergy` and `twoBodyEnergy`, and the resulting decomposition of
`matrixEnergy` is stated together with the aggregate three-site stationarity.
-/

namespace ThreeQubitPauliCoordinates

open scoped BigOperators
open ThreeQubitMatrixBridge

/-- One-body energy supported on the first site. -/
noncomputable def siteOne (W : Witness) : ℝ :=
  ∑ r : PauliMultiIndex,
    if r.1 ≠ 0 ∧ r.2.1 = 0 ∧ r.2.2 = 0 then ((pauliCoeff W r).re) ^ 2 else 0

/-- One-body energy supported on the second site. -/
noncomputable def siteTwo (W : Witness) : ℝ :=
  ∑ r : PauliMultiIndex,
    if r.1 = 0 ∧ r.2.1 ≠ 0 ∧ r.2.2 = 0 then ((pauliCoeff W r).re) ^ 2 else 0

/-- One-body energy supported on the third site. -/
noncomputable def siteThree (W : Witness) : ℝ :=
  ∑ r : PauliMultiIndex,
    if r.1 = 0 ∧ r.2.1 = 0 ∧ r.2.2 ≠ 0 then ((pauliCoeff W r).re) ^ 2 else 0

/-- Two-body energy supported on the complementary pair `{1,2}`. -/
noncomputable def pair12 (W : Witness) : ℝ :=
  ∑ r : PauliMultiIndex,
    if r.1 ≠ 0 ∧ r.2.1 ≠ 0 ∧ r.2.2 = 0 then ((pauliCoeff W r).re) ^ 2 else 0

/-- Two-body energy supported on the complementary pair `{1,3}`. -/
noncomputable def pair13 (W : Witness) : ℝ :=
  ∑ r : PauliMultiIndex,
    if r.1 ≠ 0 ∧ r.2.1 = 0 ∧ r.2.2 ≠ 0 then ((pauliCoeff W r).re) ^ 2 else 0

/-- Two-body energy supported on the complementary pair `{2,3}`. -/
noncomputable def pair23 (W : Witness) : ℝ :=
  ∑ r : PauliMultiIndex,
    if r.1 = 0 ∧ r.2.1 ≠ 0 ∧ r.2.2 ≠ 0 then ((pauliCoeff W r).re) ^ 2 else 0

theorem oneBodyEnergy_eq_site_sectors (W : Witness) :
    oneBodyEnergy W = siteOne W + siteTwo W + siteThree W := by
  simp only [oneBodyEnergy, sectorEnergy, siteOne, siteTwo, siteThree, supportSize,
    Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rcases r with ⟨a, b, c⟩
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
    simp [ha, hb, hc, supportSize]

theorem twoBodyEnergy_eq_pair_sectors (W : Witness) :
    twoBodyEnergy W = pair12 W + pair13 W + pair23 W := by
  simp only [twoBodyEnergy, sectorEnergy, pair12, pair13, pair23, supportSize,
    Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rcases r with ⟨a, b, c⟩
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
    simp [ha, hb, hc, supportSize]

/-- Energy decomposition with one-body site sectors and complementary pairs. -/
theorem matrixEnergy_eq_site_sectors {W : Witness} (hW : admissible W) :
    matrixEnergy W = siteOne W + siteTwo W + siteThree W +
      pair12 W + pair13 W + pair23 W + threeBodyEnergy W := by
  rw [matrixEnergy_eq_sectors hW, oneBodyEnergy_eq_site_sectors,
    twoBodyEnergy_eq_pair_sectors]
  ring

/-- Aggregate form of the three site stationarity equations. -/
theorem three_site_stationarity_aggregate (W : Witness) (hW : admissible W)
    (hmax : ∀ V, admissible V → matrixEnergy V ≤ matrixEnergy W)
    (j : PauliIndex) (hj : j ≠ 0) :
    (2 * ∑ ν : Fin 4, ∑ l : Fin 4, (if (ν, l) = (0, 0) then 0 else
      (pauliCoeff W (j, ν, l)).re * (pauliCoeff W (0, ν, l)).re) =
      (matrixEnergy W - 1) * (pauliCoeff W (j, 0, 0)).re) ∧
    (2 * ∑ ν : Fin 4, ∑ l : Fin 4, (if (ν, l) = (0, 0) then 0 else
      (pauliCoeff W (ν, j, l)).re * (pauliCoeff W (ν, 0, l)).re) =
      (matrixEnergy W - 1) * (pauliCoeff W (0, j, 0)).re) ∧
    (2 * ∑ ν : Fin 4, ∑ l : Fin 4, (if (ν, l) = (0, 0) then 0 else
      (pauliCoeff W (l, ν, j)).re * (pauliCoeff W (l, ν, 0)).re) =
      (matrixEnergy W - 1) * (pauliCoeff W (0, 0, j)).re) :=
  ⟨first_site_stationarity W hW hmax j hj,
    second_site_stationarity W hW hmax j hj,
    third_site_stationarity W hW hmax j hj⟩

end ThreeQubitPauliCoordinates

#print axioms ThreeQubitPauliCoordinates.oneBodyEnergy_eq_site_sectors
#print axioms ThreeQubitPauliCoordinates.twoBodyEnergy_eq_pair_sectors
#print axioms ThreeQubitPauliCoordinates.matrixEnergy_eq_site_sectors
#print axioms ThreeQubitPauliCoordinates.three_site_stationarity_aggregate
