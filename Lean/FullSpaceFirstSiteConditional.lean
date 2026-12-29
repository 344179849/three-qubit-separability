import FullSpacePauliSiteSectors

/-!
# M7-B first-site conditional coefficient bridge

For the same witness `W`, this file extracts the first-site conditional
coefficients

`c(z) = 1 + v·z`,  `a(z) = g + D z`

used in the two-qubit conditional estimate, and proves the sector norm
identities

`‖v‖² = siteOne W`, `‖g‖² = siteTwo W`, `‖D‖_F² = pair12 W`.

The complex qubit realization of an arbitrary Bloch vector is left to the
parallel supervision interface; only the coefficient sums are compiled here.
-/

namespace ThreeQubitPauliCoordinates

open scoped BigOperators
open ThreeQubitMatrixBridge

/-- First-site one-body vector `v_i = t_{i,0,0}` (non-identity `i`). -/
noncomputable def siteV (W : Witness) : Fin 3 → ℝ :=
  fun i => (pauliCoeff W (Fin.succ i, 0, 0)).re

/-- Second-site constant vector `g_j = t_{0,j,0}` (non-identity `j`). -/
noncomputable def siteG (W : Witness) : Fin 3 → ℝ :=
  fun j => (pauliCoeff W (0, Fin.succ j, 0)).re

/-- Pair matrix `D_{j,i} = t_{i,j,0}` (both indices non-identity). -/
noncomputable def siteD (W : Witness) : Fin 3 → Fin 3 → ℝ :=
  fun j i => (pauliCoeff W (Fin.succ i, Fin.succ j, 0)).re

theorem siteV_sq_sum (W : Witness) :
    (∑ i : Fin 3, (siteV W i) ^ 2) = siteOne W := by
  unfold siteV siteOne
  rw [Fin.sum_univ_three]
  rw [Fintype.sum_prod_type]
  rw [Fin.sum_univ_four]
  have hsingle (a : Fin 4) (ha : a ≠ 0) :
      (∑ x : Fin 4 × Fin 4,
        if a ≠ 0 ∧ x.1 = 0 ∧ x.2 = 0 then (pauliCoeff W (a, x)).re ^ 2 else 0) =
      (pauliCoeff W (a, 0, 0)).re ^ 2 := by
    rw [Finset.sum_eq_single (0, 0)]
    · simp [ha]
    · intro x _ hx
      by_cases h1 : x.1 = 0
      · by_cases h2 : x.2 = 0
        · exfalso
          apply hx
          ext <;> simp [h1, h2]
        · simp [ha, h1, h2]
      · simp [ha, h1]
    · intro h
      simp at h
  have h0 : (∑ x : Fin 4 × Fin 4,
      if (0 : Fin 4) ≠ 0 ∧ x.1 = 0 ∧ x.2 = 0 then
        (pauliCoeff W (0, x)).re ^ 2 else 0) = 0 := by
    simp
  rw [h0, hsingle 1 (by decide), hsingle 2 (by decide), hsingle 3 (by decide)]
  simp [Fin.succ]
theorem siteG_sq_sum (W : Witness) :
    (∑ j : Fin 3, (siteG W j) ^ 2) = siteTwo W := by
  unfold siteG siteTwo
  rw [Fin.sum_univ_three]
  rw [Fintype.sum_prod_type]
  rw [Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_succ, Fin.succ, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, true_and, if_true, if_false,
    zero_mul, add_zero, mul_zero, Finset.sum_const_zero, Finset.sum_add_distrib]
  rw [Fintype.sum_prod_type]
  have hc (b : Fin 4) :
      (∑ c : Fin 4, if b ≠ 0 ∧ c = 0 then
        (pauliCoeff W (0, b, c)).re ^ 2 else 0) =
      if b ≠ 0 then (pauliCoeff W (0, b, 0)).re ^ 2 else 0 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro c _ hc
      by_cases hb : b ≠ 0 <;> simp [hb, hc]
    · intro h
      simp at h
  simp_rw [hc]
  rw [Fin.sum_univ_four]
  simp [Fin.succ]

/-- Full first-site `g`-norm: the 15 coefficients with first index `0`
(site-2 vector, site-3 vector, and the pair-23 matrix) have squared norm
`A - a₀ + m₀ = siteTwo + siteThree + pair23`. -/
theorem full_g_norm (W : Witness) :
    siteTwo W + siteThree W + pair23 W =
      oneBodyEnergy W - siteOne W + pair23 W := by
  have h := oneBodyEnergy_eq_site_sectors W
  linarith

/-- Full first-site `D`-norm: the 45 coefficients with first index `1,2,3`
have squared norm `B - m₀ + C = pair12 + pair13 + threeBody`. -/
theorem full_D_norm (W : Witness) :
    pair12 W + pair13 W + threeBodyEnergy W =
      twoBodyEnergy W - pair23 W + threeBodyEnergy W := by
  have h := twoBodyEnergy_eq_pair_sectors W
  linarith
end ThreeQubitPauliCoordinates

#print axioms ThreeQubitPauliCoordinates.siteV_sq_sum
#print axioms ThreeQubitPauliCoordinates.siteG_sq_sum
#print axioms ThreeQubitPauliCoordinates.full_g_norm
#print axioms ThreeQubitPauliCoordinates.full_D_norm


