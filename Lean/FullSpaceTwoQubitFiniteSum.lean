import FullSpaceConditionalMatrix
import FullSpaceBound

/-!
# M7-B: two-qubit block-positive finite-sum bound

This file isolates the first algebraic sublemma of
`verification/fullspace_matrix_to_scalar.md` §2: the six-axis average for a
two-qubit conditional matrix with real Pauli coordinates `(c, a, b, M)`.

The analytic input is the pair of conditional norm inequalities
`‖b + Mᵀ e_k‖ ≤ c + a_k` and `‖b - Mᵀ e_k‖ ≤ c - a_k`.  The Bloch-vector
realization and the geometric assumptions are kept separate; this file only
performs the finite sum.

The final section records the interface to the same witness budget
(`conditional_sector`) without asserting the open geometric hypotheses.
-/

namespace ThreeQubitFullSpace

open scoped BigOperators

/-- Six-axis average in one direction: from the antipodal conditional bounds
`‖b ± Mᵀ e_k‖ ≤ c ± a_k` one gets `‖M‖² + 3‖b‖² ≤ 3c² + ‖a‖²`. -/
theorem twoQubit_sixAxis_bound
    (a b : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ)
    (hplus : ∀ k : Fin 3, ∑ i : Fin 3, (b i + M i k) ^ 2 ≤ (c + a k) ^ 2)
    (hminus : ∀ k : Fin 3, ∑ i : Fin 3, (b i - M i k) ^ 2 ≤ (c - a k) ^ 2) :
    (∑ i : Fin 3, ∑ k : Fin 3, (M i k) ^ 2) + 3 * (∑ i : Fin 3, (b i) ^ 2) ≤
      3 * c ^ 2 + ∑ k : Fin 3, (a k) ^ 2 := by
  have hk (k : Fin 3) :
      (∑ i : Fin 3, (b i) ^ 2) + (∑ i : Fin 3, (M i k) ^ 2) ≤
        c ^ 2 + (a k) ^ 2 := by
    have h1 : (∑ i : Fin 3, (b i + M i k) ^ 2) +
        (∑ i : Fin 3, (b i - M i k) ^ 2) =
        2 * (∑ i : Fin 3, (b i) ^ 2) + 2 * (∑ i : Fin 3, (M i k) ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    nlinarith [hplus k, hminus k, h1]
  have hsum : (∑ k : Fin 3, ((∑ i : Fin 3, (b i) ^ 2) +
      (∑ i : Fin 3, (M i k) ^ 2))) ≤
      ∑ k : Fin 3, (c ^ 2 + (a k) ^ 2) :=
    Finset.sum_le_sum (fun k _ => hk k)
  have hleft : (∑ k : Fin 3, ((∑ i : Fin 3, (b i) ^ 2) +
      (∑ i : Fin 3, (M i k) ^ 2))) =
      3 * (∑ i : Fin 3, (b i) ^ 2) +
        (∑ i : Fin 3, ∑ k : Fin 3, (M i k) ^ 2) := by
    rw [Finset.sum_add_distrib]
    have hb : (∑ k : Fin 3, ∑ i : Fin 3, (b i) ^ 2) =
        3 * (∑ i : Fin 3, (b i) ^ 2) := by
      simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
    have hM : (∑ k : Fin 3, ∑ i : Fin 3, (M i k) ^ 2) =
        ∑ i : Fin 3, ∑ k : Fin 3, (M i k) ^ 2 := by
      rw [Finset.sum_comm]
    rw [hb, hM]
  have hright : (∑ k : Fin 3, (c ^ 2 + (a k) ^ 2)) =
      3 * c ^ 2 + ∑ k : Fin 3, (a k) ^ 2 := by
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
  rw [hleft, hright] at hsum
  linarith

/-- Combined six-direction bound from the two antipodal six-axis bounds:
`‖a‖² + ‖b‖² + ‖M‖² ≤ 3c²`. -/
theorem twoQubit_norm_bound
    (a b : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ)
    (h₁ : (∑ i : Fin 3, ∑ k : Fin 3, (M i k) ^ 2) +
      3 * (∑ i : Fin 3, (b i) ^ 2) ≤ 3 * c ^ 2 + ∑ k : Fin 3, (a k) ^ 2)
    (h₂ : (∑ i : Fin 3, ∑ k : Fin 3, (M i k) ^ 2) +
      3 * (∑ i : Fin 3, (a i) ^ 2) ≤ 3 * c ^ 2 + ∑ k : Fin 3, (b k) ^ 2) :
    (∑ i : Fin 3, ∑ k : Fin 3, (M i k) ^ 2) +
      (∑ i : Fin 3, (a i) ^ 2) + (∑ i : Fin 3, (b i) ^ 2) ≤ 3 * c ^ 2 := by
  have ha : 0 ≤ ∑ i : Fin 3, (a i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (a i))
  have hb : 0 ≤ ∑ i : Fin 3, (b i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (b i))
  linarith

/-- The same-witness sector budget, re-exported for the M7-B interface:
three site deficits feed `conditional_sector`. -/
theorem site_budget_from_sector_bounds {A B C a₁ a₂ a₃ m₁ m₂ m₃ : ℝ}
    (hA : A = a₁ + a₂ + a₃) (hB : B = m₁ + m₂ + m₃)
    (h₁ : 3 * (A - a₁ + m₁) + (B - m₁ + C) ≤ 9 + 3 * a₁)
    (h₂ : 3 * (A - a₂ + m₂) + (B - m₂ + C) ≤ 9 + 3 * a₂)
    (h₃ : 3 * (A - a₃ + m₃) + (B - m₃ + C) ≤ 9 + 3 * a₃) :
    3 * A + 5 * B + 3 * C ≤ 27 :=
  conditional_sector hA hB h₁ h₂ h₃

end ThreeQubitFullSpace

#print axioms ThreeQubitFullSpace.twoQubit_sixAxis_bound
#print axioms ThreeQubitFullSpace.twoQubit_norm_bound
#print axioms ThreeQubitFullSpace.site_budget_from_sector_bounds
