import FullSpaceTwoQubitFiniteSum

namespace ThreeQubitFullSpace
open scoped BigOperators

/-- Minimizing a real affine form over the unit sphere bounds its linear part. -/
theorem squared_norm_le_of_nonnegative_affine (c : ℝ) (w : Fin 3 → ℝ)
    (h : ∀ y : Fin 3 → ℝ, (∑ i, (y i)^2) = 1 → 0 ≤ c + ∑ i, w i * y i) :
    (∑ i, (w i)^2) ≤ c^2 := by
  let S : ℝ := ∑ i, (w i)^2
  change S ≤ c^2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => sq_nonneg (w i))
  by_cases hzero : S = 0
  · rw [hzero]; positivity
  have hpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hzero)
  let r := Real.sqrt S
  have hr : 0 < r := Real.sqrt_pos.2 hpos
  have hr2 : r^2 = S := Real.sq_sqrt hS
  let y : Fin 3 → ℝ := fun i => -w i / r
  have hy : (∑ i, (y i)^2) = 1 := by
    simp only [y, div_pow, neg_sq, ← Finset.sum_div]
    change S / r^2 = 1
    rw [hr2, div_self hzero]
  have hdot : (∑ i, w i * y i) = -r := by
    calc
      _ = ∑ i, -((w i)^2 / r) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [y]
        ring
      _ = -(S / r) := by rw [Finset.sum_neg_distrib, ← Finset.sum_div]
      _ = _ := by
        have hd : S / r = r := (div_eq_iff (ne_of_gt hr)).2 (by nlinarith only [hr2])
        rw [hd]
  have hcr : r ≤ c := by
    have hh := h y hy
    rw [hdot] at hh
    linarith
  have hc : 0 ≤ c := le_trans (le_of_lt hr) hcr
  nlinarith only [mul_le_mul hcr hcr (le_of_lt hr) hc, hr2]

/-- Testing a two-site affine form on both signs of each first-site axis yields
the squared bounds required by the finite-sum lemma. -/
theorem twoQubit_six_axis_of_real_block_nonnegative
    (a b : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ)
    (h : ∀ x y : Fin 3 → ℝ, (∑ i, (x i)^2) = 1 → (∑ i, (y i)^2) = 1 →
      0 ≤ c + (∑ k, a k * x k) + ∑ i, (b i + ∑ k, M i k * x k) * y i) :
    (∑ i, ∑ k, (M i k)^2) + 3 * (∑ i, (b i)^2) ≤ 3 * c^2 + ∑ k, (a k)^2 := by
  have signed (k : Fin 3) (d : ℝ) (hd : d^2 = 1) :
      (∑ i, (b i + M i k * d)^2) ≤ (c + a k * d)^2 := by
    let x : Fin 3 → ℝ := fun j => if j = k then d else 0
    have hx : (∑ j, (x j)^2) = 1 := by simp [x, apply_ite, hd]
    have coordinateSum (f : Fin 3 → ℝ) : (∑ j, f j * x j) = f k * d := by
      simp [x, mul_ite]
    apply squared_norm_le_of_nonnegative_affine
    intro y hy
    simpa only [coordinateSum] using h x y hx hy
  apply twoQubit_sixAxis_bound a b M c
  · intro k
    simpa only [mul_one] using signed k 1 (by norm_num)
  · intro k
    simpa only [mul_neg, mul_one, ← sub_eq_add_neg] using signed k (-1) (by norm_num)

/-- Squared nonconstant coefficient norm of a real two-site form that
is nonnegative on every pair of unit Bloch vectors. -/
theorem twoQubit_norm_of_real_block_nonnegative
    (a b : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ)
    (h : ∀ x y : Fin 3 → ℝ, (∑ i, (x i)^2) = 1 → (∑ i, (y i)^2) = 1 →
      0 ≤ c + (∑ k, a k * x k) + ∑ i, (b i + ∑ k, M i k * x k) * y i) :
    (∑ i, ∑ k, (M i k)^2) + (∑ i, (a i)^2) + (∑ i, (b i)^2) ≤ 3 * c^2 := by
  have hTrans : ∀ x y : Fin 3 → ℝ, (∑ i, (x i)^2) = 1 → (∑ i, (y i)^2) = 1 →
      0 ≤ c + (∑ k, b k * x k) + ∑ i, (a i + ∑ k, M.transpose i k * x k) * y i := by
    intro x y hx hy
    have hyx := h y x hy hx
    have hCross : (∑ i, ∑ k, M k i * x k * y i) = ∑ i, ∑ k, M i k * y k * x i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      ring
    simp only [Matrix.transpose_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul] at hyx ⊢
    rw [hCross]
    linarith only [hyx]
  have hFirst := twoQubit_six_axis_of_real_block_nonnegative a b M c h
  have hSecond := twoQubit_six_axis_of_real_block_nonnegative b a M.transpose c hTrans
  have hSum : (∑ i, ∑ k, (M.transpose i k)^2) = ∑ i, ∑ k, (M i k)^2 := by
    simp only [Matrix.transpose_apply]
    exact Finset.sum_comm
  rw [hSum] at hSecond
  exact twoQubit_norm_bound a b M c hFirst hSecond

end ThreeQubitFullSpace

#print axioms ThreeQubitFullSpace.squared_norm_le_of_nonnegative_affine
#print axioms ThreeQubitFullSpace.twoQubit_six_axis_of_real_block_nonnegative
#print axioms ThreeQubitFullSpace.twoQubit_norm_of_real_block_nonnegative