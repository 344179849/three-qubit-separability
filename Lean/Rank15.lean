import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped ComplexConjugate
open Finset
namespace Rank15
set_option maxHeartbeats 2500000

abbrev V := Fin 16 → ℂ
abbrev Site := Fin 2 → ℂ
def prod4 (A B C D : Site) (i : Fin 16) : ℂ :=
  A ⟨i.val / 8 % 2, Nat.mod_lt _ (by decide)⟩ *
  B ⟨i.val / 4 % 2, Nat.mod_lt _ (by decide)⟩ *
  C ⟨i.val / 2 % 2, Nat.mod_lt _ (by decide)⟩ *
  D ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩

def pair (x y : ℂ) : ℝ := (x * conj y).re
def defect (a b c d : ℂ) : ℝ :=
  -(pair a b + 2*(pair a c + pair a d + pair b c + pair b d + pair c d))

/-- Triangle equality forces alignment of the first and fourth singleton. -/
lemma alignment (a b c d : ℂ)
    (hz : a*b + 2*(a*c + a*d + b*c + b*d + c*d) = 0) :
    0 ≤ defect a b c d ∧ (defect a b c d = 0 → a * conj d = d * conj a) := by
  have H : a^2 + d^2 + b^2 + d^2 + c^2 + c^2 + (a+b)^2 =
      (a+b+c+d)^2 + (a+b+c+d)^2 := by linear_combination -2 * hz
  have t : ‖a^2 + d^2‖ + ‖b^2‖ + ‖d^2‖ + ‖c^2‖ + ‖c^2‖ + ‖(a+b)^2‖ ≥
      ‖(a+b+c+d)^2 + (a+b+c+d)^2‖ := by
    rw [← H]
    repeat' first | exact le_rfl | apply le_trans (norm_add_le _ _) | exact add_le_add (by assumption) le_rfl | refine add_le_add ?_ le_rfl
  rw [← two_mul, norm_mul, Complex.norm_two] at t
  simp only [norm_pow, Complex.sq_norm] at t
  have u := norm_add_le (a^2) (d^2)
  simp only [norm_pow, Complex.sq_norm] at u
  have eq : 2 * defect a b c d =
      Complex.normSq a + 2 * Complex.normSq d + Complex.normSq b +
      2 * Complex.normSq c + Complex.normSq (a+b) - 2 * Complex.normSq (a+b+c+d) := by
    simp only [defect, pair, Complex.normSq_add, add_mul, Complex.add_re]
    ring
  constructor
  · linarith
  intro he
  have E : ‖a^2+d^2‖ = Complex.normSq a + Complex.normSq d := by linarith
  have E2 := congrArg (fun x : ℝ => x^2) E
  change ‖a^2+d^2‖^2 = (Complex.normSq a + Complex.normSq d)^2 at E2
  rw [Complex.sq_norm] at E2
  have pol : 4 * (a * conj d).im ^ 2 =
      (Complex.normSq a + Complex.normSq d)^2 - Complex.normSq (a^2+d^2) := by
    simp only [Complex.normSq_apply, pow_two, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hi : (a * conj d).im = 0 := by
    apply sq_eq_zero_iff.mp
    linarith only [pol,E2]
  have hh := Complex.conj_eq_iff_im.mpr hi
  rw [map_mul, starRingEnd_self_apply, mul_comm] at hh
  exact hh.symm

def residual (x : V) : ℂ := x 12 + 2*(x 10 + x 9 + x 6 + x 5 + x 3)
def slack (x : V) := defect (x 8) (x 4) (x 2) (x 1)

/-- Coordinate 0 (the vacuum) can vanish. No division by it in that case. -/
lemma atom (x : V) (hp : ∃ A B C D, x = prod4 A B C D)
    (hr : residual x = 0) :
    0 ≤ slack x ∧ (slack x = 0 → pair (x 12) (x 3) = pair (x 5) (x 10)) := by
  have ties : x 8 * x 4 = x 0 * x 12 ∧ x 8 * x 2 = x 0 * x 10 ∧
      x 8 * x 1 = x 0 * x 9 ∧ x 4 * x 2 = x 0 * x 6 ∧
      x 4 * x 1 = x 0 * x 5 ∧ x 2 * x 1 = x 0 * x 3 ∧
      x 12 * x 3 = x 0 * x 15 ∧ x 5 * x 10 = x 0 * x 15 := by
    obtain ⟨A,B,C,D,rfl⟩ := hp
    simp only [show prod4 A B C D 0 = A 0 * B 0 * C 0 * D 0 from rfl,
      show prod4 A B C D 1 = A 0 * B 0 * C 0 * D 1 from rfl,
      show prod4 A B C D 2 = A 0 * B 0 * C 1 * D 0 from rfl,
      show prod4 A B C D 3 = A 0 * B 0 * C 1 * D 1 from rfl,
      show prod4 A B C D 4 = A 0 * B 1 * C 0 * D 0 from rfl,
      show prod4 A B C D 5 = A 0 * B 1 * C 0 * D 1 from rfl,
      show prod4 A B C D 6 = A 0 * B 1 * C 1 * D 0 from rfl,
      show prod4 A B C D 8 = A 1 * B 0 * C 0 * D 0 from rfl,
      show prod4 A B C D 9 = A 1 * B 0 * C 0 * D 1 from rfl,
      show prod4 A B C D 10 = A 1 * B 0 * C 1 * D 0 from rfl,
      show prod4 A B C D 12 = A 1 * B 1 * C 0 * D 0 from rfl,
      show prod4 A B C D 15 = A 1 * B 1 * C 1 * D 1 from rfl]
    and_intros <;> ring
  obtain ⟨e,f,g,h,i,j,k,l⟩ := ties
  have hh := alignment (x 8) (x 4) (x 2) (x 1) (by
    rw [e,f,g,h,i,j]
    unfold residual at hr
    linear_combination x 0 * hr)
  refine ⟨hh.1, fun hs => ?_⟩
  by_cases hz : x 0 = 0
  · rw [hz,zero_mul] at k l
    rcases mul_eq_zero.mp k with hk|hk <;> rcases mul_eq_zero.mp l with hl|hl <;>
      simp [pair,hk,hl]
  have hc : conj (x 0) ≠ 0 := by simpa using hz
  have eq : x 12 * conj (x 3) = x 5 * conj (x 10) := by
    apply mul_left_cancel₀ (mul_ne_zero hz hc)
    calc
      _ = (x 0 * x 12) * conj (x 0 * x 3) := by rw [map_mul]; ring
      _ = (x 0 * x 5) * conj (x 0 * x 10) := by
        rw [← e,← j,← i,← f,map_mul,map_mul]
        linear_combination x 4 * conj (x 2) * hh.2 hs
      _ = _ := by rw [map_mul]; ring
  exact congrArg Complex.re eq

def w (i : Fin 16) : ℂ :=
  if i = 12 then 1 else if i = 10 ∨ i = 9 ∨ i = 6 ∨ i = 5 ∨ i = 3 then 2 else 0
/-- This integer matrix is 21 times the orthogonal projector in Theorem 1. -/
def K (i j : Fin 16) : ℂ := (if i=j then 21 else 0) - w i * conj (w j)
/-- Positive weights are absorbed into the unrestricted complex local vectors. -/
def FullySeparable (M : Fin 16 → Fin 16 → ℂ) : Prop :=
  ∃ (n : ℕ) (x : Fin n → V), (∀ k, ∃ A B C D, x k = prod4 A B C D) ∧
    ∀ i j, (∑ k, x k i * conj (x k j)) = M i j

theorem counterexample : ¬ FullySeparable K := by
  rintro ⟨n,x,hp,hm⟩
  have line (j : Fin 16) : ∑ k, residual (x k) * conj (x k j) = 0 := by
    simp only [residual, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, hm]
    fin_cases j <;> simp (config := {decide := true}) [K,w,map_ofNat] <;> norm_num [map_ofNat]
  have rs : ∑ k, Complex.normSq (residual (x k)) = 0 := by
    have e : ∑ k, residual (x k) * conj (residual (x k)) = 0 := by
      conv_lhs => arg 2; ext k; rhs; unfold residual
      simp only [map_add, map_mul, map_ofNat, mul_add, mul_left_comm (residual _) (2 : ℂ),
        sum_add_distrib, ← mul_sum, line, mul_zero, add_zero]
    simpa [Complex.mul_conj, Complex.re_sum] using congrArg Complex.re e
  have hk (k : Fin n) := atom (x k) (hp k)
    (Complex.normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun i _ => Complex.normSq_nonneg (residual (x i)))).mp rs k (mem_univ _)))
  have mat (i j : Fin 16) : ∑ k, pair (x k i) (x k j) = (K i j).re := by
    simp only [pair, ← Complex.re_sum, hm]
  have ss : ∑ k, slack (x k) = 0 := by
    simp only [slack, defect, sum_neg_distrib, sum_add_distrib, ← mul_sum, mat]
    simp (config := {decide := true}) [K,w]
  have ha := (sum_eq_zero_iff_of_nonneg (fun k _ => (hk k).1)).mp ss
  have eq := sum_congr (s₁ := univ) rfl (fun k h => (hk k).2 (ha k h))
  rw [mat,mat] at eq
  simp (config := {decide := true}) [K,w] at eq

#print axioms counterexample
end Rank15
