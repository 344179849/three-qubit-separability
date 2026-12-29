import Core
open scoped ComplexConjugate
open Finset
namespace Rank15
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

structure Edges where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
namespace Edges
variable (u : Edges)
def pos := 0 < u.a ∧ 0 < u.b ∧ 0 < u.c ∧ 0 < u.d ∧ 0 < u.e ∧ 0 < u.f
def eqs := u.a*u.f = u.b*u.e ∧ u.a*u.f = u.c*u.d
def N := u.a^2+u.b^2+u.c^2+u.d^2+u.e^2+u.f^2
def ket (i : Ix) : ℂ :=
  if i=12 then u.a else if i=10 then u.b else if i=9 then u.c else
  if i=6 then u.d else if i=5 then u.e else if i=3 then u.f else 0
def target : Mat := fun i j => (if i=j then (u.N:ℂ) else 0) - u.ket i * conj (u.ket j)
def Q (a b c d : ℝ) := u.a*a*b + u.b*a*c + u.c*a*d + u.d*b*c + u.e*b*d + u.f*c*d
/-- Negative definite on a hyperplane. For positive edges this is inertia (1,3). -/
def lorentz := ∃ A B C D : ℝ, ∀ a b c d : ℝ, A*a+B*b+C*c+D*d = 0 →
  (a=0 ∧ b=0 ∧ c=0 ∧ d=0) ∨ u.Q a b c d < 0
def res (v : V) : ℂ := u.a*v 12 + u.b*v 10 + u.c*v 9 + u.d*v 6 + u.e*v 5 + u.f*v 3
def loss (v : V) := -(u.a*pair (v 8) (v 4) + u.b*pair (v 8) (v 2) +
  u.c*pair (v 8) (v 1) + u.d*pair (v 4) (v 2) + u.e*pair (v 4) (v 1) + u.f*pair (v 2) (v 1))

lemma ph (v : V) (hv : Atom v) (hz : u.res v = 0) (hl : u.lorentz) :
    0 ≤ u.loss v ∧ (u.loss v = 0 →
      pair (v 12) (v 3) = pair (v 5) (v 10) ∧ pair (v 12) (v 3) = pair (v 9) (v 6)) := by
  obtain ⟨A,B,C,D,h⟩ := hl
  obtain ⟨z,zn,zi⟩ := rotate ((A:ℂ)*v 8 + B*v 4 + C*v 2 + D*v 1)
  obtain ⟨e,f,g,i,j,k,p,q,r⟩ := ties hv
  let t : V := fun m => z*v m
  have zz : A*(t 8).im+B*(t 4).im+C*(t 2).im+D*(t 1).im=0 := by
    simp only [mul_add,mul_left_comm z (↑A),mul_left_comm z (↑B),
      mul_left_comm z (↑C),mul_left_comm z (↑D),Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im,zero_mul,add_zero] at zi
    simpa [t, Complex.mul_im,mul_add] using zi
  have T : (u.a:ℂ)*(t 8*t 4) + u.b*(t 8*t 2) + u.c*(t 8*t 1) +
      u.d*(t 4*t 2) + u.e*(t 4*t 1) + u.f*(t 2*t 1) = 0 := by
    have E (i j : Ix) : t i*t j=z^2*(v i*v j) := by unfold t; ring
    simp only [E,e,f,g,i,j,k]
    unfold res at hz
    linear_combination z^2*v 0*hz
  have R := congrArg Complex.re T
  simp only [Complex.add_re,Complex.zero_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] at R
  have ll : u.loss v = -2*u.Q (t 8).im (t 4).im (t 2).im (t 1).im := by
    have E (i j : Ix) : pair (v i) (v j) = (t i).re*(t j).re + (t i).im*(t j).im := by
      unfold pair
      rw [← cp zn]; simp [t,Complex.mul_re]; ring
    simp only [loss,E,Q]
    linear_combination -R
  rcases h _ _ _ _ zz with ⟨aa,bb,cc,dd⟩|neg
  · refine ⟨by simp [ll,Q,aa,bb,cc,dd], fun _ => ?_⟩
    by_cases h0 : v 0 = 0
    · rw [h0,zero_mul] at p q r
      have Z {x y : ℂ} (h : x*y=0) : pair x y=0 := by
        rcases mul_eq_zero.mp h with h|h <;> simp [pair,h]
      exact ⟨(Z p).trans (Z q).symm,(Z p).trans (Z r).symm⟩
    have realpair {l m : Ix} (a : (t l).im=0) (b : (t m).im=0) :
        v l*conj (v m)=v m*conj (v l) := by
      rw [← cp zn, ← cp zn (v m)]
      change t l * conj (t m) = t m * conj (t l)
      rw [Complex.conj_eq_iff_im.mpr a,Complex.conj_eq_iff_im.mpr b,mul_comm]
    have cancel (l m : Ix) (hh : (v 0*v 12)*conj (v 0*v 3) =
        (v 0*v l)*conj (v 0*v m)) : pair (v 12) (v 3)=pair (v l) (v m) := by
      unfold pair
      apply congrArg Complex.re
      apply mul_left_cancel₀ (mul_ne_zero h0 (show conj (v 0) ≠ 0 by simpa using h0))
      rw [map_mul,map_mul] at hh
      linear_combination hh
    constructor
    · apply cancel; rw [← e,← k,← j,← f,map_mul,map_mul]
      linear_combination v 4 * conj (v 2) * realpair aa dd
    · apply cancel; rw [← e,← k,← g,← i,map_mul,map_mul]
      linear_combination v 8 * conj (v 2) * realpair bb dd
  · exact ⟨by linarith,fun e => by exfalso; linarith⟩

theorem necessary (h : FullySeparable u.target) (hl : u.lorentz) : u.eqs := by
  obtain ⟨n,x,hp,hm⟩ := h
  have line (j : Ix) : ∑ k, u.res (x k) * conj (x k j) = 0 := by
    simp only [res, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, hm]
    fin_cases j <;> simp (config := {decide := true}) [target,ket,N] <;> ring
  have rs : ∑ k, Complex.normSq (u.res (x k)) = 0 := by
    have e : ∑ k, u.res (x k) * conj (u.res (x k)) = 0 := by
      conv_lhs => arg 2; ext k; rhs; unfold res
      simp only [map_add,map_mul,Complex.conj_ofReal,mul_add,
        mul_left_comm (u.res _) (↑u.a),mul_left_comm (u.res _) (↑u.b),
        mul_left_comm (u.res _) (↑u.c),mul_left_comm (u.res _) (↑u.d),
        mul_left_comm (u.res _) (↑u.e),mul_left_comm (u.res _) (↑u.f),
        sum_add_distrib,← mul_sum,line,mul_zero,add_zero]
    simpa [Complex.mul_conj, Complex.re_sum] using congrArg Complex.re e
  have hk (k : Fin n) := u.ph (x k) (hp k)
    (Complex.normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun i _ => Complex.normSq_nonneg (u.res (x i)))).mp rs k (mem_univ _))) hl
  have mat (i j : Ix) : ∑ k, pair (x k i) (x k j) = (u.target i j).re := by
    simp only [pair, ← Complex.re_sum, hm]
  have ss : ∑ k, u.loss (x k) = 0 := by
    simp only [loss,sum_neg_distrib,sum_add_distrib,← mul_sum,mat]
    simp (config := {decide := true}) [target,ket]
  have ha := (sum_eq_zero_iff_of_nonneg (fun k _ => (hk k).1)).mp ss
  have eq1 := sum_congr (s₁ := univ) rfl (fun k h => ((hk k).2 (ha k h)).1)
  have eq2 := sum_congr (s₁ := univ) rfl (fun k h => ((hk k).2 (ha k h)).2)
  rw [mat,mat] at eq1 eq2
  simp (config := {decide := true}) [target,ket,Complex.mul_re] at eq1 eq2
  exact ⟨eq1.trans (mul_comm _ _),eq2⟩
end Edges
end Rank15
