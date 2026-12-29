import Witness
open scoped ComplexConjugate
open Finset
namespace Rank15
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

noncomputable section
def cost (M : Mat) : ℝ :=
  100000 * ((residual fun i => residual (M i)).re) +
  100 * (-((M 8 4).re + 2*((M 8 2).re+(M 8 1).re+(M 4 2).re+(M 4 1).re+(M 2 1).re))) -
  ((M 12 3).re-(M 5 10).re) + (M 0 0).re/40 +
  ((M 12 12).re+(M 10 10).re+(M 9 9).re+(M 6 6).re+(M 5 5).re+(M 3 3).re)/200 +
  (M 15 15).re/50
lemma cost_op (v : V) : cost (op v) = W v := by
  have rr : (residual fun i => residual (op v i)) = residual v * conj (residual v) := by
    simp only [residual,op,map_add,map_mul,map_ofNat];ring
  have e (u : ℂ) : (u*conj u).re = ‖u‖^2 := by rw [Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  unfold cost
  rw [rr]
  simp only [op,e,W,D,pair,B2,slack,defect]
theorem cost_nonneg {M : Mat} (h : FullySeparable M) : 0 ≤ cost M := by
  obtain ⟨n,x,hx,ex⟩ := h
  have g : cost M = ∑ i, cost (op (x i)) := by
    simp only [cost,residual,op,← ex,Complex.add_re,Complex.mul_re,
      show (2:ℂ).re=2 by norm_num,show (2:ℂ).im=0 by norm_num,zero_mul,sub_zero,
      Complex.re_sum,sum_add_distrib,sum_sub_distrib,sum_neg_distrib,← mul_sum,div_eq_mul_inv,← sum_mul]
  rw [g]
  exact sum_nonneg fun k _ => by rw [cost_op];exact blockPositive (x k) (hx k)
def id16 : Mat := fun i j => if i=j then 1 else 0
def noisy (t : ℝ) : Mat := fun i j => ((1-(t:ℂ))/315)*K i j + (t:ℂ)/16*id16 i j
lemma cost_linear (x y : ℝ) (A B : Mat) :
    cost (fun i j => (x:ℂ)*A i j+(y:ℂ)*B i j) = x*cost A+y*cost B := by
  simp only [cost,residual,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    show (2:ℂ).re=2 by norm_num,show (2:ℂ).im=0 by norm_num,zero_mul,sub_zero]
  ring
theorem exact_values : cost K = -53/100 ∧ cost id16 = 84000003/40 := by
  simp (config := {decide := true}) [cost,K,w,residual,id16,map_ofNat,Complex.mul_re,Complex.add_re]
  norm_num
theorem noise (t : ℝ) (lt : t < 1696/132300006421) : ¬ FullySeparable (noisy t) := by
  intro h
  have g := cost_nonneg h
  have e : noisy t = fun i j => (↑((1-t)/315 : ℝ):ℂ)*K i j + (↑(t/16 : ℝ):ℂ)*id16 i j := by
    funext i j; simp [noisy]
  rw [e,cost_linear,exact_values.1,exact_values.2] at g
  linarith

theorem rayleigh : cost id16 < W w /21 := by
  have e : K = fun i j => ((21:ℝ):ℂ)*id16 i j + ((-1:ℝ):ℂ)*op w i j := by
    funext i j; by_cases h:i=j <;> simp [K,op,id16,h,sub_eq_add_neg]
  have a := exact_values.1
  rw [e,cost_linear,cost_op] at a
  linarith
end
end Rank15