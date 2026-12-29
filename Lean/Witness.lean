import Core
open scoped ComplexConjugate
open Finset
namespace Rank15
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

noncomputable section
def D (v : V) := pair (v 12) (v 3) - pair (v 5) (v 10)
def B2 (v : V) := ‖v 12‖^2 + ‖v 10‖^2 + ‖v 9‖^2 + ‖v 6‖^2 + ‖v 5‖^2 + ‖v 3‖^2
def B (v : V) := Real.sqrt (B2 v)
def F (v : V) := slack v + ‖v 0‖ * ‖residual v‖
def W (v : V) : ℝ := 100000*‖residual v‖^2 + 100*slack v - D v
  + ‖v 0‖^2/40 + B2 v/200 + ‖v 15‖^2/50

lemma angle (v : V) (a : Atom v) :
    ∃ z : ℂ, ‖z‖=1 ∧ (z*v 8).im^2 + (z*v 4).im^2 + (z*v 2).im^2 + (z*v 1).im^2 ≤ F v := by
  obtain ⟨z,hz,g⟩ := rotate (v 8+v 4+v 2+v 1)
  refine ⟨z,hz,?_⟩
  let x := fun i => z*v i
  have im : (x 8).im+(x 4).im+(x 2).im+(x 1).im=0 := by
    simpa only [x,mul_add,Complex.add_im] using g
  obtain ⟨p,q,r,s,t,u,_⟩ := ties a
  have E (i j : Ix) : x i*x j=z^2*(v i*v j) := by unfold x; ring
  have H : x 8*x 4+2*(x 8*x 2+x 8*x 1+x 4*x 2+x 4*x 1+x 2*x 1) =
      z^2*(v 0*residual v) := by
    simp only [E,p,q,r,s,t,u,residual]; ring
  have T := Complex.re_le_norm (z^2*(v 0*residual v))
  rw [norm_mul,norm_pow,hz,one_pow,one_mul,norm_mul,← H] at T
  have P (i j : Ix) : pair (v i) (v j) = (x i).re*(x j).re + (x i).im*(x j).im := by
    unfold pair
    rw [← cp hz]; simp [x,Complex.mul_re]; ring
  simp only [Complex.add_re,Complex.mul_re,two_mul,zero_mul,sub_zero] at T
  unfold F slack defect
  simp only [P]
  change (x 8).im^2 + (x 4).im^2 + (x 2).im^2 + (x 1).im^2 ≤ _
  have Z := congrArg (fun t : ℝ => t^2) im
  dsimp at Z
  linarith only [T,Z,sq_nonneg ((x 8).im+(x 4).im),sq_nonneg (x 2).im,sq_nonneg (x 1).im]
lemma wedge (z a b : ℂ) (hz : ‖z‖=1) :
    (a*conj b).im^2 ≤ (‖a‖^2+‖b‖^2)*((z*a).im^2+(z*b).im^2) := by
  have t (x : ℂ) : ‖x‖^2 = (z*x).re^2+(z*x).im^2 := by
    rw [← show ‖z*x‖=‖x‖ by rw [norm_mul,hz,one_mul],Complex.sq_norm,Complex.normSq_apply]
    ring
  rw [← cp hz,t a,t b]
  generalize z*a=x; generalize z*b=y
  simp only [Complex.mul_im,Complex.conj_im,Complex.conj_re]
  linarith only [sq_nonneg (x.re*x.im+y.re*y.im),sq_nonneg (x.im^2+y.im^2)]

lemma diff (a b c d : ℂ) :
    pair (a*b) (c*d) - pair (b*d) (a*c) =
    -2*(a*conj d).im*(b*conj c).im := by
  simp only [pair,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring
lemma d_bound (v : V) (a : Atom v) :
    ‖v 0‖ ^ 2 * |D v| ≤ ‖v 0‖ * B v * F v ∧ 0 ≤ F v := by
  obtain ⟨z,hz,g⟩ := angle v a
  have hf : 0 ≤ F v := le_trans (by positivity) g
  refine ⟨?_,hf⟩
  obtain ⟨p,q,_,_,t,u,_⟩ := ties a
  have scaleP (m i j : ℂ) : pair (m*i) (m*j) = ‖m‖^2 * pair i j := by
    unfold pair
    rw [map_mul,show m*i*(conj m*conj j)=m*conj m*(i*conj j) by ring,
      Complex.mul_conj, Complex.sq_norm,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
  have dd := diff (v 8) (v 4) (v 2) (v 1)
  rw [p,q,t,u,scaleP,scaleP,← mul_sub] at dd
  have e : ‖v 0‖^2 * D v = _ := dd
  have m : (‖v 8‖^2+‖v 1‖^2)*(‖v 4‖^2+‖v 2‖^2) ≤ (‖v 0‖*B v)^2 := by
    have h : B v^2=B2 v := Real.sq_sqrt (by unfold B2; positivity)
    rw [mul_pow,h,add_mul,mul_add,mul_add,← mul_pow,← mul_pow,← mul_pow,← mul_pow,
      mul_comm (‖v 1‖) (‖v 4‖),mul_comm (‖v 1‖) (‖v 2‖)]
    simp only [← norm_mul,p,q,t,u]
    simp only [norm_mul,mul_pow,B2]
    linarith only [sq_nonneg (‖v 0‖ * ‖v 9‖),sq_nonneg (‖v 0‖ * ‖v 6‖)]
  let y := fun i => (z*v i).im
  have n : 4*((y 8)^2+(y 1)^2)*((y 4)^2+(y 2)^2) ≤ F v ^ 2 := by
    have l : (y 8)^2+(y 1)^2+((y 4)^2+(y 2)^2) ≤ F v := by
      unfold y;linarith
    linarith only [pow_le_pow_left₀ (by positivity) l 2,
      sq_nonneg ((y 8)^2+(y 1)^2-((y 4)^2+(y 2)^2))]
  have b0 : 0 ≤ B v := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs,← mul_pow,e,mul_pow (‖v 0‖*B v)]
  have zz := mul_le_mul (wedge z (v 8) (v 1) hz) (wedge z (v 4) (v 2) hz) (by positivity) (by positivity)
  have yy := mul_le_mul m n (by positivity) (by positivity)
  unfold y at yy
  linarith only [zz,yy]
theorem blockPositive (v : V) (a : Atom v) : 0 ≤ W v := by
  obtain ⟨e,f⟩ := d_bound v a
  have H : B v^2=B2 v := Real.sq_sqrt (by unfold B2; positivity)
  have h : 0 ≤ B v := Real.sqrt_nonneg _
  have : D v ≤ 100*F v + B2 v/200 + ‖v 15‖^2/50 := by
    by_cases q : B v < 100 * ‖v 0‖
    · have h0 : 0 < ‖v 0‖ := by linarith
      have k : |D v| ≤ 100 * F v := by
        apply le_of_mul_le_mul_left _ (sq_pos_of_pos h0)
        linarith only [e,mul_le_mul_of_nonneg_right q.le (mul_nonneg h0.le f)]
      linarith only [k,le_abs_self (D v),H,sq_nonneg (B v),sq_nonneg ‖v 15‖]
    · obtain ⟨_,_,_,_,_,_,p,t,_⟩ := ties a
      have bound {i j : Ix} (g : v i*v j=v 0*v 15) : |pair (v i) (v j)| ≤ ‖v 0‖*‖v 15‖ := by
        apply le_trans (Complex.abs_re_le_norm _)
        rw [norm_mul,Complex.norm_conj,← norm_mul,g,norm_mul]
      linarith only [neg_le_abs (pair (v 5) (v 10)),le_abs_self (pair (v 12) (v 3)),
        bound p,bound t,sq_nonneg (B v-2*‖v 15‖),H,f,
        mul_le_mul_of_nonneg_right (le_of_not_gt q) (norm_nonneg (v 15)),
        show D v = pair (v 12) (v 3)-pair (v 5) (v 10) from rfl]
  unfold W
  unfold F at this
  linarith only [this,sq_nonneg (‖v 0‖-2000*‖residual v‖)]
end
end Rank15
