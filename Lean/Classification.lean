import Assembly
open scoped ComplexConjugate
open Finset
namespace Rank15
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

def middle (a b c d : ℝ) := max (min a b) (min c d)
lemma gap_ok {a b c r : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a ≤ r ∨ b ≤ r ∨ c ≤ r) : 0 ≤ gap a b c r := by
  unfold gap
  have ab := sq_nonneg (r*(a*b))
  have ac := sq_nonneg (r*(a*c))
  have bc := sq_nonneg (r*(b*c))
  rcases h with h|h|h
  · linarith only [ab,ac,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le h 2) (sq_nonneg (b*c))]
  · linarith only [ab,bc,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le h 2) (sq_nonneg (a*c))]
  · linarith only [bc,ac,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le h 2) (sq_nonneg (a*b))]
lemma tri_ok {a b c r : ℝ} (hr : 0 < r)
    (h : r ≤ a ∨ r ≤ b ∨ r ≤ c) : 0 ≤ a^2+b^2+c^2-r^2 := by
  rcases h with h|h|h <;>
    linarith only [pow_le_pow_left₀ hr.le h 2,sq_nonneg a,sq_nonneg b,sq_nonneg c]
lemma rest_ok {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ∀ i, 0 ≤ rest a b c d (middle a b c d) i := by
  let r := middle a b c d
  have hr : 0 < r := lt_max_of_lt_left (lt_min ha hb)
  have low₁ : a ≤ r ∨ b ≤ r := min_le_iff.mp (le_max_left _ _)
  have low₂ : c ≤ r ∨ d ≤ r := min_le_iff.mp (le_max_right _ _)
  have high : (r ≤ a ∧ r ≤ b) ∨ (r ≤ c ∧ r ≤ d) :=
    (le_total (min a b) (min c d)).elim
      (fun e => Or.inr (le_min_iff.mp (max_le e le_rfl)))
      (fun e => Or.inl (le_min_iff.mp (max_le le_rfl e)))
  have mab : (a*b)^2 ≤ mass a b c d := by
    unfold mass;linarith only [sq_nonneg (a*b),sq_nonneg (a*c),sq_nonneg (a*d),sq_nonneg (b*c),sq_nonneg (b*d),sq_nonneg (c*d)]
  have mac : (a*c)^2 ≤ mass a b c d := by
    unfold mass;linarith only [sq_nonneg (a*b),sq_nonneg (a*c),sq_nonneg (a*d),sq_nonneg (b*c),sq_nonneg (b*d),sq_nonneg (c*d)]
  have mad : (a*d)^2 ≤ mass a b c d := by
    unfold mass;linarith only [sq_nonneg (a*b),sq_nonneg (a*c),sq_nonneg (a*d),sq_nonneg (b*c),sq_nonneg (b*d),sq_nonneg (c*d)]
  have mbc : (b*c)^2 ≤ mass a b c d := by
    unfold mass;linarith only [sq_nonneg (a*b),sq_nonneg (a*c),sq_nonneg (a*d),sq_nonneg (b*c),sq_nonneg (b*d),sq_nonneg (c*d)]
  have mbd : (b*d)^2 ≤ mass a b c d := by
    unfold mass;linarith only [sq_nonneg (a*b),sq_nonneg (a*c),sq_nonneg (a*d),sq_nonneg (b*c),sq_nonneg (b*d),sq_nonneg (c*d)]
  have mcd : (c*d)^2 ≤ mass a b c d := by
    unfold mass;linarith only [sq_nonneg (a*b),sq_nonneg (a*c),sq_nonneg (a*d),sq_nonneg (b*c),sq_nonneg (b*d),sq_nonneg (c*d)]
  intro i
  fin_cases i
  · change 0 ≤ r^4*mass a b c d - (a*b*c*d)^2
    apply sub_nonneg.mpr
    rcases low₁ with p|p <;> rcases low₂ with q|q
    · have e := pow_le_pow_left₀ (by positivity) (mul_le_mul p q (by positivity) hr.le) 2
      have f := mul_le_mul e mbd (by positivity) (by positivity)
      linarith only [f]
    · have e := pow_le_pow_left₀ (by positivity) (mul_le_mul p q (by positivity) hr.le) 2
      have f := mul_le_mul e mbc (by positivity) (by positivity)
      linarith only [f]
    · have e := pow_le_pow_left₀ (by positivity) (mul_le_mul p q (by positivity) hr.le) 2
      have f := mul_le_mul e mad (by positivity) (by positivity)
      linarith only [f]
    · have e := pow_le_pow_left₀ (by positivity) (mul_le_mul p q (by positivity) hr.le) 2
      have f := mul_le_mul e mac (by positivity) (by positivity)
      linarith only [f]
  · change 0 ≤ r^2*gap a b c r
    exact mul_nonneg (sq_nonneg _) (gap_ok ha hb hc (by tauto))
  · change 0 ≤ r^2*gap a b d r
    exact mul_nonneg (sq_nonneg _) (gap_ok ha hb hd (by tauto))
  · exact le_rfl
  · change 0 ≤ r^2*gap a c d r
    exact mul_nonneg (sq_nonneg _) (gap_ok ha hc hd (by tauto))
  · exact le_rfl
  · exact le_rfl
  · change 0 ≤ r^4*a^2*(b^2+c^2+d^2-r^2)
    apply mul_nonneg (by positivity); apply tri_ok hr; tauto
  · change 0 ≤ r^2*gap b c d r
    exact mul_nonneg (sq_nonneg _) (gap_ok hb hc hd (by tauto))
  · exact le_rfl
  · exact le_rfl
  · change 0 ≤ r^4*b^2*(a^2+c^2+d^2-r^2)
    apply mul_nonneg (by positivity); apply tri_ok hr; tauto
  · exact le_rfl
  · change 0 ≤ r^4*c^2*(a^2+b^2+d^2-r^2)
    apply mul_nonneg (by positivity); apply tri_ok hr; tauto
  · change 0 ≤ r^4*d^2*(a^2+b^2+c^2-r^2)
    apply mul_nonneg (by positivity); apply tri_ok hr; tauto
  · change 0 ≤ r^4*(mass a b c d-r^4)
    apply mul_nonneg (by positivity)
    apply sub_nonneg.mpr
    rcases high with ⟨x,y⟩|⟨x,y⟩
    · have e := pow_le_pow_left₀ (by positivity) (mul_le_mul x y hr.le ha.le) 2
      linarith only [e,mab]
    · have e := pow_le_pow_left₀ (by positivity) (mul_le_mul x y hr.le hc.le) 2
      linarith only [e,mcd]
theorem constructive {a b c d : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    FullySeparable (fac a b c d).target := by
  let r := middle a b c d
  have hr : 0 < r := lt_max_of_lt_left (lt_min ha hb)
  have h : Sep (total a b c d r) := addR (phaseSum_ok a b c d r) (diag_ok _ (rest_ok ha hb hc hd))
  unfold Sep at h
  convert scale h (r^4)⁻¹ (by positivity) using 1
  funext i j
  dsimp only
  rw [total_eq,Complex.ofReal_inv,Complex.ofReal_pow,← mul_assoc,inv_mul_cancel₀,one_mul]
  exact pow_ne_zero _ (by exact_mod_cast hr.ne')
namespace Edges
theorem sufficient (u : Edges) (pos : u.pos) (h : u.eqs) : FullySeparable u.target := by
  obtain ⟨a,b,c,d,e,f⟩ := pos
  obtain ⟨af,be⟩ := h
  let x := Real.sqrt (u.a*u.b/u.d)
  have hx : 0 < x := Real.sqrt_pos.2 (by positivity)
  have sq : x^2 = u.a*u.b/u.d := Real.sq_sqrt (by positivity)
  have eq : u = fac x (u.a/x) (u.b/x) (u.c/x) := by
    have q : x^2*u.d = u.a*u.b := by rw [sq,div_mul_cancel₀ _ d.ne']
    have q2 : x^2*u.e = u.a*u.c := by
      apply mul_right_cancel₀ d.ne'
      linear_combination u.e*q + u.a*be - u.a*af
    have q3 : x^2*u.f = u.b*u.c := by
      apply mul_right_cancel₀ d.ne'
      linear_combination u.f*q + u.b*be
    have ext {v w : Edges} (A:v.a=w.a) (B:v.b=w.b) (C:v.c=w.c)
        (D:v.d=w.d) (E:v.e=w.e) (F:v.f=w.f) : v=w := by cases v;cases w;congr
    apply ext <;> simp only [fac] <;> field_simp <;> linarith only [q,q2,q3]
  rw [eq]
  exact constructive hx (by positivity) (by positivity) (by positivity)
theorem classification (u : Edges) (pos : u.pos) (h : u.lorentz) :
    FullySeparable u.target ↔ u.eqs := ⟨fun t => u.necessary t h,u.sufficient pos⟩
end Edges
end Rank15