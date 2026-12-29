import Projection
open scoped ComplexConjugate
open Finset
namespace Rank15
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

noncomputable section
theorem costP : cost P = -53/2100 := by
  have h : P = fun i j => ((↑(1/21:ℝ)):ℂ)*K i j + ((0:ℝ):ℂ)*id16 i j := by
    funext i j; simp [P];ring
  rw [h,cost_linear,exact_values.1]
  norm_num

def psi : V := fun i => ((Real.sqrt 21:ℂ)⁻¹)*w i
lemma oo (i j : Ix) : op psi i j = (w i * conj (w j))/21 := by
  let s : ℂ := (Real.sqrt 21:ℂ)
  have h : s^2=21 := by unfold s;exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 21)
  simp only [op,psi,map_mul,map_inv₀,Complex.conj_ofReal]
  change s⁻¹*w i*(s⁻¹*conj (w j))=_
  rw [show s⁻¹*w i*(s⁻¹*conj (w j)) = (w i*conj (w j))/(s^2) by ring,h]
theorem unitPsi : ∑ i, ‖psi i‖^2 = 1 := by
  have e : (↑(∑ i, ‖psi i‖^2) : ℂ) = 1 := by
    rw [Complex.ofReal_sum]
    have h (i : Ix) : (↑(‖psi i‖^2) : ℂ) = conj (w i)*w i * (21:ℂ)⁻¹ := by
      rw [Complex.sq_norm,← Complex.mul_conj]
      change op psi i i = _
      rw [oo]; ring
    simp only [h,← sum_mul]
    change innerW w * (21:ℂ)⁻¹ = _
    rw [length];norm_num
  exact_mod_cast e
theorem projector (i j : Ix) : P i j = id16 i j - op psi i j := by rw [oo,p_formula]
theorem unit_excess : W psi = cost id16 + 53/2100 := by
  have h : P = fun i j => ((1:ℝ):ℂ)*id16 i j + ((-1:ℝ):ℂ)*op psi i j := by
    funext i j;simp [projector,sub_eq_add_neg]
  have g := costP
  rw [h,cost_linear,cost_op] at g
  linarith
theorem density : ¬ FullySeparable (fun i j => P i j / 15) := by
  have g := noise 0 (by norm_num)
  convert g using 2
  funext i j; simp [noisy,P];ring

namespace Edges
def normalized (u : Edges) : Mat := fun i j => u.target i j / (u.N:ℂ)
theorem normalized_criterion (u : Edges) (p : u.pos) (h : u.lorentz) :
    FullySeparable u.normalized ↔ u.eqs := by
  have a : 0 < u.N := by
    have b := p.1
    unfold N
    positivity
  rw [← classification u p h]
  constructor
  · intro H
    convert scale H _ a.le using 1
    funext i j; dsimp only [normalized]
    rw [mul_div_cancel₀ _ (by exact_mod_cast a.ne')]
  · intro H
    convert scale H u.N⁻¹ (by positivity) using 1
    funext i j; simp [normalized,div_eq_mul_inv,mul_comm]
/-- Signature (1,3) by a real change of coordinates with trivial kernel. -/
structure Form where
  x : ℝ
  y : ℝ
  z : ℝ
  t : ℝ
def Form.val (v : Form) (a b c d : ℝ) := v.x*a+v.y*b+v.z*c+v.t*d
def signature (u : Edges) := ∃ l m n p : Form, (∀ a b c d, u.Q a b c d =
    (l.val a b c d)^2-(m.val a b c d)^2-(n.val a b c d)^2-(p.val a b c d)^2) ∧
  ∀ a b c d, l.val a b c d=0 → m.val a b c d=0 → n.val a b c d=0 → p.val a b c d=0 →
    a=0 ∧ b=0 ∧ c=0 ∧ d=0
theorem sig_implies (u : Edges) (s : u.signature) : u.lorentz := by
  obtain ⟨l,m,n,p,h,g⟩ := s
  refine ⟨l.x,l.y,l.z,l.t,?_⟩
  intro a b c d e
  change l.val a b c d=0 at e
  by_cases f : u.Q a b c d < 0
  · exact Or.inr f
  left
  have t := le_of_not_gt f
  rw [h,e] at t
  apply g _ _ _ _ e <;> apply sq_eq_zero_iff.mp <;>
    linarith only [t,sq_nonneg (m.val a b c d),sq_nonneg (n.val a b c d),sq_nonneg (p.val a b c d)]
theorem signature_criterion (u : Edges) (p : u.pos) (h : u.signature) :
    FullySeparable u.normalized ↔ u.eqs := u.normalized_criterion p (u.sig_implies h)
end Edges
end
end Rank15
