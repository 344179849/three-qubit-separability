import Main
open scoped ComplexConjugate
open Finset
namespace Rank15
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

noncomputable section
def family (t : ℝ) : Edges := ⟨t,1,1,1,1,1⟩
lemma family_lorentz (t : ℝ) (gt : 0<t) (lt : t<4) : (family t).lorentz := by
  refine ⟨2,2,1,1,?_⟩
  intro a b c d h
  have e : 4*(family t).Q a b c d =
      -((4-t)*(a+b)^2+t*(a-b)^2+(c-d)^2) := by
    simp only [Edges.Q,family]
    linear_combination (2*(a+b)+c+d) * h
  by_cases hq : (family t).Q a b c d < 0
  · exact Or.inr hq
  left
  have p := mul_nonneg (sub_nonneg.mpr lt.le) (sq_nonneg (a+b))
  have q := mul_nonneg gt.le (sq_nonneg (a-b))
  have r := sq_nonneg (c-d)
  have s : a+b=0 := by
    apply sq_eq_zero_iff.mp
    apply mul_left_cancel₀ (sub_pos.mpr lt).ne'
    linarith
  have u : a-b=0 := by
    apply sq_eq_zero_iff.mp
    apply mul_left_cancel₀ gt.ne'
    linarith
  have v : c-d=0 := by apply sq_eq_zero_iff.mp;linarith
  and_intros <;> linarith
theorem family_iff (t : ℝ) (gt : 0<t) (lt : t<4) :
    FullySeparable (family t).normalized ↔ t=1 := by
  rw [(family t).normalized_criterion (by simp [Edges.pos,family,gt]) (family_lorentz t gt lt)]
  simp [Edges.eqs,family]
theorem half : (family (1/2)).normalized = P := by
  funext i j
  have h (i : Ix) : (family (1/2)).ket i = w i/2 := by
    fin_cases i <;> simp (config := {decide := true}) [Edges.ket,w,family]
  have g : ((family (1/2)).N:ℂ) = 21/4 := by norm_num [family,Edges.N]
  simp only [Edges.normalized,Edges.target,h,g,map_div₀,map_ofNat,P,K]
  split <;> ring
end
end Rank15