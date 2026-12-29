import Core
import Mathlib.Tactic.IntervalCases
open scoped ComplexConjugate
open Finset
namespace Rank15
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

noncomputable def tw (v : V) (A : Mat) : Mat := fun i j => (1+v i*conj (v j))/2 * A i j
lemma tw_ok (v : V) (av : Atom v) {A : Mat} (h : FullySeparable A) :
    FullySeparable (tw v A) := by
  have g : FullySeparable (fun i j => v i * conj (v j) * A i j) := by
    obtain ⟨n,x,hx,ex⟩ := h
    refine ⟨n,fun k i => v i * x k i,fun k => amul av (hx k),fun i j => ?_⟩
    dsimp only
    rw [← ex, mul_sum]
    apply sum_congr rfl
    intro k _
    rw [map_mul]; ring
  convert scale (plus h g) (1/2) (by norm_num) using 1
  funext i j
  simp [tw]; ring

def wt (i : Ix) : ℕ := if i=0 then 0 else if i=1 then 1 else if i=2 then 1 else if i=3 then 2 else if i=4 then 1 else if i=5 then 2 else if i=6 then 2 else if i=7 then 3 else if i=8 then 1 else if i=9 then 2 else if i=10 then 2 else if i=11 then 3 else if i=12 then 2 else if i=13 then 3 else if i=14 then 3 else 4
def phase (z : ℂ) (i : Ix) := z^wt i
lemma phase_ok (z : ℂ) : Atom (phase z) := by
  refine ⟨col 1 z,col 1 z,col 1 z,col 1 z,?_⟩
  funext i
  fin_cases i
  · change z^0 = (1) * (1) * (1) * (1)
    ring
  · change z^1 = (1) * (1) * (1) * (z)
    ring
  · change z^1 = (1) * (1) * (z) * (1)
    ring
  · change z^2 = (1) * (1) * (z) * (z)
    ring
  · change z^1 = (1) * (z) * (1) * (1)
    ring
  · change z^2 = (1) * (z) * (1) * (z)
    ring
  · change z^2 = (1) * (z) * (z) * (1)
    ring
  · change z^3 = (1) * (z) * (z) * (z)
    ring
  · change z^1 = (z) * (1) * (1) * (1)
    ring
  · change z^2 = (z) * (1) * (1) * (z)
    ring
  · change z^2 = (z) * (1) * (z) * (1)
    ring
  · change z^3 = (z) * (1) * (z) * (z)
    ring
  · change z^2 = (z) * (z) * (1) * (1)
    ring
  · change z^3 = (z) * (z) * (1) * (z)
    ring
  · change z^3 = (z) * (z) * (z) * (1)
    ring
  · change z^4 = (z) * (z) * (z) * (z)
    ring
lemma root8 : ∃ z : ℂ, z^4 = -1 ∧ z*conj z = 1 := by
  let r : ℂ := ↑(Real.sqrt 2)
  have h : r^2=2 := by unfold r; exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have g : conj r = r := Complex.conj_ofReal _
  refine ⟨(1+Complex.I)*r/2,?_,?_⟩
  · have e : ((1+Complex.I)*r/2)^2=Complex.I := by
      rw [div_pow,mul_pow,h]
      linear_combination (1/2:ℂ) * Complex.I_sq
    rw [show (4:ℕ)=2*2 by decide,pow_mul,e,Complex.I_sq]
  · rw [map_div₀,map_mul,map_add,map_one,Complex.conj_I,g,map_ofNat]
    linear_combination ((1-Complex.I^2)/4) * h - (1/2:ℂ) * Complex.I_sq
lemma phase_id (z : ℂ) (h : z^4= -1) (g : z*conj z=1) (a b : ℕ)
    (ha : a ≤ 4) (hb : b ≤ 4) :
    (1+z^a * conj (z^b))/2 * ((1+Complex.I^a * conj (Complex.I^b))/2 *
      ((1+(-1:ℂ)^a * conj ((-1:ℂ)^b))/2)) = if a=b then 1 else 0 := by
  have hh : (conj z)^4= -1 := by rw [← map_pow,h,map_neg,map_one]
  interval_cases a <;> interval_cases b <;>
    norm_num [map_pow,Complex.conj_I,h,hh,Complex.I_sq,show Complex.I^3= -Complex.I by
      rw [pow_succ,Complex.I_sq,neg_one_mul],show Complex.I^4=1 by
      rw [show (4:ℕ)=2*2 by decide,pow_mul,Complex.I_sq];norm_num] <;>
    first | ring1 | rw [← mul_pow,g]; norm_num | rw [g]; norm_num

def dephase (A : Mat) : Mat := fun i j => if wt i = wt j then A i j else 0
lemma dep_ok {A : Mat} (h : FullySeparable A) : FullySeparable (dephase A) := by
  obtain ⟨z,hz,gz⟩ := root8
  have bd (i : Ix) : wt i ≤ 4 := by fin_cases i <;> decide
  convert tw_ok _ (phase_ok z) (tw_ok _ (phase_ok Complex.I) (tw_ok _ (phase_ok (-1)) h)) using 1
  funext i j
  simp only [tw,phase,dephase]
  rw [← mul_assoc _ _ (A i j),← mul_assoc _ _ (A i j),
    phase_id z hz gz _ _ (bd i) (bd j)]
  split <;> simp

def polarity0 (i : Ix) : Bool := if i=0 then true else if i=1 then false else if i=2 then true else if i=3 then false else if i=4 then true else if i=5 then false else if i=6 then true else if i=7 then false else if i=8 then false else if i=9 then true else if i=10 then false else if i=11 then true else if i=12 then false else if i=13 then true else if i=14 then false else true
def sign0 (i : Ix) : ℂ := if polarity0 i then 1 else -1
lemma signs0 : Atom sign0 := by
  refine ⟨col 1 (-1),col 1 1,col 1 1,col 1 (-1),?_⟩
  funext i
  fin_cases i
  · change 1 = (1) * (1) * (1) * (1)
    ring
  · change (-1) = (1) * (1) * (1) * (-1)
    ring
  · change 1 = (1) * (1) * (1) * (1)
    ring
  · change (-1) = (1) * (1) * (1) * (-1)
    ring
  · change 1 = (1) * (1) * (1) * (1)
    ring
  · change (-1) = (1) * (1) * (1) * (-1)
    ring
  · change 1 = (1) * (1) * (1) * (1)
    ring
  · change (-1) = (1) * (1) * (1) * (-1)
    ring
  · change (-1) = (-1) * (1) * (1) * (1)
    ring
  · change 1 = (-1) * (1) * (1) * (-1)
    ring
  · change (-1) = (-1) * (1) * (1) * (1)
    ring
  · change 1 = (-1) * (1) * (1) * (-1)
    ring
  · change (-1) = (-1) * (1) * (1) * (1)
    ring
  · change 1 = (-1) * (1) * (1) * (-1)
    ring
  · change (-1) = (-1) * (1) * (1) * (1)
    ring
  · change 1 = (-1) * (1) * (1) * (-1)
    ring

def polarity1 (i : Ix) : Bool := if i=0 then true else if i=1 then false else if i=2 then true else if i=3 then false else if i=4 then false else if i=5 then true else if i=6 then false else if i=7 then true else if i=8 then true else if i=9 then false else if i=10 then true else if i=11 then false else if i=12 then false else if i=13 then true else if i=14 then false else true
def sign1 (i : Ix) : ℂ := if polarity1 i then 1 else -1
lemma signs1 : Atom sign1 := by
  refine ⟨col 1 1,col 1 (-1),col 1 1,col 1 (-1),?_⟩
  funext i
  fin_cases i
  · change 1 = (1) * (1) * (1) * (1)
    ring
  · change (-1) = (1) * (1) * (1) * (-1)
    ring
  · change 1 = (1) * (1) * (1) * (1)
    ring
  · change (-1) = (1) * (1) * (1) * (-1)
    ring
  · change (-1) = (1) * (-1) * (1) * (1)
    ring
  · change 1 = (1) * (-1) * (1) * (-1)
    ring
  · change (-1) = (1) * (-1) * (1) * (1)
    ring
  · change 1 = (1) * (-1) * (1) * (-1)
    ring
  · change 1 = (1) * (1) * (1) * (1)
    ring
  · change (-1) = (1) * (1) * (1) * (-1)
    ring
  · change 1 = (1) * (1) * (1) * (1)
    ring
  · change (-1) = (1) * (1) * (1) * (-1)
    ring
  · change (-1) = (1) * (-1) * (1) * (1)
    ring
  · change 1 = (1) * (-1) * (1) * (-1)
    ring
  · change (-1) = (1) * (-1) * (1) * (1)
    ring
  · change 1 = (1) * (-1) * (1) * (-1)
    ring

def polarity2 (i : Ix) : Bool := if i=0 then true else if i=1 then false else if i=2 then false else if i=3 then true else if i=4 then true else if i=5 then false else if i=6 then false else if i=7 then true else if i=8 then true else if i=9 then false else if i=10 then false else if i=11 then true else if i=12 then true else if i=13 then false else if i=14 then false else true
def sign2 (i : Ix) : ℂ := if polarity2 i then 1 else -1
lemma signs2 : Atom sign2 := by
  refine ⟨col 1 1,col 1 1,col 1 (-1),col 1 (-1),?_⟩
  funext i
  fin_cases i
  · change 1 = (1) * (1) * (1) * (1)
    ring
  · change (-1) = (1) * (1) * (1) * (-1)
    ring
  · change (-1) = (1) * (1) * (-1) * (1)
    ring
  · change 1 = (1) * (1) * (-1) * (-1)
    ring
  · change 1 = (1) * (1) * (1) * (1)
    ring
  · change (-1) = (1) * (1) * (1) * (-1)
    ring
  · change (-1) = (1) * (1) * (-1) * (1)
    ring
  · change 1 = (1) * (1) * (-1) * (-1)
    ring
  · change 1 = (1) * (1) * (1) * (1)
    ring
  · change (-1) = (1) * (1) * (1) * (-1)
    ring
  · change (-1) = (1) * (1) * (-1) * (1)
    ring
  · change 1 = (1) * (1) * (-1) * (-1)
    ring
  · change 1 = (1) * (1) * (1) * (1)
    ring
  · change (-1) = (1) * (1) * (1) * (-1)
    ring
  · change (-1) = (1) * (1) * (-1) * (1)
    ring
  · change 1 = (1) * (1) * (-1) * (-1)
    ring

def allowed (i j : Ix) := i=j ∨ (wt i = 2 ∧ i.val+j.val=15)
instance (i j : Ix) : Decidable (allowed i j) := by unfold allowed; infer_instance
lemma table (i j : Ix) :
    allowed i j ↔ (wt i=wt j ∧ polarity0 i=polarity0 j ∧ polarity1 i=polarity1 j ∧ polarity2 i=polarity2 j) := by
  fin_cases i <;> fin_cases j <;> decide
def keep (A : Mat) : Mat := fun i j => if allowed i j then A i j else 0
lemma keep_ok {A : Mat} (h : FullySeparable A) : FullySeparable (keep A) := by
  convert tw_ok _ signs0 (tw_ok _ signs1 (tw_ok _ signs2 (dep_ok h))) using 1
  funext i j
  have mask (b c : Bool) (x : ℂ) :
      (1+(if b then (1:ℂ) else -1)*conj (if c then (1:ℂ) else -1))/2*x =
      if b=c then x else 0 := by cases b <;> cases c <;> norm_num
  simp only [keep,tw,sign0,sign1,sign2,mask,dephase,table]
  split_ifs <;> simp_all
end Rank15
