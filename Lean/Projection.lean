import Pairing
import Classification
import Cut1
import Cut2
import Cut3
import Cut4
import Cut5
import Cut6
import Cut7
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
open scoped ComplexConjugate
open Finset
namespace Rank15
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

noncomputable section
def P : Mat := fun i j => K i j / 21
lemma p_formula (i j : Ix) : P i j = id16 i j - w i * conj (w j) / 21 := by
  by_cases h : i=j <;> simp [P,K,id16,h] <;> ring
lemma hermitian (i j : Ix) : conj (P j i) = P i j := by
  by_cases h : i=j <;> simp [p_formula,id16,h,Ne.symm,map_ofNat,mul_comm]
def innerW (x : V) := ∑ j, conj (w j) * x j
lemma length : innerW w = 21 := by
  have ww : ∀ i : Ix, conj (w i) = w i := fun i => (by unfold w;split_ifs <;> simp [map_ofNat])
  unfold innerW
  simp only [ww]
  simp (config := {decide := true}) [Fin.sum_univ_succ,w]
  norm_num
def project : V →ₗ[ℂ] V where
  toFun x i := x i - innerW x / 21 * w i
  map_add' x y := by
    funext i
    simp [innerW,mul_add,sum_add_distrib];ring
  map_smul' a x := by
    funext i
    simp [innerW,mul_left_comm _ a,← mul_sum];ring
lemma represents (x : V) (i : Ix) : project x i = ∑ j, P i j * x j := by
  simp only [p_formula,sub_mul,sum_sub_distrib,id16,ite_mul,one_mul,zero_mul,
    Fintype.sum_ite_eq,project,LinearMap.coe_mk,AddHom.coe_mk,innerW]
  rw [div_eq_mul_inv,sum_mul,sum_mul]
  congr 1
  exact sum_congr rfl fun _ _ => by ring
lemma multiples (z : ℂ) : innerW (z • w) = z*21 := by
  rw [← length]
  simp [innerW,mul_left_comm _ z,mul_sum]
lemma kernel : LinearMap.ker project = Submodule.span ℂ {w} := by
  ext x
  rw [LinearMap.mem_ker,Submodule.mem_span_singleton]
  constructor
  · intro h;refine ⟨innerW x/21,?_⟩
    funext i
    exact (sub_eq_zero.mp (show x i - innerW x / 21*w i=0 from congrFun h i)).symm
  · rintro ⟨a,rfl⟩; funext i
    change a*w i - innerW (a • w)/21*w i=0
    rw [multiples];ring
lemma idempotent (x : V) : project (project x) = project x := by
  have a : project x = x - (innerW x/21) • w := rfl
  have h : project w=0 := by
    funext i
    change w i-innerW w/21*w i=0
    rw [length];ring
  rw [a,map_sub,map_smul,h,smul_zero,sub_zero,a]
theorem rank15 : Module.finrank ℂ (LinearMap.range project) = 15 := by
  have hw : w ≠ 0 := by
    intro e
    have h := length
    rw [e] at h
    norm_num [innerW] at h
  have h := project.finrank_range_add_finrank_ker
  rw [kernel,finrank_span_singleton hw,Module.finrank_pi,Fintype.card_fin] at h
  omega
theorem full_failure : ¬ FullySeparable P := by
  intro h
  apply counterexample
  convert scale h 21 (by norm_num) using 1
  funext i j; simp [P];ring
theorem all_cuts (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 7) : cutSep m P := by
  have g : cutSep m K := by
    interval_cases m
    · exact cut1
    · exact cut2
    · exact cut3
    · exact cut4
    · exact cut5
    · exact cut6
    · exact cut7
  convert cutScale g (1/21) (by norm_num) using 1
  funext i j; simp [P];ring
abbrev Tail (n : ℕ) := Fin n → Fin 2
def extW (n : ℕ) (x : Ix × Tail n) := if x.2=0 then w x.1 else 0
def extP (n : ℕ) (x y : Ix × Tail n) : ℂ :=
  (if x=y then 1 else 0) - extW n x*conj (extW n y)/21
def extSep (n : ℕ) (A : Ix × Tail n → Ix × Tail n → ℂ) :=
  ∃ (l : ℕ) (v : Fin l → V) (f : Fin l → Fin n → Site), (∀ k, Atom (v k)) ∧
  ∀ i j, (∑ k, (v k i.1 * ∏ t, f k t (i.2 t))*conj (v k j.1 * ∏ t, f k t (j.2 t))) = A i j
theorem all_larger (n : ℕ) : ¬ extSep n (extP n) := by
  rintro ⟨l,v,f,a,h⟩
  apply full_failure
  refine ⟨l,fun k i => v k i * ∏ t, f k t 0,?_,?_⟩
  · intro k
    have g := ascale (a k) (∏ t, f k t 0)
    simpa only [mul_comm] using g
  · intro i j
    simpa [extP,extW,p_formula,id16] using h (i,0) (j,0)
end
end Rank15