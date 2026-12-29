import Rank15
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Order
open scoped ComplexConjugate
open Finset
namespace Rank15
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

abbrev Ix := Fin 16
abbrev Mat := Ix → Ix → ℂ
def Atom (v : V) := ∃ A B C D, v = prod4 A B C D
def op (x : V) : Mat := fun i j => x i * conj (x j)
def col (a b : ℂ) : Site := fun i => if i=0 then a else b
lemma amul {x y : V} (a : Atom x) (b : Atom y) : Atom (fun i => x i * y i) := by
  obtain ⟨A,B,C,D,rfl⟩ := a
  obtain ⟨P,Q,R,S,rfl⟩ := b
  exact ⟨A*P,B*Q,C*R,D*S,by funext i; simp only [prod4,Pi.mul_apply]; ring⟩
lemma ascale {x : V} (a : Atom x) (t : ℂ) : Atom (fun i => t*x i) := by
  obtain ⟨A,B,C,D,rfl⟩ := a
  exact ⟨fun i => t*A i,B,C,D,by funext i; simp only [prod4]; ring⟩
lemma single {x : V} (h : Atom x) : FullySeparable (op x) :=
  ⟨1,fun _ => x,fun _ => h,fun i j => by simp [op]⟩
lemma plus {A B : Mat} (h : FullySeparable A) (g : FullySeparable B) :
    FullySeparable (A+B) := by
  obtain ⟨n,x,hx,ex⟩ := h
  obtain ⟨m,y,hy,ey⟩ := g
  refine ⟨n+m, Fin.append x y, ?_, fun i j => ?_⟩
  · intro k
    refine Fin.addCases ?_ ?_ k
    · intro t; rw [Fin.append_left]; exact hx t
    · intro t; rw [Fin.append_right]; exact hy t
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,ex,ey,Pi.add_apply]
lemma scale {A : Mat} (h : FullySeparable A) (t : ℝ) (ht : 0 ≤ t) :
    FullySeparable (fun i j => (t:ℂ)*A i j) := by
  obtain ⟨n,x,hx,ex⟩ := h
  refine ⟨n,fun k i => (Real.sqrt t : ℂ)*x k i,fun k => ascale (hx k) _,fun i j => ?_⟩
  dsimp only
  rw [← ex,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [map_mul,Complex.conj_ofReal]
  have ht' : (Real.sqrt t:ℂ)^2 = (t:ℂ) := by exact_mod_cast Real.sq_sqrt ht
  linear_combination (x k i * conj (x k j)) * ht'
lemma ties {x : V} (hp : Atom x) :
    x 8 * x 4 = x 0 * x 12 ∧ x 8 * x 2 = x 0 * x 10 ∧
    x 8 * x 1 = x 0 * x 9 ∧ x 4 * x 2 = x 0 * x 6 ∧
    x 4 * x 1 = x 0 * x 5 ∧ x 2 * x 1 = x 0 * x 3 ∧
    x 12 * x 3 = x 0 * x 15 ∧ x 5 * x 10 = x 0 * x 15 ∧
    x 9 * x 6 = x 0 * x 15 := by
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

lemma rotate (s : ℂ) : ∃ z : ℂ, ‖z‖ = 1 ∧ (z*s).im = 0 := by
  by_cases h : s = 0
  · exact ⟨1, by simp, by simp [h]⟩
  refine ⟨conj s / (‖s‖ : ℂ), by simp [norm_div,h], ?_⟩
  rw [div_mul_eq_mul_div,mul_comm (conj s),Complex.mul_conj]
  simp
lemma cp {z : ℂ} (hz : ‖z‖ = 1) (a b : ℂ) : z*a*conj (z*b) = a*conj b := by
  rw [map_mul,show z*a*(conj z*conj b)= z*conj z*(a*conj b) by ring,
    Complex.mul_conj,← Complex.sq_norm,hz]
  simp
end Rank15
