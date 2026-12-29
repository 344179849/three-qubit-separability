import Core
open scoped ComplexConjugate
open Finset
namespace Rank15
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

/- Each mask picks a nonempty side of a bipartition. We use the side
   excluding the most significant bit, so the seven masks are 1 through 7. -/
def left (m : ℕ) (i : Ix) := i.val &&& m
def right (m : ℕ) (i : Ix) := i.val - left m i
def cutAtom (m : ℕ) (v : V) := ∃ f g : ℕ → ℂ, ∀ i, v i = f (left m i) * g (right m i)
def cutSep (m : ℕ) (M : Mat) :=
  ∃ n : ℕ, ∃ x : Fin n → V, (∀ k, cutAtom m (x k)) ∧ ∀ i j, ∑ k, op (x k) i j = M i j
lemma cutPlus {m : ℕ} {A B : Mat} (a : cutSep m A) (b : cutSep m B) : cutSep m (A+B) := by
  obtain ⟨n,x,hx,ex⟩ := a
  obtain ⟨l,y,hy,ey⟩ := b
  refine ⟨n+l, Fin.append x y, ?_, fun i j => ?_⟩
  · intro k
    refine Fin.addCases ?_ ?_ k
    · intro t; rw [Fin.append_left]; exact hx t
    · intro t; rw [Fin.append_right]; exact hy t
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,ex,ey,Pi.add_apply]
lemma cutScale {m : ℕ} {A : Mat} (h : cutSep m A) (t : ℝ) (ht : 0 ≤ t) :
    cutSep m (fun i j => (t:ℂ)*A i j) := by
  obtain ⟨n,x,hx,ex⟩ := h
  refine ⟨n,fun k i => (Real.sqrt t:ℂ)*x k i,?_,fun i j => ?_⟩
  · intro k
    obtain ⟨f,g,h⟩ := hx k
    refine ⟨fun i => (Real.sqrt t:ℂ)*f i,g,?_⟩
    intro i;dsimp only; rw [h,mul_assoc]
  · dsimp only;rw [← ex,mul_sum]
    apply sum_congr rfl
    intro k _
    unfold op
    rw [map_mul,Complex.conj_ofReal]
    have ht' : (Real.sqrt t:ℂ)^2 = (t:ℂ) := by exact_mod_cast Real.sq_sqrt ht
    linear_combination (x k i * conj (x k j)) * ht'
structure Packet where
  f : ℕ → ℤ
  h : ℕ → ℤ
  g : ℕ → ℤ
  k : ℕ → ℤ
  reps : ℕ
  imag : Bool
namespace Packet
variable (m : ℕ) (p : Packet)
def A (i : Ix) := p.f (left m i)*p.g (right m i)
def B (i : Ix) := p.f (left m i)*p.k (right m i)+p.h (left m i)*p.g (right m i)
def C (i : Ix) := p.h (left m i)*p.k (right m i)
def entry (i j : Ix) : ℤ := p.reps * (if p.imag then (p.A m i-p.C m i)*(p.A m j-p.C m j)+p.B m i*p.B m j else p.A m i*p.A m j+p.B m i*p.B m j+p.C m i*p.C m j)
def vec (z : ℂ) (i : Ix) : ℂ := p.A m i + z*p.B m i + z^2*p.C m i
lemma term (z : ℂ) : cutSep m (op (p.vec m z)) := by
  refine ⟨1,fun _ => p.vec m z,fun _ => ⟨fun i => p.f i+z*p.h i, fun i => p.g i+z*p.k i,?_⟩,
    fun i j => by simp⟩
  intro i
  simp [vec,A,B,C];ring
lemma average (a b c d e f : ℤ) :
    let V := fun (z : ℂ) => ((a:ℂ)+z*b+z^2*c)*conj ((d:ℂ)+z*e+z^2*f)
    V 1 + V (-1) + V Complex.I + V (-Complex.I) =
    (4:ℂ)*(a*d+b*e+c*f:ℤ) := by
  dsimp only
  simp only [map_add,map_mul,map_pow,map_intCast,map_one,map_neg,Complex.conj_I,
    Int.cast_add,Int.cast_mul,Complex.I_sq,neg_sq]
  ring_nf
  simp [Complex.I_sq]
  ring
lemma imaginary (a b c d e f : ℤ) :
    let V := fun (z : ℂ) => ((a:ℂ)+z*b+z^2*c)*conj ((d:ℂ)+z*e+z^2*f)
    V Complex.I + V (-Complex.I) = (2:ℂ)*((a-c)*(d-f)+b*e:ℤ) := by
  dsimp only
  simp only [map_add,map_mul,map_pow,map_intCast,map_neg,Complex.conj_I,Int.cast_sub,
    Int.cast_add,Int.cast_mul,Complex.I_sq,neg_sq]
  ring_nf
  simp [Complex.I_sq]
lemma ok : cutSep m (fun i j => (p.entry m i j:ℂ)) := by
  by_cases eq : p.imag = true
  · have h := cutPlus (p.term m Complex.I) (p.term m (-Complex.I))
    convert cutScale h (p.reps/2) (by positivity) using 1
    funext i j
    dsimp only [Pi.add_apply,op,vec]
    rw [imaginary]
    simp [entry,eq]; ring
  have h := cutPlus (cutPlus (cutPlus (p.term m 1) (p.term m (-1))) (p.term m Complex.I))
    (p.term m (-Complex.I))
  convert cutScale h (p.reps/4) (by positivity) using 1
  funext i j
  dsimp only [Pi.add_apply,op,vec]
  rw [average]
  simp [entry,eq]; ring
end Packet
def cert (m : ℕ) (l : List Packet) (i j : Ix) : ℤ := (l.map (fun p => p.entry m i j)).sum
lemma cert_ok (m : ℕ) (l : List Packet) : cutSep m (fun i j => (cert m l i j:ℂ)) := by
  induction l with
  | nil => exact ⟨0,fun _ i => 0,fun k => Fin.elim0 k,fun i j => by simp [cert]⟩
  | cons p l ih =>
    convert cutPlus (p.ok m) ih using 1
    funext i j
    simp [cert]

def wi (i : Ix) : ℤ :=
  if i=12 then 1 else if i=10 ∨ i=9 ∨ i=6 ∨ i=5 ∨ i=3 then 2 else 0
def ki (i j : Ix) := (if i=j then (21:ℤ) else 0)-wi i*wi j
lemma kCast (i j : Ix) : (ki i j:ℂ) = K i j := by
  have eq (k : Ix) : (wi k:ℂ)=w k ∧ conj (w k)=w k := by
    unfold wi w; split_ifs <;> simp [map_ofNat]
  unfold ki K
  rw [Int.cast_sub,Int.cast_mul,(eq i).1,(eq j).1,(eq j).2]
  split <;> norm_num
theorem from_cert (m : ℕ) (l : List Packet) (h : ∀ i j, cert m l i j = 20*ki i j) : cutSep m K := by
  convert cutScale (cert_ok m l) (1/20) (by norm_num) using 1
  funext i j; dsimp only; rw [h, Int.cast_mul,kCast];push_cast;ring
end Rank15