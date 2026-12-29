import Twirl
import Necessity
open scoped ComplexConjugate
open Finset
namespace Rank15
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

abbrev RMat := Ix → Ix → ℝ
def Sep (A : RMat) := FullySeparable (fun i j => ↑(A i j))
lemma addR {A B : RMat} (h : Sep A) (g : Sep B) : Sep (A+B) := by
  unfold Sep
  simp only [Pi.add_apply,Complex.ofReal_add]
  exact plus h g
lemma mulR {A : RMat} (h : Sep A) (t : ℝ) (ht : 0 ≤ t) : Sep (fun i j => t*A i j) := by
  unfold Sep
  simp only [Complex.ofReal_mul]
  exact scale h t ht
def big (v : Ix → ℝ) : RMat := fun i j => if allowed i j then v i*v j else 0
def small (v : Ix → ℝ) : RMat := fun i j => if wt i=wt j then v i*v j else 0
lemma big_ok {v : Ix → ℝ} (h : Atom (fun i => ↑(v i))) : Sep (big v) := by
  unfold Sep
  convert keep_ok (single h) using 1
  funext i j
  simp [big,keep,op,apply_ite Complex.ofReal]
lemma small_ok {v : Ix → ℝ} (h : Atom (fun i => ↑(v i))) : Sep (small v) := by
  unfold Sep
  convert dep_ok (single h) using 1
  funext i j
  simp [small,dephase,op,apply_ite Complex.ofReal]

def basis (k : Ix) : V := fun i => if i=k then 1 else 0
lemma basis_ok (k : Ix) : Atom (basis k) := by
  fin_cases k
  · refine ⟨col 1 0,col 1 0,col 1 0,col 1 0,?_⟩
    funext i
    fin_cases i <;> simp (config := {decide := true}) [basis,prod4,col,Fin.ext_iff]
  · refine ⟨col 1 0,col 1 0,col 1 0,col 0 1,?_⟩
    funext i
    fin_cases i <;> simp (config := {decide := true}) [basis,prod4,col,Fin.ext_iff]
  · refine ⟨col 1 0,col 1 0,col 0 1,col 1 0,?_⟩
    funext i
    fin_cases i <;> simp (config := {decide := true}) [basis,prod4,col,Fin.ext_iff]
  · refine ⟨col 1 0,col 1 0,col 0 1,col 0 1,?_⟩
    funext i
    fin_cases i <;> simp (config := {decide := true}) [basis,prod4,col,Fin.ext_iff]
  · refine ⟨col 1 0,col 0 1,col 1 0,col 1 0,?_⟩
    funext i
    fin_cases i <;> simp (config := {decide := true}) [basis,prod4,col,Fin.ext_iff]
  · refine ⟨col 1 0,col 0 1,col 1 0,col 0 1,?_⟩
    funext i
    fin_cases i <;> simp (config := {decide := true}) [basis,prod4,col,Fin.ext_iff]
  · refine ⟨col 1 0,col 0 1,col 0 1,col 1 0,?_⟩
    funext i
    fin_cases i <;> simp (config := {decide := true}) [basis,prod4,col,Fin.ext_iff]
  · refine ⟨col 1 0,col 0 1,col 0 1,col 0 1,?_⟩
    funext i
    fin_cases i <;> simp (config := {decide := true}) [basis,prod4,col,Fin.ext_iff]
  · refine ⟨col 0 1,col 1 0,col 1 0,col 1 0,?_⟩
    funext i
    fin_cases i <;> simp (config := {decide := true}) [basis,prod4,col,Fin.ext_iff]
  · refine ⟨col 0 1,col 1 0,col 1 0,col 0 1,?_⟩
    funext i
    fin_cases i <;> simp (config := {decide := true}) [basis,prod4,col,Fin.ext_iff]
  · refine ⟨col 0 1,col 1 0,col 0 1,col 1 0,?_⟩
    funext i
    fin_cases i <;> simp (config := {decide := true}) [basis,prod4,col,Fin.ext_iff]
  · refine ⟨col 0 1,col 1 0,col 0 1,col 0 1,?_⟩
    funext i
    fin_cases i <;> simp (config := {decide := true}) [basis,prod4,col,Fin.ext_iff]
  · refine ⟨col 0 1,col 0 1,col 1 0,col 1 0,?_⟩
    funext i
    fin_cases i <;> simp (config := {decide := true}) [basis,prod4,col,Fin.ext_iff]
  · refine ⟨col 0 1,col 0 1,col 1 0,col 0 1,?_⟩
    funext i
    fin_cases i <;> simp (config := {decide := true}) [basis,prod4,col,Fin.ext_iff]
  · refine ⟨col 0 1,col 0 1,col 0 1,col 1 0,?_⟩
    funext i
    fin_cases i <;> simp (config := {decide := true}) [basis,prod4,col,Fin.ext_iff]
  · refine ⟨col 0 1,col 0 1,col 0 1,col 0 1,?_⟩
    funext i
    fin_cases i <;> simp (config := {decide := true}) [basis,prod4,col,Fin.ext_iff]
def diag (v : Ix → ℝ) : RMat := fun i j => if i=j then v i else 0
lemma diag_ok (v : Ix → ℝ) (h : ∀ i, 0 ≤ v i) : Sep (diag v) := by
  unfold Sep FullySeparable
  refine ⟨16,fun k i => (Real.sqrt (v k):ℂ)*basis k i,fun k => ascale (basis_ok k) _,?_⟩
  intro i j
  dsimp only
  rw [sum_eq_single i]
  · simp only [basis,if_pos rfl,mul_one,diag]
    by_cases e : i=j
    · subst j
      simp [← pow_two,← Complex.ofReal_pow,Real.sq_sqrt (h i)]
    · simp [e,Ne.symm e]
  · intro b _ hb
    simp [basis,Ne.symm hb]
  · simp

end Rank15