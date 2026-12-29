import QSites
import Mathlib.Data.Matrix.Kronecker

/-! Hildebrand's four-qubit tensor (quant-ph/0702040, Appendix A, Eq. (4)).
The norm and product-state identities below use unnormalized spinors. -/
noncomputable section
namespace Q
open Matrix ThreeQubitMatrixBridge ThreeQubitPauliCoordinates
open scoped Kronecker
set_option maxHeartbeats 1400000

private abbrev I4 := Fin 2 × ProductIndex
private abbrev Ind := Fin 3 × Fin 3 × Fin 3 × Fin 3

private def tensor4 (r : Ind) : Mat I4 :=
  pauli r.1.succ ⊗ₖ (pauli r.2.1.succ ⊗ₖ (pauli r.2.2.1.succ ⊗ₖ pauli r.2.2.2.succ))

private def coeff4 (r : Ind) : ℝ :=
  let (i,j,k,l) := r
  (if i = j ∧ k = l then 1 else 0) -
    (if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0)

def K4 : Mat (Fin 2 × ProductIndex) := ∑ r : Ind, coeff4 r • tensor4 r

private theorem neq02 : (0 : Fin 3) ≠ 2 := by decide
private theorem neq12 : (1 : Fin 3) ≠ 2 := by decide

private theorem coeff4_sq : ∑ r : Ind, coeff4 r ^ 2 = 21 := by
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, coeff4, neq02, neq12, neq02.symm, neq12.symm]

private theorem tensor4_herm (r : Ind) : (tensor4 r).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [tensor4, kroneckerMap_apply, StarMul.star_mul, (pauli_hermitian _).apply]
  ring

theorem K4_herm : K4.IsHermitian := by
  unfold Matrix.IsHermitian K4
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun r _ => by
    rw [conjTranspose_smul, star_trivial, (tensor4_herm r).eq]

theorem K4_tr : tr K4 = 0 := by
  simp [tr, K4, Matrix.trace_sum, Matrix.trace_smul, tensor4, Matrix.trace_kronecker, pauli_trace]

private theorem tensor4_orth (r s : Ind) :
    (tensor4 r * tensor4 s).trace = if r = s then (16 : ℂ) else 0 := by
  rcases r with ⟨i,j,k,l⟩
  rcases s with ⟨a,b,c,d⟩
  simp only [tensor4, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, pauli_trace_mul,
    Fin.succ_inj, Prod.mk.injEq]
  split_ifs <;> norm_num
  all_goals aesop

private theorem tensor4_pair (r : Ind) :
    (tensor4 r * K4).trace.re = 16 * coeff4 r := by
  unfold K4
  rw [Finset.mul_sum, Matrix.trace_sum]
  simp only [Matrix.mul_smul, Matrix.trace_smul, tensor4_orth, Complex.re_sum,
    Complex.smul_re,smul_eq_mul]
  simp [apply_ite Complex.re, mul_ite, mul_comm]

theorem K4_hs : hs K4 = 336 := by
  change (K4 * K4).trace.re = 336
  conv_lhs => arg 1; arg 1; lhs; unfold K4
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  simp only [Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, tensor4_pair]
  have e (a : ℝ) : a*(16*a) = 16*a^2 := by ring
  simp_rw [e]
  rw [← Finset.mul_sum, coeff4_sq]
  norm_num

private theorem lift_pauli {ι : Type} [Fintype ι] (i : PauliIndex) (A : Mat ι)
    (x : QubitVector) (v : ι → ℂ) :
    qf (pauli i ⊗ₖ A) (fun p => x p.1 * v p.2) = qubitPauliMoment x i * qf A v := by
  have hm : (star x ⬝ᵥ (pauli i *ᵥ x)).im = 0 := by
    have e : star (star x ⬝ᵥ (pauli i *ᵥ x)) = star x ⬝ᵥ (pauli i *ᵥ x) := by
      rw [← star_dotProduct, star_mulVec, (pauli_hermitian i).eq, ← dotProduct_mulVec]
    exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using e)
  have mul : (pauli i ⊗ₖ A) *ᵥ (fun p => x p.1 * v p.2) =
      fun p => (pauli i *ᵥ x) p.1 * (A *ᵥ v) p.2 := by
    funext p
    simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have d :
      star (fun p : Fin 2 × ι => x p.1 * v p.2) ⬝ᵥ
        (fun p => (pauli i *ᵥ x) p.1 * (A *ᵥ v) p.2) =
        (star x ⬝ᵥ (pauli i *ᵥ x)) * (star v ⬝ᵥ (A *ᵥ v)) := by
    simp only [dotProduct, Pi.star_apply, StarMul.star_mul, Fintype.sum_prod_type,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  unfold qf qubitPauliMoment
  rw [mul,d,Complex.mul_re,hm,zero_mul,sub_zero]

private abbrev V := Fin 3 → ℝ
private def bloch4 (x : QubitVector) : V := fun i => qubitPauliMoment x i.succ
private def mass (x : QubitVector) : ℝ := qubitPauliMoment x 0

private theorem mass_nonneg (x : QubitVector) : 0 ≤ mass x := by
  simp only [mass, qubitPauliMoment, pauli_zero, Matrix.one_mulVec, dotProduct, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

private theorem bloch_sq (x : QubitVector) :
    ∑ i, (bloch4 x i)^2 = mass x ^ 2 := by
  have p0 : pauli 0 = !![1, 0; 0, 1] := rfl
  have p1 : pauli 1 = !![0, 1; 1, 0] := rfl
  have p2 : pauli 2 = !![0, -Complex.I; Complex.I, 0] := rfl
  have p3 : pauli 3 = !![1, 0; 0, -1] := rfl
  rw [Fin.sum_univ_three]
  change (qubitPauliMoment x 1)^2 + (qubitPauliMoment x 2)^2 +
    (qubitPauliMoment x 3)^2 = (qubitPauliMoment x 0)^2
  norm_num [qubitPauliMoment, p0, p1, p2, p3,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]
  ring

-- A four-component vector consisting of the dot and cross products.
private def pair4 (x y : V) : Fin 4 → ℝ :=
  ![x 0*y 0 + x 1*y 1 + x 2*y 2, x 1*y 2 - x 2*y 1,
    x 2*y 0 - x 0*y 2, x 0*y 1 - x 1*y 0]

private theorem pair_sq (x y : V) :
    ∑ i, pair4 x y i ^ 2 = (∑ i, x i ^ 2)*(∑ i, y i ^ 2) := by
  rw [Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [pair4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

private theorem contract (x y z w : V) :
    (∑ r : Ind, coeff4 r * (x r.1 * (y r.2.1 * (z r.2.2.1 * w r.2.2.2)))) =
      ∑ i, pair4 x y i * pair4 w z i := by
  rw [Fin.sum_univ_four]
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, coeff4, neq02, neq12, neq02.symm, neq12.symm,
    pair4, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

private def fourVec (x y z w : QubitVector) : I4 → ℂ :=
  fun p => x p.1 * (y p.2.1 * (z p.2.2.1 * w p.2.2.2))

private theorem tensor4_val (r : Ind) (x y z w : QubitVector) :
    qf (tensor4 r) (fourVec x y z w) =
      bloch4 x r.1 * (bloch4 y r.2.1 * (bloch4 z r.2.2.1 * bloch4 w r.2.2.2)) := by
  unfold tensor4
  rw [show fourVec x y z w =
    (fun p : I4 => x p.1 * (fun k : ProductIndex =>
      y k.1 * (fun j : Fin 2 × Fin 2 => z j.1 * w j.2) k.2) p.2) from rfl,
    lift_pauli _ _ x (fun k : ProductIndex => y k.1 * (z k.2.1 * w k.2.2)),
    lift_pauli _ _ y (fun k : Fin 2 × Fin 2 => z k.1 * w k.2), lift_pauli _ _ z w]
  rfl

private theorem mass_val (x y z w : QubitVector) :
    qf 1 (fourVec x y z w) = mass x * (mass y * (mass z * mass w)) := by
  have e : (1 : Mat I4) = pauli 0 ⊗ₖ (pauli 0 ⊗ₖ (pauli 0 ⊗ₖ pauli 0)) := by
    simp [pauli_zero, Matrix.one_kronecker_one]
  rw [e, show fourVec x y z w =
    (fun p : I4 => x p.1 * (fun k : ProductIndex =>
      y k.1 * (fun j : Fin 2 × Fin 2 => z j.1 * w j.2) k.2) p.2) from rfl,
    lift_pauli _ _ x (fun k : ProductIndex => y k.1 * (z k.2.1 * w k.2.2)),
    lift_pauli _ _ y (fun k : Fin 2 × Fin 2 => z k.1 * w k.2), lift_pauli _ _ z w]
  rfl

private theorem qf_sum (s : Finset Ind) (u : I4 → ℂ) :
    qf (∑ r ∈ s, coeff4 r • tensor4 r) u =
      ∑ r ∈ s, coeff4 r * qf (tensor4 r) u := by
  induction s using Finset.induction_on with
  | empty => simp [qf]
  | @insert r s hr ih =>
    rw [Finset.sum_insert hr, Finset.sum_insert hr, ← ih]
    simp only [qf, Matrix.add_mulVec, Matrix.smul_mulVec_assoc, dotProduct_add,
      dotProduct_smul, Complex.add_re, Complex.smul_re, smul_eq_mul]

private theorem corr_abs (x y z w : QubitVector) :
    |qf K4 (fourVec x y z w)| ≤ qf 1 (fourVec x y z w) := by
  rw [K4, qf_sum, mass_val]
  simp_rw [tensor4_val]
  rw [contract]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (pair4 (bloch4 x) (bloch4 y)) (pair4 (bloch4 w) (bloch4 z))
  rw [pair_sq, pair_sq, bloch_sq, bloch_sq, bloch_sq, bloch_sq] at cs
  have hn := mul_nonneg (mass_nonneg x) (mul_nonneg (mass_nonneg y)
    (mul_nonneg (mass_nonneg z) (mass_nonneg w)))
  apply le_of_sq_le_sq _ hn
  rw [sq_abs]
  apply cs.trans
  exact le_of_eq (by ring)

theorem K4_product (v : Fin 2 × ProductIndex → ℂ) (hv : v ∈ P4) :
    |qf K4 v| ≤ qf 1 v := by
  rcases hv with ⟨x, _, ⟨y, _, ⟨z, w, _, rfl⟩, rfl⟩, rfl⟩
  exact corr_abs x y z w

theorem K4_bp : BP P4 (1-K4) := by
  refine ⟨Matrix.isHermitian_one.sub K4_herm, ?_⟩
  intro v hv
  have h := (le_abs_self _).trans (K4_product v hv)
  unfold qf at *
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
  exact sub_nonneg.mpr h

end Q

#print axioms Q.K4_herm
#print axioms Q.K4_tr
#print axioms Q.K4_hs
#print axioms Q.K4_product
#print axioms Q.K4_bp

