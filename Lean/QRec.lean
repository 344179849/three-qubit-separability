import QBase
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Data.Matrix.Kronecker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
A one-qubit extension of the block-positive trace bound. We diagonalize the
one-qubit partial trace, then average over the four fourth roots of unity.
Balancing the two amplitudes gives the tight off-diagonal estimate.
-/
noncomputable section
namespace Q
open Matrix
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace Rec
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000

def f2 (A : Mat ι) : ℝ := ∑ i, ∑ j, Complex.normSq (A i j)

lemma hs_eq {A : Mat ι} (h : A.IsHermitian) : hs A = f2 A := by
  unfold hs f2
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← h.apply j i, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

lemma trace_le_f2 (A : Mat ι) : (tr A)^2 ≤ dimR ι * f2 A := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : ι => (1:ℝ)) (fun i => (A i i).re)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hh
  unfold tr dimR f2
  simp only [Matrix.trace, diag_apply, Complex.re_sum]
  refine le_trans hh (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => Complex.normSq (A i j))
    (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i))
  simp only [Complex.normSq_apply]
  nlinarith [sq_nonneg (A i i).im]

def block (W : Mat (Fin 2 × ι)) (i j : Fin 2) : Mat ι :=
  fun a b => W (i,a) (j,b)

def pt (W : Mat (Fin 2 × ι)) : Mat (Fin 2) := fun i j => (block W i j).trace

lemma pt_hermitian {W : Mat (Fin 2 × ι)} (h : W.IsHermitian) :
    (pt W).IsHermitian := by
  apply Matrix.ext
  intro i j
  simp only [conjTranspose_apply, pt, Matrix.trace, diag_apply, block, star_sum, h.apply]

lemma split_tr (W : Mat (Fin 2 × ι)) :
    tr W = tr (block W 0 0) + tr (block W 1 1) := by
  simp [tr, Matrix.trace, block, Fintype.sum_prod_type, Fin.sum_univ_two]

lemma split_f2 (W : Mat (Fin 2 × ι)) :
    f2 W = f2 (block W 0 0) + f2 (block W 1 1) +
      (f2 (block W 0 1) + f2 (block W 1 0)) := by
  simp only [f2, block, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]
  ring

lemma qf_congr {κ : Type} [Fintype κ] (W : Mat ι) (M : Matrix ι κ ℂ) (x : κ → ℂ) :
    qf (Mᴴ * W * M) x = qf W (M *ᵥ x) := by
  simp only [qf, Matrix.mulVec_mulVec, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, Matrix.mul_assoc]

def liftU (U : Mat (Fin 2)) : Mat (Fin 2 × ι) := U ⊗ₖ (1 : Mat ι)

lemma liftU_mul (U : Mat (Fin 2)) (hu : U * Uᴴ = 1) :
    (liftU (ι := ι) U) * (liftU U)ᴴ = 1 := by
  have e : (liftU (ι := ι) U)ᴴ = liftU Uᴴ := by
    ext ⟨i,a⟩ ⟨j,b⟩ : 1
    simp [liftU, kroneckerMap_apply, one_apply, eq_comm, mul_comm, apply_ite (starRingEnd ℂ)]
  rw [e]
  unfold liftU
  rw [← Matrix.mul_kronecker_mul, hu, one_mul, Matrix.one_kronecker_one]

lemma liftU_vec (U : Mat (Fin 2)) (x : Fin 2 → ℂ) (y : ι → ℂ) :
    liftU U *ᵥ (fun i => x i.1 * y i.2) = fun i => (U *ᵥ x) i.1 * y i.2 := by
  funext i
  simp [liftU, mulVec, dotProduct, Fintype.sum_prod_type, one_apply, Finset.sum_mul, mul_assoc, add_mul]

lemma pt_lift (U : Mat (Fin 2)) (W : Mat (Fin 2 × ι)) :
    pt ((liftU U)ᴴ * W * liftU U) = Uᴴ * pt W * U := by
  apply Matrix.ext
  intro i j
  simp [pt, block, Matrix.trace, Matrix.mul_apply, liftU, Fintype.sum_prod_type,
    one_apply, Fin.sum_univ_two, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul,
    apply_ite (starRingEnd ℂ), add_mul]

lemma normalize {P : Set (ι → ℂ)} {W : Mat (Fin 2 × ι)} (hw : BP (extend P) W) :
    ∃ V, BP (extend P) V ∧ tr V = tr W ∧ hs V = hs W ∧
      (block V 0 1).trace = 0 ∧ (block V 1 0).trace = 0 := by
  let h := pt_hermitian hw.1
  let U : Mat (Fin 2) := h.eigenvectorUnitary
  let L : Mat (Fin 2 × ι) := liftU U
  have hu : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp h.eigenvectorUnitary.property
  have hl : L * Lᴴ = 1 := liftU_mul U hu
  have e : pt (Lᴴ * W * L) = diagonal (RCLike.ofReal ∘ h.eigenvalues) := by
    rw [pt_lift]
    exact h.star_mul_self_mul_eq_diagonal
  refine ⟨Lᴴ * W * L, ⟨isHermitian_conjTranspose_mul_mul L hw.1, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro v ⟨x,y,hy,rfl⟩
    rw [qf_congr, liftU_vec]
    exact hw.2 _ ⟨_,y,hy,rfl⟩
  · unfold tr
    rw [trace_mul_cycle, hl, one_mul]
  · unfold hs
    have he : Lᴴ * W * L * (Lᴴ * W * L) = Lᴴ * (W * W) * L := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (Lᴴ * W) L Lᴴ, hl,
        mul_one, Matrix.mul_assoc Lᴴ W W]
    rw [he, trace_mul_cycle, hl, one_mul]
  · change pt _ 0 1 = 0
    simp [e]
  · change pt _ 1 0 = 0
    simp [e]

def embed (x : Fin 2 → ℂ) : Matrix (Fin 2 × ι) ι ℂ :=
  fun i j => if i.2 = j then x i.1 else 0

def slice (W : Mat (Fin 2 × ι)) (x : Fin 2 → ℂ) : Mat ι :=
  (embed x)ᴴ * W * embed x

lemma bp_slice {P : Set (ι → ℂ)} {W : Mat (Fin 2 × ι)}
    (hw : BP (extend P) W) (x : Fin 2 → ℂ) : BP P (slice W x) := by
  refine ⟨isHermitian_conjTranspose_mul_mul _ hw.1, fun y hy => ?_⟩
  unfold slice
  rw [qf_congr]
  apply hw.2
  refine ⟨x,y,hy,?_⟩
  funext i
  simp [embed, mulVec, dotProduct]

lemma slice_apply (W : Mat (Fin 2 × ι)) (x : Fin 2 → ℂ) (a b : ι) :
    slice W x a b =
      (star (x 0) * block W 0 0 a b + star (x 1) * block W 1 0 a b) * x 0 +
      (star (x 0) * block W 0 1 a b + star (x 1) * block W 1 1 a b) * x 1 := by
  simp [slice, embed, Matrix.mul_apply, Fintype.sum_prod_type, block,
    apply_ite (starRingEnd ℂ)]

lemma bp_blocks {P : Set (ι → ℂ)} {W : Mat (Fin 2 × ι)}
    (hw : BP (extend P) W) :
    BP P (block W 0 0) ∧ BP P (block W 1 1) := by
  have e : block W 0 0 = slice W ![1,0] := by
    apply Matrix.ext
    intro a b
    simp [slice_apply]
  have f : block W 1 1 = slice W ![0,1] := by
    apply Matrix.ext
    intro a b
    simp [slice_apply]
  rw [e,f]
  exact ⟨bp_slice hw _,bp_slice hw _⟩

def center (W : Mat (Fin 2 × ι)) (x y : ℝ) : Mat ι :=
  ((x:ℂ)^2) • block W 0 0 + ((y:ℂ)^2) • block W 1 1

def phase (W : Mat (Fin 2 × ι)) (x y : ℝ) (z : ℂ) : Mat ι :=
  center W x y + ((x:ℂ)*y*z) • block W 0 1 + ((x:ℂ)*y*star z) • block W 1 0

lemma tr_center (W : Mat (Fin 2 × ι)) (x y : ℝ) :
    tr (center W x y) = x^2 * tr (block W 0 0) + y^2 * tr (block W 1 1) := by
  simp [center, tr, ← Complex.ofReal_pow, Complex.mul_re]

lemma tr_phase {W : Mat (Fin 2 × ι)} (h : (block W 0 1).trace = 0)
    (k : (block W 1 0).trace = 0) (x y : ℝ) (z : ℂ) :
    tr (phase W x y z) = tr (center W x y) := by
  simp [phase, tr, h, k]

lemma phase_eq (W : Mat (Fin 2 × ι)) (x y : ℝ) (z : ℂ) (hz : star z * z = 1) :
    phase W x y z = slice W ![(x:ℂ), (y:ℂ)*z] := by
  apply Matrix.ext
  intro a b
  rw [slice_apply]
  simp only [phase, center, add_apply, smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, Complex.star_def, Complex.conj_ofReal]
  rw [Complex.star_def] at hz
  linear_combination - (y:ℂ)^2 * block W 1 1 a b * hz

lemma phase_identity (a b c : ℂ) (x y : ℝ) :
    let F := fun z : ℂ => Complex.normSq
      (a + (x:ℂ) * y * z * b + (x:ℂ) * y * star z * c)
    F 1 + F (-1) + F Complex.I + F (-Complex.I) =
      4 * (Complex.normSq a + x^2*y^2*(Complex.normSq b + Complex.normSq c)) := by
  dsimp
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

lemma phase_sum (W : Mat (Fin 2 × ι)) (x y : ℝ) :
    f2 (phase W x y 1) + f2 (phase W x y (-1)) +
      f2 (phase W x y Complex.I) + f2 (phase W x y (-Complex.I)) =
      4 * (f2 (center W x y) + x^2*y^2*(f2 (block W 0 1) + f2 (block W 1 0))) := by
  simp only [f2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact phase_identity (center W x y i j) (block W 0 1 i j) (block W 1 0 i j) x y

lemma phase_bound {P : Set (ι → ℂ)} {C : ℝ} (hb : Bound P C)
    {W : Mat (Fin 2 × ι)} (hw : BP (extend P) W)
    (h : (block W 0 1).trace = 0) (k : (block W 1 0).trace = 0) (x y : ℝ) :
    x^2 * y^2 * (dimR ι * (f2 (block W 0 1) + f2 (block W 1 0))) ≤
      C * (x^2 * tr (block W 0 0) + y^2 * tr (block W 1 1))^2 := by
  have hh (z : ℂ) (hz : star z * z = 1) :
      dimR ι * f2 (phase W x y z) ≤ (C+1) * (tr (center W x y))^2 := by
    have hp : BP P (phase W x y z) := by rw [phase_eq W x y z hz]; exact bp_slice hw _
    simpa only [hs_eq hp.1, tr_phase h k] using (hb _ hp).2
  have hi : star Complex.I * Complex.I = 1 := by simp
  have ha := hh 1 (by simp)
  have hb' := hh (-1) (by simp)
  have hc := hh Complex.I hi
  have hd := hh (-Complex.I) (by simp)
  rw [← tr_center]
  linarith only [ha, hb', hc, hd, trace_le_f2 (center W x y),
    congrArg (fun r => dimR ι * r) (phase_sum W x y)]

lemma balance {a b C R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 1 ≤ C)
    (h : ∀ x y : ℝ, x^2*y^2*R ≤ C * (x^2*a + y^2*b)^2) :
    R ≤ 4*C*a*b := by
  have hp (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      x*y*R ≤ C * (x*a + y*b)^2 := by
    simpa only [Real.sq_sqrt hx, Real.sq_sqrt hy] using h (Real.sqrt x) (Real.sqrt y)
  have hC : 0 < C := by linarith
  by_contra! hr
  have hR : 0 < R := lt_of_le_of_lt (by positivity) hr
  rcases ha.eq_or_lt with hzero|hapos
  · have ht := hp ((C*b^2+1)/R) 1 (by positivity) (by norm_num)
    rw [mul_one, div_mul_cancel₀ _ hR.ne', ← hzero, mul_zero, zero_add, one_mul] at ht
    linarith
  rcases hb.eq_or_lt with hzero|hbpos
  · have ht := hp 1 ((C*a^2+1)/R) (by norm_num) (by positivity)
    rw [one_mul, div_mul_cancel₀ _ hR.ne', ← hzero, mul_zero, add_zero, one_mul] at ht
    linarith
  linarith only [hp b a hb ha, mul_lt_mul_of_pos_left hr (mul_pos hbpos hapos)]

lemma diagonal_bound {P : Set (ι → ℂ)} {C : ℝ} (hc : 1 ≤ C) (hb : Bound P C)
    {W : Mat (Fin 2 × ι)} (hw : BP (extend P) W)
    (h : (block W 0 1).trace = 0) (k : (block W 1 0).trace = 0) :
    0 ≤ tr W ∧ dimR (Fin 2 × ι) * hs W ≤ (3*C+1) * (tr W)^2 := by
  obtain ⟨hA,hD⟩ := bp_blocks hw
  obtain ⟨ha,ua⟩ := hb _ hA
  obtain ⟨hd,ud⟩ := hb _ hD
  have cross := balance ha hd hc (phase_bound hb hw h k)
  have hd2 : dimR (Fin 2 × ι) = 2 * dimR ι := by simp [dimR, Fintype.card_prod]
  rw [split_tr, hs_eq hw.1, split_f2, hd2]
  refine ⟨add_nonneg ha hd, ?_⟩
  rw [hs_eq hA.1] at ua
  rw [hs_eq hD.1] at ud
  linarith only [ua,ud,cross,mul_nonneg (sub_nonneg.mpr hc)
    (sq_nonneg (tr (block W 0 0) - tr (block W 1 1)))]

end Rec

/-- Adjoining one arbitrary qubit to the set of test vectors multiplies
the constant in the traceless block-positive bound by at most three. -/
theorem extend_bound {P : Set (ι → ℂ)} {C : ℝ} (hc : 1 ≤ C) (hb : Bound P C) :
    Bound (extend P) (3*C) := by
  intro W hw
  obtain ⟨V,hv,ht,hs',h,k⟩ := Rec.normalize hw
  rw [← ht, ← hs']
  exact Rec.diagonal_bound hc hb hv h k

#print axioms Q.extend_bound
end Q
