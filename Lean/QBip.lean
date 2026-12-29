import QRec
import QSites
import QDual

/-!
The bipartite estimate via a finite fourth moment. The phase ensemble
together with the coordinate vectors gives the two contraction patterns.
-/
noncomputable section
namespace Q
open Matrix Complex
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

def bip (ι κ : Type) : Set (ι × κ → ℂ) :=
  {v | ∃ x : ι → ℂ, ∃ y : κ → ℂ, v = fun i => x i.1 * y i.2}

namespace Bip
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

abbrev Ω (ι : Type) := ι → Fin 4
def N (ι : Type) [Fintype ι] [DecidableEq ι] : ℕ := Fintype.card (Ω ι)
def root : Fin 4 → ℂ := ![1, I, -1, -I]
def ω (u : Ω ι) : ι → ℂ := fun i => root (u i)
def basis (i : ι) : ι → ℂ := fun j => if j = i then 1 else 0
def rot (a : ι) : Equiv.Perm (Ω ι) :=
  { toFun := fun u i => if i = a then finRotate 4 (u i) else u i
    invFun := fun u i => if i = a then (finRotate 4).symm (u i) else u i
    left_inv := by intro u; funext i; by_cases h : i = a <;> simp [h]
    right_inv := by intro u; funext i; by_cases h : i = a <;> simp [h] }

lemma root_rot (i : Fin 4) : root (i+1) = I * root i := by
  fin_cases i
  · change I = I*1; ring
  · change -1 = I*I; rw [I_mul_I]
  · change -I = I*(-1); ring
  · change 1 = I*(-I); simp
lemma root_unit (i : Fin 4) : star (root i) * root i = 1 := by
  fin_cases i <;> norm_num [root]

def ch (i j : ι) (x : ι → ℂ) : ℂ := star (x i) * x j
def fac (a i j : ι) : ℂ := star (if i = a then I else (1:ℂ)) * (if j = a then I else 1)

lemma ch_rot (a i j : ι) (u : Ω ι) :
    ch i j (ω (rot a u)) = fac a i j * ch i j (ω u) := by
  have he (k : ι) : ω (rot a u) k = (if k = a then I else (1:ℂ)) * ω u k := by
    by_cases h : k = a <;> simp [ω, rot, h, root_rot]
  simp only [ch, fac, he, StarMul.star_mul]
  ring

lemma ch_unit (i j : ι) (u : Ω ι) :
    ch i j (ω u) * star (ch i j (ω u)) = 1 := by
  simp only [ch, ω, StarMul.star_mul, star_star]
  calc
    _ = star (root (u i)) * root (u i) * (star (root (u j)) * root (u j)) := by ring
    _ = 1 := by rw [root_unit, root_unit, mul_one]

lemma orth (a i j k l : ι) (hne : fac a i j * star (fac a k l) ≠ 1) :
    ∑ u : Ω ι, ch i j (ω u) * star (ch k l (ω u)) = 0 := by
  let F := fun u : Ω ι => ch i j (ω u) * star (ch k l (ω u))
  have e : (fac a i j * star (fac a k l)) * (∑ u, F u) = 1 * (∑ u, F u) := by
    rw [one_mul, Finset.mul_sum, ← Equiv.sum_comp (rot a) F]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [F, ch_rot, StarMul.star_mul]
    ring
  exact (mul_eq_zero.mp (show (fac a i j * star (fac a k l) - 1) * (∑ u, F u) = 0 by
    rw [sub_mul, e, sub_self])).resolve_left (sub_ne_zero.mpr hne)

lemma orth_off {i j : ι} (hij : i ≠ j) (k l : ι) (h : ¬(i = k ∧ j = l)) :
    ∑ u : Ω ι, ch i j (ω u) * star (ch k l (ω u)) = 0 := by
  by_cases hk : k = i
  · subst k
    have hl : l ≠ j := fun e => h ⟨rfl,e.symm⟩
    apply orth j
    simp [fac,hij,hl]
    intro e
    have := congrArg Complex.re e
    norm_num at this
  · apply orth i
    by_cases hl : l = i
    · simp [fac,hk,hij.symm,hl]
      norm_num
    · simp [fac,hk,hij.symm,hl]
      intro e
      have := congrArg Complex.re e
      norm_num at this

def mass (f : (ι → ℂ) → ℂ) : ℂ :=
  (∑ u : Ω ι, f (ω u)) + (N ι : ℂ) * ∑ i, f (basis i)

lemma moment (i j k l : ι) :
    mass (fun x => ch i j x * star (ch k l x)) =
      (if i = j ∧ k = l then (N ι : ℂ) else 0) +
      (if i = k ∧ j = l then (N ι : ℂ) else 0) := by
  have eb : (∑ a, ch i j (basis a) * star (ch k l (basis a))) =
      if i = j ∧ i = k ∧ i = l then (1:ℂ) else 0 := by
    rw [Finset.sum_eq_single i]
    · by_cases a : i = j <;> by_cases b : i = k <;> by_cases c : i = l <;>
        simp_all [ch, basis, eq_comm,apply_ite (starRingEnd ℂ)]
    · intro a _ hn
      simp [ch,basis,Ne.symm hn]
    · simp
  unfold mass
  rw [eb]
  by_cases hij : i = j
  · subst j
    by_cases hkl : k = l
    · subst l
      simp only [ch,ω,root_unit,star_one,mul_one]
      by_cases e : i = k <;> simp [e,N]
    · have hz : (∑ u : Ω ι, ch i i (ω u) * star (ch k l (ω u))) = 0 := by
        have ho := congrArg star (orth_off hkl i i (fun e => hkl (e.1.trans e.2.symm)))
        simpa only [star_sum, StarMul.star_mul,star_star,star_zero] using ho
      rw [hz]
      have hn : ¬ (i = k ∧ i = l) := fun e => hkl (e.1.symm.trans e.2)
      simp [hn,hkl]
  · have he : ¬(i = j ∧ i = k ∧ i = l) := by simp [hij]
    by_cases eq : i = k ∧ j = l
    · obtain ⟨rfl,rfl⟩ := eq
      simp only [ch_unit]
      simp [hij,N]
    · rw [orth_off hij k l eq]
      simp [hij,eq]

lemma mass_sum {α : Type} [Fintype α] (f : (ι → ℂ) → α → ℂ) :
    mass (fun x => ∑ i, f x i) = ∑ i, mass (fun x => f x i) := by
  unfold mass
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_comm (γ := ι)]

lemma mass_mul (f : (ι → ℂ) → ℂ) (a : ℂ) :
    mass (fun x => f x * a) = mass f * a := by
  unfold mass
  rw [add_mul, mul_assoc, Finset.sum_mul, Finset.sum_mul]

def amp (A : Mat ι) (x : ι → ℂ) : ℂ := ∑ i, ∑ j, ch i j x * A i j

lemma mass_pair (A : Mat ι) (i j k l : ι) :
    mass (fun x => ch i j x * A i j * (star (A k l) * star (ch k l x))) =
      (if i = j ∧ k = l then (N ι : ℂ) * (A i j * star (A k l)) else 0) +
      (if i = k ∧ j = l then (N ι : ℂ) * (A i j * star (A k l)) else 0) := by
  have e (x : ι → ℂ) : ch i j x * A i j * (star (A k l) * star (ch k l x)) =
      (ch i j x * star (ch k l x)) * (A i j * star (A k l)) := by ring
  simp only [e]
  rw [mass_mul, moment, add_mul]
  simp [ite_mul]

lemma mass_amp (A : Mat ι) :
    mass (fun x => amp A x * star (amp A x)) =
      (N ι : ℂ) * (A.trace * star A.trace + ∑ i, ∑ j, A i j * star (A i j)) := by
  simp only [amp,star_sum,StarMul.star_mul,Finset.sum_mul]
  simp only [Finset.mul_sum]
  simp only [mass_sum,mass_pair,Finset.sum_add_distrib]
  simp [ite_and, Matrix.trace, star_sum, Finset.sum_mul, Finset.mul_sum, mul_add]
  rw [Finset.sum_comm]

lemma real_trace {A : Mat ι} (ha : A.IsHermitian) :
    (A.trace * star A.trace).re = (tr A)^2 := by
  have e : star A.trace = A.trace := by rw [← trace_conjTranspose,ha.eq]
  have h : A.trace.im = 0 := by
    have h1 := congrArg Complex.im e
    simp at h1
    linarith
  simp [tr,Complex.mul_re,h,pow_two]

def energy (A : Mat ι) : ℂ := ∑ i, ∑ j, A i j * star (A i j)
lemma energy_re (A : Mat ι) : (energy A).re = Rec.f2 A := by
  simp only [energy, Rec.f2, Complex.re_sum, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re]

lemma invariants (A L : Mat ι) (hl : L * Lᴴ = 1) :
    tr (Lᴴ * A * L) = tr A ∧ hs (Lᴴ * A * L) = hs A := by
  constructor
  · unfold tr; rw [trace_mul_cycle, hl, one_mul]
  · unfold hs
    have he : Lᴴ * A * L * (Lᴴ * A * L) = Lᴴ * (A * A) * L := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (Lᴴ * A) L Lᴴ, hl,
        mul_one, Matrix.mul_assoc Lᴴ A A]
    rw [he, trace_mul_cycle, hl, one_mul]

lemma positive_bound {A : Mat ι} (ha : A.IsHermitian) (h : ∀ x, 0 ≤ qf A x) :
    (energy A).re ≤ (A.trace * star A.trace).re := by
  have he (i : ι) : 0 ≤ ha.eigenvalues i := by
    rw [ha.eigenvalues_eq]
    exact h _
  let U : Mat ι := ha.eigenvectorUnitary
  have hu : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp ha.eigenvectorUnitary.property
  have ed : Uᴴ * A * U = diagonal (fun i => (ha.eigenvalues i : ℂ)) :=
    ha.star_mul_self_mul_eq_diagonal
  obtain ⟨ht,hs'⟩ := invariants A U hu
  rw [ed] at ht hs'
  rw [energy_re, ← Rec.hs_eq ha, real_trace ha, ← hs', ← ht]
  simp only [hs, tr, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, pow_two]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (he i)
  exact Finset.single_le_sum (f := ha.eigenvalues) (fun j _ => he j) (Finset.mem_univ i)

def slice (W : Mat (ι × κ)) (x : ι → ℂ) : Mat κ :=
  fun a b => amp (fun i j => W (i,a) (j,b)) x

def pt (W : Mat (ι × κ)) : Mat ι :=
  fun i j => ∑ a, W (i,a) (j,a)

def swap (W : Mat (ι × κ)) : Mat (κ × ι) := W.submatrix Prod.swap Prod.swap

lemma slice_herm {W : Mat (ι × κ)} (hw : W.IsHermitian) (x : ι → ℂ) :
    (slice W x).IsHermitian := by
  apply Matrix.ext
  intro a b
  simp only [slice,amp,ch,conjTranspose_apply,star_sum,StarMul.star_mul,hw.apply,star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma slice_qf (W : Mat (ι × κ)) (x : ι → ℂ) (y : κ → ℂ) :
    qf (slice W x) y = qf W (fun i => x i.1 * y i.2) := by
  unfold qf
  congr 1
  simp only [slice,amp,ch,mulVec,dotProduct,Pi.star_apply,Fintype.sum_prod_type,
    StarMul.star_mul,Finset.sum_mul,Finset.mul_sum]
  -- left index order a,b,i,j and right i,a,j,b
  conv_lhs =>
    arg 2
    ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma slice_trace (W : Mat (ι × κ)) (x : ι → ℂ) :
    (slice W x).trace = amp (pt W) x := by
  simp only [slice,amp,ch,pt,Matrix.trace,diag_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

lemma pt_trace (W : Mat (ι × κ)) : (pt W).trace = W.trace := by
  simp [pt, Matrix.trace, Fintype.sum_prod_type]

lemma mass_energy (W : Mat (ι × κ)) :
    mass (fun x => energy (slice W x)) =
      (N ι : ℂ) * (energy (pt (swap W)) + energy W) := by
  simp only [energy,slice,mass_sum,mass_amp]
  simp only [swap,pt,Matrix.submatrix_apply, Prod.swap_prod_mk,Matrix.trace,diag_apply,
    Finset.sum_add_distrib,← Finset.mul_sum,Fintype.sum_prod_type]
  apply congrArg (_ * ·)
  apply congrArg (_ + ·)
  conv_lhs =>
    arg 2
    ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

lemma mass_mono {f g : (ι → ℂ) → ℂ} (h : ∀ x, (f x).re ≤ (g x).re) :
    (mass f).re ≤ (mass g).re := by
  simp only [mass, Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul,sub_zero,Complex.re_sum]
  exact add_le_add (Finset.sum_le_sum fun u _ => h (ω u))
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h (basis i)) (Nat.cast_nonneg _))

lemma averaged {W : Mat (ι × κ)} (hw : BP (bip ι κ) W) :
    (energy (pt (swap W))).re + (energy W).re ≤
      (tr W)^2 + (energy (pt W)).re := by
  have h : (mass (fun x => energy (slice W x))).re ≤
      (mass (fun x => amp (pt W) x * star (amp (pt W) x))).re := by
    apply mass_mono
    intro x
    rw [← slice_trace]
    apply positive_bound (slice_herm hw.1 x)
    intro y
    rw [slice_qf]
    exact hw.2 _ ⟨x,y,rfl⟩
  rw [mass_energy, mass_amp, pt_trace] at h
  change ((N ι : ℂ) * (energy (pt (swap W)) + energy W)).re ≤
    ((N ι : ℂ) * (W.trace * star W.trace + energy (pt W))).re at h
  rw [Complex.mul_re, Complex.mul_re (N ι : ℂ), Complex.natCast_re, Complex.natCast_im,
    zero_mul, zero_mul, sub_zero,sub_zero,Complex.add_re,Complex.add_re,real_trace hw.1] at h
  have hn : 0 < (N ι : ℝ) := by unfold N; positivity
  exact le_of_mul_le_mul_left h hn

lemma swap_invariants (W : Mat (ι × κ)) :
    tr (swap W) = tr W ∧ energy (swap W) = energy W := by
  let e := Equiv.prodComm κ ι
  constructor
  · exact congrArg Complex.re (Equiv.sum_comp e fun i => W i i)
  · unfold energy
    refine Fintype.sum_equiv e _ _ fun i => ?_
    exact Fintype.sum_equiv e _ _ fun j => rfl

lemma swap_bp {W : Mat (ι × κ)} (hw : BP (bip ι κ) W) :
    BP (bip κ ι) (swap W) := by
  refine ⟨hw.1.submatrix Prod.swap, ?_⟩
  rintro v ⟨x,y,rfl⟩
  have e : qf (swap W) (fun i => x i.1 * y i.2) = qf W (fun i => y i.1 * x i.2) := by
    unfold qf
    congr 1
    simp only [mulVec,dotProduct,Pi.star_apply,Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.prodComm κ ι) _ _ fun i => ?_
    refine Fintype.sum_equiv (Equiv.prodComm κ ι) _ _ fun j => ?_
    simp [swap,mul_comm]
  rw [e]
  exact hw.2 _ ⟨y,x,rfl⟩

lemma diag_nn {W : Mat (ι × κ)} (hw : BP (bip ι κ) W) (i : ι × κ) :
    0 ≤ (W i i).re := by
  have hm : Pi.single i 1 ∈ bip ι κ := by
    refine ⟨basis i.1, basis i.2, ?_⟩
    funext j
    simp only [basis, Pi.single_apply, Prod.mk.injEq, Prod.ext_iff, ite_and]
    split_ifs <;> simp
  simpa [qf, Pi.single_apply, mulVec,dotProduct,apply_ite (starRingEnd ℂ)] using
    hw.2 _ hm

theorem bound {W : Mat (ι × κ)} (hw : BP (bip ι κ) W) :
    0 ≤ tr W ∧ hs W ≤ (tr W)^2 := by
  constructor
  · simp only [tr,Matrix.trace,diag_apply,Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => diag_nn hw i
  · have h := averaged (swap_bp hw)
    have e : swap (swap W) = W := rfl
    obtain ⟨ht,he⟩ := swap_invariants W
    rw [e,ht,he] at h
    rw [Rec.hs_eq hw.1, ← energy_re]
    linarith only [h,averaged hw]

theorem regular [Nonempty ι] [Nonempty κ] : Regular (bip ι κ) := by
  constructor
  · have he : bip ι κ = {v : ι × κ → ℂ |
        ∀ a b : ι, ∀ j k : κ, v (a,j)*v (b,k) = v (a,k)*v (b,j)} := by
      ext v
      constructor
      · rintro ⟨x,y,rfl⟩ a b j k
        ring
      · intro hd
        by_cases hv : v = 0
        · exact ⟨0,0,by rw [hv]; funext i; simp⟩
        obtain ⟨⟨b,k⟩,hk⟩ := Function.ne_iff.mp hv
        change v (b,k) ≠ 0 at hk
        refine ⟨fun i => v (i,k)/v (b,k), fun j => v (b,j), ?_⟩
        funext ⟨a,j⟩
        change v (a,j) = v (a,k)/v (b,k)*v (b,j)
        rw [div_mul_eq_mul_div,eq_div_iff hk]
        exact hd a b j k
    rw [he]
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun j =>
      isClosed_iInter fun k => isClosed_eq (by fun_prop) (by fun_prop)
  · exact ⟨1,⟨1,1,by funext i; simp⟩,one_ne_zero⟩
  · rintro a v ⟨x,y,rfl⟩
    exact ⟨a • x,y,by funext i; simp [mul_assoc]⟩
end Bip

variable {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ]

theorem bip_bound : Bound (bip ι κ) (dimR (ι × κ)-1) := by
  intro W hw
  obtain ⟨ht,he⟩ := Bip.bound hw
  rw [sub_add_cancel]
  exact ⟨ht,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)⟩

theorem bip_sep [Nonempty ι] [Nonempty κ] {A : Mat (ι × κ)}
    (ha : A.IsHermitian) (ht : tr A = 1) (hp : hs A ≤ 1/(dimR (ι × κ)-1)) :
    Sep (bip ι κ) A := by
  have hd : 0 < dimR (ι × κ) := by unfold dimR; positivity
  have hc : 0 < dimR (ι × κ)-1 := by
    by_contra! hn
    have h := Rec.trace_le_f2 A
    rw [← Rec.hs_eq ha, ht] at h
    have he := mul_nonpos_of_nonneg_of_nonpos hd.le
      (hp.trans (div_nonpos_of_nonneg_of_nonpos zero_le_one hn))
    linarith
  have hr := Bip.regular (ι := ι) (κ := κ)
  apply sep_of_purity hr.comp hr.nontriv hr.scale bip_bound hc ha ht
  rw [sub_add_cancel, ← div_div, div_self hd.ne']
  exact hp

/-- Any bipartition realized by a reindexing of the computational basis,
with any subsequent global unitary change of basis. -/
theorem bip_sep_unitary [Nonempty ι] [Nonempty κ] {A : Mat ρ}
    (ha : A.IsHermitian) (ht : tr A = 1) (hp : hs A ≤ 1/(dimR ρ-1))
    (e : ι × κ ≃ ρ) (U : Matrix.unitaryGroup (ι × κ) ℂ) :
    Sep (bip ι κ) (U.valᴴ * (A.submatrix e e) * U.val) := by
  have ht' (B : Mat ρ) : (B.submatrix e e).trace = B.trace :=
    Equiv.sum_comp e (fun i => B i i)
  have hu : U.val * U.valᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp U.property
  obtain ⟨t,h⟩ := Bip.invariants (A.submatrix e e) U.val hu
  apply bip_sep (isHermitian_conjTranspose_mul_mul _ (ha.submatrix e))
  · rwa [t,tr,ht']
  · have hd : dimR (ι × κ) = dimR ρ := by simp only [dimR,Fintype.card_congr e]
    rwa [h,hs,Matrix.submatrix_mul_equiv,ht',hd]

#print axioms bip_bound
#print axioms bip_sep_unitary
end Q
