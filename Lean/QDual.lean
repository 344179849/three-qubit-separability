import QBase
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Duality for finite convex combinations of pure projectors.
The separating operator is constructed by minimizing a quadratic polynomial
on the compact hull. No assumption on the positivity of the test matrix is needed. -/
noncomputable section
namespace Q
open Matrix
set_option linter.unusedSectionVars false

private theorem compact_hull {E : Type} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {s : Set E} (hc : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hc
  let g (n : ℕ) (u : (Fin n → ℝ) × (Fin n → s)) : E :=
    ∑ i, u.1 i • (u.2 i : E)
  let B (n : ℕ) := g n '' ((stdSimplex ℝ (Fin n)) ×ˢ Set.univ)
  have hB (n : ℕ) : IsCompact (B n) := by
    apply ((isCompact_stdSimplex (Fin n)).prod isCompact_univ).image
    unfold g
    fun_prop
  let N := Module.finrank ℝ E + 2
  suffices convexHull ℝ s = ⋃ n : Fin N, B n.val by
    rw [this]
    exact isCompact_iUnion fun i => hB i.val
  ext x
  rw [Set.mem_iUnion]
  constructor
  · intro hx
    obtain ⟨J, inst, z, w, hz, hi, hw, hs, he⟩ := eq_pos_convex_span_of_mem_convexHull hx
    have hle := hi.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ (Set.range z))) 1)
    let e := (Fintype.equivFin J).symm
    refine ⟨⟨Fintype.card J, Nat.lt_succ_of_le hle⟩,
      ⟨fun i => w (e i), fun i => ⟨z (e i), hz (Set.mem_range_self _)⟩⟩, ?_, ?_⟩
    · exact ⟨⟨fun i => (hw (e i)).le, (e.sum_comp w).trans hs⟩, Set.mem_univ _⟩
    · exact (e.sum_comp fun j => w j • z j).trans he
  · rintro ⟨n, ⟨w, z⟩, ⟨hw, _⟩, rfl⟩
    exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw.1 i) hw.2
      (fun i _ => subset_convexHull ℝ s (z i).property)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : Set (ι → ℂ)} {A W : Mat ι} {C : ℝ}

private theorem hsmul (t : ℝ) (h : A.IsHermitian) : (t • A).IsHermitian := by
  simp only [IsHermitian, conjTranspose_smul, star_trivial, h.eq]

private theorem hproj (v : ι → ℂ) : (proj v).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp [proj, vecMulVec, mul_comm]

private theorem proj_qf (W : Mat ι) (v : ι → ℂ) : tr (W * proj v) = qf W v := by
  unfold tr qf
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, proj, vecMulVec, Matrix.of_apply,
    dotProduct, mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem tr_proj_sum (v : ι → ℂ) :
    tr (proj v) = ∑ i, Complex.normSq (v i) := by
  simp only [tr, proj, Matrix.trace, Matrix.diag_apply, vecMulVec, Matrix.of_apply,
    Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re]

private theorem tr_proj_pos {v : ι → ℂ} (hv : v ≠ 0) : 0 < tr (proj v) := by
  rw [tr_proj_sum]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ _, lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm (mt Complex.normSq_eq_zero.mp hi))⟩

private theorem hs_sum (ha : A.IsHermitian) :
    hs A = ∑ i, ∑ j, Complex.normSq (A i j) := by
  rw [hs, Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← ha.apply j i, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

private theorem hs_nn (ha : A.IsHermitian) : 0 ≤ hs A := by
  rw [hs_sum ha]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private theorem hs_pos' (ha : A.IsHermitian) (hn : A ≠ 0) : 0 < hs A := by
  rw [hs_sum ha]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
  apply Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
  refine ⟨i, Finset.mem_univ _, ?_⟩
  exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
    ⟨j, Finset.mem_univ _, lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm (mt Complex.normSq_eq_zero.mp hj))⟩

theorem sep_nonneg (h : Sep P A) (hw : BP P W) : 0 ≤ tr (W * A) := by
  suffices convexHull ℝ (pureSet P) ⊆ {D : Mat ι | 0 ≤ tr (W * D)} from this h
  apply convexHull_min
  · rintro _ ⟨v,hv,rfl,_⟩
    change 0 ≤ tr (W * proj v)
    rw [proj_qf]
    exact hw.2 v hv
  · intro X hx Y hy a b ha hb _
    change 0 ≤ tr (W * (a • X + b • Y))
    simp only [tr, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul,
      Complex.add_re, Complex.smul_re, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

private theorem qf_scale (W : Mat ι) (v : ι → ℂ) (a : ℝ) :
    qf W (a • v) = a^2 * qf W v := by
  simp only [qf, star_smul, star_trivial, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, Complex.smul_re, smul_eq_mul]
  ring

private theorem normalize_proj
    (hsm : ∀ (a : ℂ) (v : ι → ℂ), v ∈ P → a • v ∈ P)
    {v : ι → ℂ} (hv : v ∈ P) (hne : v ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ proj (a • v) ∈ pureSet P := by
  have hpos := tr_proj_pos hne
  let a := Real.sqrt (tr (proj v))⁻¹
  have ha : 0 < a := Real.sqrt_pos.2 (inv_pos.mpr hpos)
  have hmem : a • v ∈ P := by
    have e : a • v = (a : ℂ) • v := by
      ext i
      simp [Complex.real_smul]
    rw [e]
    exact hsm _ v hv
  refine ⟨a, ha, a • v, hmem, rfl, ?_⟩
  have eq (x : ι → ℂ) : tr (proj x) = qf 1 x := by simpa using proj_qf 1 x
  rw [eq, qf_scale, ← eq, show a^2 = _ from Real.sq_sqrt (inv_pos.mpr hpos).le,
    inv_mul_cancel₀ hpos.ne']

private theorem pure_compact (hc : IsCompact {v ∈ P | tr (proj v) = 1}) :
    IsCompact (pureSet P) := by
  have h : Continuous (proj (ι := ι)) := by
    apply continuous_matrix
    intro i j
    simp only [proj, vecMulVec, Matrix.of_apply, Pi.star_apply]
    fun_prop
  have e : pureSet P = proj '' {v ∈ P | tr (proj v) = 1} := by
    ext X
    constructor
    · rintro ⟨v,hv,rfl,ht⟩
      exact ⟨v, ⟨hv,ht⟩, rfl⟩
    · rintro ⟨v,⟨hv,ht⟩,rfl⟩
      exact ⟨v,hv,rfl,ht⟩
  rw [e]
  exact hc.image h

private theorem herm_of_sep (h : Sep P A) : A.IsHermitian := by
  suffices convexHull ℝ (pureSet P) ⊆ {D : Mat ι | D.IsHermitian} from this h
  apply convexHull_min
  · rintro X ⟨v,hv,rfl,_⟩
    exact hproj _
  · intro X hx Y hy a b _ _ _
    exact (hsmul a hx).add (hsmul b hy)

private theorem hs_add (X Y : Mat ι) :
    hs (X+Y) = hs X + 2 * tr (X*Y) + hs Y := by
  simp only [hs, tr, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re,
    Matrix.trace_mul_comm Y X]
  ring

private theorem hs_dir (X Y : Mat ι) (t : ℝ) :
    hs (X+t • Y) = hs X + 2*t*tr (X*Y) + t^2*hs Y := by
  rw [hs_add]
  simp only [tr, hs, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    Complex.smul_re, smul_eq_mul]
  ring

private theorem hs_shift (X : Mat ι) (t : ℝ) :
    hs (X-t • (1 : Mat ι)) = hs X - 2*t*tr X + t^2 * dimR ι := by
  rw [sub_eq_add_neg, ← neg_smul, hs_dir]
  simp [hs, tr, dimR]
  ring

private theorem slope_sign {x y : ℝ} (hy : 0 ≤ y)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ 2*t*x + t^2*y) : 0 ≤ x := by
  by_contra! hn
  let t := min 1 (-x / (y+1))
  have hp : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hn) (by linarith))
  have ht : t ≤ 1 := min_le_left _ _
  have hty : t * (y+1) ≤ -x := (le_div_iff₀ (by linarith : 0 < y+1)).mp (min_le_right _ _)
  have he : 0 ≤ t * (2*x+t*y) := by linarith only [h t hp ht]
  have : 0 ≤ 2*x+t*y := nonneg_of_mul_nonneg_right he hp
  linarith

private theorem hs_cont (A : Mat ι) : Continuous (fun X : Mat ι => hs (X-A)) := by
  simp only [hs, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply]
  fun_prop

/-- Separation in the trace-one hyperplane, with the witness obtained by
projecting onto the finite convex hull. -/
theorem sep_iff_nonneg
    (hc : IsCompact {v ∈ P | tr (proj v) = 1})
    (hn : ∃ v ∈ P, v ≠ 0)
    (hsm : ∀ (a : ℂ) (v : ι → ℂ), v ∈ P → a • v ∈ P)
    (ha : A.IsHermitian) (ht : tr A = 1) :
    Sep P A ↔ ∀ W, BP P W → 0 ≤ tr (W*A) := by
  refine ⟨fun h _ hw => sep_nonneg h hw, ?_⟩
  intro htest
  by_contra hnot
  obtain ⟨v, hv, hnz⟩ := hn
  obtain ⟨a, _, hp⟩ := normalize_proj hsm hv hnz
  have ne : Set.Nonempty (convexHull ℝ (pureSet P)) :=
    ⟨_, subset_convexHull ℝ _ hp⟩
  obtain ⟨X, hx, hmin⟩ := (compact_hull (pure_compact hc)).exists_isMinOn ne
    (hs_cont A).continuousOn
  let D := X - A
  have hD : D.IsHermitian := (herm_of_sep hx).sub ha
  have hpos : 0 < hs D := hs_pos' hD (sub_ne_zero.mpr (by
    intro eq
    apply hnot
    rw [← eq]
    exact hx))
  let c := tr (D*X)
  let W := D - c • (1 : Mat ι)
  have wtr (Y : Mat ι) (hy : tr Y = 1) : tr (W*Y) = tr (D*Y) - c := by
    simp only [W, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
    unfold tr at *
    rw [Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, Complex.smul_re, hy, smul_eq_mul, mul_one]
  have hgood (Y : Mat ι) (hy : Y ∈ pureSet P) : 0 ≤ tr (W * Y) := by
    have hy' := subset_convexHull ℝ _ hy
    have hdir : 0 ≤ tr (D*(Y-X)) := by
      apply slope_sign (hs_nn ((herm_of_sep hy').sub (herm_of_sep hx)))
      intro t h0 h1
      have hmem := convex_convexHull ℝ (pureSet P) hx hy' (sub_nonneg.mpr h1) h0.le
        (show 1-t+t = 1 by ring)
      have haux : (1-t) • X + t • Y - A = D + t • (Y-X) := by
        rw [sub_smul, one_smul, smul_sub]
        unfold D
        abel
      have hm : hs D ≤ hs ((1-t) • X + t • Y - A) := hmin hmem
      rw [haux, hs_dir] at hm
      linarith only [hm]
    obtain ⟨_, _, _, hty⟩ := hy
    rw [wtr Y hty]
    simp only [Matrix.mul_sub, tr, Matrix.trace_sub, Complex.sub_re] at hdir
    exact hdir
  have hw : BP P W := by
    refine ⟨hD.sub (hsmul c Matrix.isHermitian_one), ?_⟩
    intro u hu
    by_cases hz : u = 0
    · simp [qf, hz]
    obtain ⟨b,hb,hp'⟩ := normalize_proj hsm hu hz
    have hg := hgood _ hp'
    rw [proj_qf, qf_scale] at hg
    exact nonneg_of_mul_nonneg_right hg (pow_pos hb 2)
  have hwA := htest W hw
  rw [wtr A ht] at hwA
  have e : hs D = c - tr (D*A) := by
    change tr (D*(X-A)) = tr (D*X) - tr (D*A)
    rw [Matrix.mul_sub, tr, Matrix.trace_sub, Complex.sub_re]
    rfl
  linarith only [hwA, hpos, e]

private theorem purity_arithmetic {d C w x y t : ℝ}
    (hd : 0 < d) (hc : 0 < C) (hw : 0 < w)
    (hx : d*x ≤ (C+1)*w^2)
    (hy : y ≤ (C+1)/(d*C))
    (hq : 0 ≤ x + 2*(C*w)*t + (C*w)^2*y -
        2*((C+1)*w/d)*(w+C*w) + ((C+1)*w/d)^2*d) : 0 ≤ t := by
  have hx' := (le_div_iff₀' hd).mpr hx
  have hy' := mul_le_mul_of_nonneg_left hy (sq_nonneg (C*w))
  have e : (C+1)*w^2/d + (C*w)^2*((C+1)/(d*C)) -
      2*((C+1)*w/d)*(w+C*w) + ((C+1)*w/d)^2*d = 0 := by
    field_simp
    ring
  have h : 0 ≤ 2*(C*w)*t := by linarith only [hq, hx', hy', e]
  exact nonneg_of_mul_nonneg_right h (by positivity)

/-- The complete-square proof of the purity inequality for each block-positive
operator. The equality case at zero trace is included. -/
theorem bp_nonneg_of_purity [Nonempty ι]
    (hb : Bound P C) (hC : 0 < C) (ha : A.IsHermitian) (ht : tr A = 1)
    (hp : hs A ≤ (C+1)/(dimR ι*C)) (hw : BP P W) : 0 ≤ tr (W*A) := by
  have hd : 0 < dimR ι := by unfold dimR; positivity
  obtain ⟨htw, he⟩ := hb W hw
  by_cases hz : W = 0
  · simp [hz, tr]
  have hpw : 0 < tr W := by
    rcases htw.eq_or_lt with eq|hlt
    · have h := (mul_pos hd (hs_pos' hw.1 hz)).trans_le he
      rw [← eq, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
      exact (lt_irrefl _ h).elim
    · exact hlt
  let b := C * tr W
  let q := (C+1) * tr W / dimR ι
  have hq := hs_nn ((hw.1.add (hsmul b ha)).sub (hsmul q Matrix.isHermitian_one))
  have htr : tr (W + b • A) = tr W + b := by
    unfold tr at ht ⊢
    rw [Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.smul_re,
      ht, smul_eq_mul, mul_one]
  rw [hs_shift, hs_dir, htr] at hq
  exact purity_arithmetic hd hC hpw he hp hq

/-- Purity guarantee for a cone of vectors whose normalized slice is compact.
The resulting decomposition belongs to the actual convex hull. -/
theorem sep_of_purity [Nonempty ι]
    (hc : IsCompact {v ∈ P | tr (proj v) = 1})
    (hn : ∃ v ∈ P, v ≠ 0)
    (hsm : ∀ (a : ℂ) (v : ι → ℂ), v ∈ P → a • v ∈ P)
    (hb : Bound P C) (hC : 0 < C) (ha : A.IsHermitian) (ht : tr A = 1)
    (hp : hs A ≤ (C+1)/(dimR ι*C)) : Sep P A :=
  (sep_iff_nonneg hc hn hsm ha ht).2 fun _ hw => bp_nonneg_of_purity hb hC ha ht hp hw


theorem sep_trace (h : Sep P A) : tr A = 1 := by
  suffices convexHull ℝ (pureSet P) ⊆ {D : Mat ι | tr D = 1} from this h
  apply convexHull_min
  · rintro X ⟨_, _, _, ht⟩
    exact ht
  · intro X hx Y hy a b _ _ hab
    change tr X = 1 at hx
    change tr Y = 1 at hy
    change tr (a • X + b • Y) = 1
    unfold tr at *
    simp only [Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.smul_re,
      hx, hy, smul_eq_mul, mul_one, hab]

open scoped ComplexOrder in
theorem sep_posSemidef (h : Sep P A) : A.PosSemidef := by
  have ha := herm_of_sep h
  refine ⟨ha, fun v => ?_⟩
  have bp : BP P (proj v) := by
    refine ⟨hproj _, fun u _ => ?_⟩
    have e : proj v *ᵥ u = (star v ⬝ᵥ u) • v := by
      funext i
      simp only [proj, mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply,
        smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    unfold qf
    rw [e, dotProduct_smul, smul_eq_mul, star_dotProduct u v,
        Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  have hp := sep_nonneg h bp
  unfold tr at hp
  rw [Matrix.trace_mul_comm] at hp
  change 0 ≤ tr (A*proj v) at hp
  rw [proj_qf] at hp
  refine Complex.nonneg_iff.mpr ⟨hp, ?_⟩
  have e : star (star v ⬝ᵥ (A *ᵥ v)) = star v ⬝ᵥ (A *ᵥ v) := by
    rw [← star_dotProduct, star_mulVec, ha.eq, ← dotProduct_mulVec]
  exact (Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using e)).symm

#print axioms sep_posSemidef
#print axioms sep_trace

end Q

#print axioms Q.sep_nonneg
#print axioms Q.sep_iff_nonneg
#print axioms Q.sep_of_purity

