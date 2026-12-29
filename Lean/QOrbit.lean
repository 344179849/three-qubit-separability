import QGeometry

/-! The orbit of the rank-seven state, its convex hull and an explicit
full-rank point of the purity ball outside that hull. -/
noncomputable section
namespace Q
open Matrix ThreeQubitMatrixBridge
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem rank_one_bp (P : Set (ι → ℂ)) (v : ι → ℂ) : BP P (proj v) := by
  refine ⟨proj_herm _, fun u _ => ?_⟩
  have e : proj v *ᵥ u = (star v ⬝ᵥ u) • v := by
    funext i
    simp only [proj, mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  unfold qf
  rw [e, dotProduct_smul, smul_eq_mul, star_dotProduct u v,
      Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

theorem rank_one_witness (P : Set (ι → ℂ)) (v : ι → ℂ) {a : ℝ} (ha : 0 ≤ a) :
    BP P ((a : ℂ) • proj v) ∧ hs ((a : ℂ) • proj v) = tr ((a : ℂ) • proj v) ^ 2 := by
  refine ⟨⟨?_, ?_⟩, rank_one_scaled v a⟩
  · rw [Matrix.IsHermitian, conjTranspose_smul, (proj_herm v).eq, Complex.star_def,
      Complex.conj_ofReal]
  · intro u hu
    rw [qscale]
    exact mul_nonneg ha ((rank_one_bp P v).2 u hu)

private def ket (i : ι) : ι → ℂ := fun j => if j = i then 1 else 0

private theorem ket_norm (i : ι) : ∑ j, Complex.normSq (ket i j) = 1 := by
  simp [ket, apply_ite Complex.normSq]

private theorem proj_tr_diff (i : ι) (v : ι → ℂ) (hv : ∑ j, Complex.normSq (v j) = 1) :
    (proj (ket i - v)).trace = (1 - v i) + star (1 - v i) := by
  have e (j : ι) : proj (ket i - v) j j = proj (ket i) j j + proj v j j -
      (if j = i then v i + star (v i) else 0) := by
    by_cases he : j = i
    · subst j
      simp [ket, proj, vecMulVec_apply]
      ring
    · simp [ket, proj, vecMulVec_apply,he]
  have h : (proj (ket i - v)).trace =
      (proj (ket i)).trace + (proj v).trace - (v i + star (v i)) := by
    simp only [trace, diag_apply, e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp
  rw [h,proj_trace,proj_trace,hv,ket_norm]
  simp
  ring

private theorem unit_col (i : ι) (v : ι → ℂ) (hv : ∑ j, Complex.normSq (v j) = 1) :
    ∃ U : Mat ι, U*Uᴴ = 1 ∧ (fun j => U j i) = v := by
  let w := ket i - v
  let b := 1 - v i
  have he : (proj w).trace = b + star b := proj_tr_diff i v hv
  by_cases hb : b = 0
  · have h0 : ∑ j, Complex.normSq (w j) = 0 := by
      rw [proj_trace,hb,star_zero,add_zero] at he
      exact_mod_cast he
    have hw : w = 0 := by
      funext j
      apply Complex.normSq_eq_zero.mp
      exact le_antisymm ((Finset.single_le_sum (f := fun k => Complex.normSq (w k))
        (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ j)).trans_eq h0)
        (Complex.normSq_nonneg _)
    have hkv : ket i = v := sub_eq_zero.mp hw
    refine ⟨1, by simp, ?_⟩
    rw [← hkv]
    funext j
    simp [ket, one_apply]
  let a := (star b)⁻¹
  have hstar : star b ≠ 0 := by simpa using hb
  have hi : a * star b = 1 := inv_mul_cancel₀ hstar
  have hc : a * (star a * (b + star b)) = a + star a := by
    have ha : star a = b⁻¹ := by simp [a]
    rw [ha, mul_add, mul_add, inv_mul_cancel₀ hb]
    rw [show a * (b⁻¹ * star b) = a * star b * b⁻¹ by ring, hi]
    ring
  refine ⟨1 - a • proj w, ?_, ?_⟩
  · rw [conjTranspose_sub,conjTranspose_one,conjTranspose_smul,(proj_herm w).eq,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, proj_square, he, smul_smul, smul_smul]
    rw [mul_assoc, hc, add_smul]
    abel
  · funext j
    have hw : star (w i) = star b := by simp [w, ket, b]
    change (1 - a • proj w : Mat ι) j i = _
    rw [Matrix.sub_apply, Matrix.smul_apply, proj, vecMulVec_apply, Pi.star_apply, hw,
      smul_eq_mul, show a * (w j * star b) = a * star b * w j by ring, hi, one_mul]
    simp [w,ket,one_apply]

private theorem col_norm (i : ι) (U : Mat ι) (hu : U*Uᴴ = 1) :
    ∑ j, Complex.normSq (U j i) = 1 := by
  have h := congrArg (fun X : Mat ι => (X i i).re) (Matrix.mul_eq_one_comm.mp hu)
  have r (a : ℂ) : (star a * a).re = Complex.normSq a := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, r,
    Matrix.one_apply_eq, Complex.one_re] using h

private theorem conj_ket (i : ι) (U : Mat ι) :
    U * proj (ket i) * Uᴴ = proj (fun j => U j i) := by
  ext j k : 1
  simp [Matrix.mul_apply,proj,vecMulVec_apply,ket,apply_ite (starRingEnd ℂ)]

private abbrev last7 : ProductIndex := (1,1,1)

def diag7 : Witness := diagonal (fun j => if j = last7 then 0 else (1/7 : ℂ))
def orbit7 : Set Witness := {A | ∃ U : Witness, U*Uᴴ = 1 ∧ A = U * diag7 * Uᴴ}
def ballSet7 : Set Witness := {A | A.IsHermitian ∧ tr A = 1 ∧ hs A ≤ 1/7}

private theorem diag7_complement : diag7 = complement7 (ket last7) := by
  ext j k : 1
  by_cases hj : j = k
  · subst k
    by_cases hk : j = last7 <;>
      simp [diag7,complement7,ket,proj,vecMulVec_apply, hk,Complex.real_smul]
  · by_cases hk : j = last7
    · subst j
      simp [diag7,complement7,ket,proj,vecMulVec_apply,hj,Ne.symm hj,diagonal_apply_ne,
        one_apply]
    · simp [diag7,complement7,ket,proj,vecMulVec_apply,hk,hj,diagonal_apply_ne,one_apply]

private theorem orbit7_col (U : Witness) (hu : U * Uᴴ = 1) :
    U * diag7 * Uᴴ = complement7 (fun j => U j last7) := by
  rw [diag7_complement, complement7, Matrix.mul_smul,Matrix.smul_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_one, hu, conj_ket]
  rfl

theorem orbit7_eq : orbit7 =
    {A | ∃ v : ProductIndex → ℂ, (∑ i, Complex.normSq (v i)) = 1 ∧ A = complement7 v} := by
  ext A
  constructor
  · rintro ⟨U, hu, rfl⟩
    exact ⟨_,col_norm last7 U hu,orbit7_col U hu⟩
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨U,hu,he⟩ := unit_col last7 v hv
    exact ⟨U,hu, by rw [orbit7_col U hu,he]⟩

private theorem convex_ball7 : Convex ℝ ballSet7 := by
  rintro X ⟨hx,htx,hpx⟩ Y ⟨hy,hty,hpy⟩ a b ha hb hab
  refine ⟨(hreal a hx).add (hreal b hy), ?_, ?_⟩
  · rw [tadd, tsmul, tsmul, htx, hty, mul_one, mul_one, hab]
  have e : hs (a • X + b • Y) + a*b*hs (X-Y) = a*hs X+b*hs Y := by
    rw [expandHs, hsm, Matrix.smul_mul,tsmul, sub_eq_add_neg X Y,
      ← neg_one_smul ℝ Y,expandHs]
    rw [show a = 1-b by linarith only [hab]]
    ring
  have hn := mul_nonneg (mul_nonneg ha hb) (hnn (hx.sub hy))
  linarith only [e,hn,mul_le_mul_of_nonneg_left hpx ha,mul_le_mul_of_nonneg_left hpy hb,hab]

theorem orbit7_hull_subset : convexHull ℝ orbit7 ⊆ ballSet7 := by
  apply convexHull_min _ convex_ball7
  rw [orbit7_eq]
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨ht,hp,_⟩ := song_chen v hv
  exact ⟨hreal _ (Matrix.isHermitian_one.sub (proj_herm v)),ht,hp.le⟩

theorem orbit7_hull_bound {A : Witness} (h : A ∈ convexHull ℝ orbit7)
    (v : ProductIndex → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1) :
    qf A v ≤ 1/7 := by
  suffices convexHull ℝ orbit7 ⊆ {B : Witness | tr (B * proj v) ≤ 1/7} by
    rw [← qproj]
    exact this h
  apply convexHull_min
  · rw [orbit7_eq]
    rintro _ ⟨w,_,rfl⟩
    change tr (complement7 w * proj v) ≤ 1/7
    have t : tr (proj v) = 1 := by rw [tr,proj_trace,Complex.ofReal_re,hv]
    rw [complement7,Matrix.smul_mul,tsmul,Matrix.sub_mul,tsub,Matrix.one_mul,t,qproj]
    linarith only [(rank_one_bp Set.univ w).2 v (Set.mem_univ _)]
  · intro X hx Y hy a b ha hb hab
    change tr (X * proj v) ≤ 1/7 at hx
    change tr (Y * proj v) ≤ 1/7 at hy
    change tr ((a • X + b • Y) * proj v) ≤ 1/7
    rw [Matrix.add_mul, tadd, Matrix.smul_mul,Matrix.smul_mul,tsmul,tsmul]
    linarith only [hab,mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb]

/-- A diagonal, strictly positive state on the purity sphere. -/
def diagFull7 : Witness :=
  diagonal (fun j => if j = last7 then (1/4 : ℂ) else 3/28)

private theorem diagFull7_decomp :
    diagFull7 = (3/28 : ℝ) • (1 : Witness) + (1/7 : ℝ) • proj (ket last7) := by
  ext j k : 1
  by_cases hj : j = k
  · subst k
    by_cases hk : j = last7 <;>
      simp [diagFull7,ket,proj,vecMulVec_apply, hk,Complex.real_smul]
    norm_num
  · by_cases hk : j = last7
    · subst j
      simp [diagFull7,ket,proj,vecMulVec_apply,hj,Ne.symm hj,diagonal_apply_ne,one_apply]
    · simp [diagFull7,ket,proj,vecMulVec_apply,hk,hj,diagonal_apply_ne,one_apply]

open scoped ComplexOrder in
theorem orbit7_counterexample :
    diagFull7.PosDef ∧ tr diagFull7 = 1 ∧ hs diagFull7 = 1/7 ∧
    Absolute P3 diagFull7 ∧ diagFull7 ∉ convexHull ℝ orbit7 := by
  have hd : diagFull7.PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    split_ifs <;> rw [Complex.pos_iff] <;> norm_num
  have t : tr (proj (ket last7)) = 1 := by
    rw [tr,proj_trace,Complex.ofReal_re,ket_norm]
  have ht : tr diagFull7 = 1 := by
    rw [diagFull7_decomp,tadd,tsmul,tsmul,traceId,dim3,t]
    norm_num
  have hp : hs diagFull7 = 1/7 := by
    rw [diagFull7_decomp,expandHs,hsm,squareId,dim3,Matrix.smul_mul,Matrix.one_mul,
      tsmul,t,rank_one,t]
    norm_num
  refine ⟨hd, ht, hp, (ball3 hd.1 ht hp.le).2, ?_⟩
  intro h
  have hv := orbit7_hull_bound h _ (ket_norm last7)
  rw [← qproj, diagFull7_decomp, Matrix.add_mul,tadd,Matrix.smul_mul,Matrix.smul_mul,
    tsmul, tsmul, Matrix.one_mul,t] at hv
  have e : tr (proj (ket last7) * proj (ket last7)) = 1 := by
    change hs (proj (ket last7)) = 1
    rw [rank_one,t,one_pow]
  rw [e] at hv
  norm_num at hv

theorem orbit7_strict : convexHull ℝ orbit7 ⊂ ballSet7 := by
  obtain ⟨hd,ht,hp,_,hout⟩ := orbit7_counterexample
  exact ⟨orbit7_hull_subset, fun h => hout (h (show diagFull7 ∈ ballSet7 from ⟨hd.1,ht,hp.le⟩))⟩

end Q
#print axioms Q.rank_one_witness
#print axioms Q.orbit7_eq
#print axioms Q.orbit7_hull_bound
#print axioms Q.orbit7_counterexample
#print axioms Q.orbit7_strict

