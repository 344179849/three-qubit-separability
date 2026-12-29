import QGeometry
open Matrix ThreeQubitMatrixBridge ThreeQubitPauliCoordinates
noncomputable section
namespace Q
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped ComplexOrder

variable {P : Set (ι → ℂ)} {K X : Mat ι} {t C : ℝ}
def ray (K : Mat ι) (t : ℝ) : Mat ι := (1 / dimR ι : ℝ) • (1 + t • K)

theorem ray_h (h : K.IsHermitian) (t : ℝ) : (ray K t).IsHermitian :=
  hreal _ (isHermitian_one.add (hreal _ h))
theorem ray_t [Nonempty ι] (hk : tr K = 0) (t : ℝ) : tr (ray K t) = 1 := by
  have hd : dimR ι ≠ 0 := by unfold dimR; positivity
  rw [ray,tsmul,tadd,traceId,tsmul,hk,mul_zero,add_zero,div_mul_cancel₀ _ hd]
theorem ray_hs [Nonempty ι] (hk : tr K = 0) (he : hs K = dimR ι*C) (t : ℝ) :
    hs (ray K t) = (1+C*t^2)/dimR ι := by
  have hd : dimR ι ≠ 0 := by unfold dimR; positivity
  rw [ray,hsm,expandHs,squareId,one_mul,hk,he]
  field_simp; ring
theorem ray_pair [Nonempty ι] (hk : tr K = 0) (he : hs K = dimR ι*C) (t : ℝ) :
    tr ((1-K)*ray K t) = 1-C*t := by
  have hd : dimR ι ≠ 0 := by unfold dimR; positivity
  have e : tr (K*K) = dimR ι*C := he
  rw [ray,Matrix.mul_smul,tsmul,Matrix.sub_mul,tsub,one_mul,tadd,tsmul,
    Matrix.mul_add,tadd,Matrix.mul_smul,tsmul, mul_one,hk,traceId,e]
  field_simp;ring
theorem ray_out [Nonempty ι] (hw : BP P (1-K)) (hk : tr K = 0)
    (he : hs K = dimR ι*C) (hu : 1 < C*t) : ¬Sep P (ray K t) := by
  intro h
  have hh := sep_nonneg h hw
  rw [ray_pair hk he] at hh
  exact (not_le_of_gt hu) (sub_nonneg.mp hh)

theorem trproj_pos {v : ι → ℂ} (hv : v ≠ 0) : 0 < tr (proj v) := by
  rw [tr,proj_trace,Complex.ofReal_re]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
    ⟨i,Finset.mem_univ _,lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm (mt Complex.normSq_eq_zero.mp hi))⟩

theorem ray_pd [Nonempty ι] (hh : K.IsHermitian)
    (hle : ∀ v : ι → ℂ, v ≠ 0 → 0 < tr (proj v) + t * tr (K * proj v)) :
    (ray K t).PosDef := by
  have h := ray_h hh t
  refine ⟨h,fun v hv => ?_⟩
  have e : star (star v ⬝ᵥ (ray K t *ᵥ v)) = star v ⬝ᵥ (ray K t *ᵥ v) := by
    rw [← star_dotProduct, star_mulVec, h.eq, ← dotProduct_mulVec]
  have hi := (Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using e)).symm
  have hp : 0 < qf (ray K t) v := by
    rw [← qproj,ray,Matrix.smul_mul,tsmul,Matrix.add_mul,tadd,one_mul,Matrix.smul_mul,tsmul]
    exact mul_pos (by unfold dimR; positivity) (hle v hv)
  exact Complex.pos_iff.mpr ⟨hp,hi⟩

theorem ray_pd_small [Nonempty ι] (hh : K.IsHermitian) (ht : t^2*hs K < 1) :
    (ray K t).PosDef := by
  apply ray_pd hh
  intro v hv
  let b := tr (proj v)
  have hb : 0 < b := trproj_pos hv
  have he := hnn ((proj_herm v).add (hreal (b*t) hh))
  rw [expandHs,rank_one,tcomm] at he
  have hd := mul_lt_mul_of_pos_left ht (sq_pos_of_pos hb)
  apply pos_of_mul_pos_right _ hb.le
  unfold b at *
  nlinarith only [hd,he]

theorem exists_near {f : ℝ → ℝ} {p a b : ℝ} (hf : Continuous f)
    (hp : f a < p) (hb : a < b) : ∃ t, a < t ∧ t < b ∧ f t < p := by
  have ho : IsOpen {x | f x < p} := isOpen_lt hf continuous_const
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp ho a hp
  obtain ⟨t,ha,ht⟩ := exists_between (lt_min hb (show a < a+δ by linarith))
  exact ⟨t,ha,(lt_min_iff.mp ht).1,hd (show t ∈ Metric.ball a δ by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr ha)]
    linarith [(lt_min_iff.mp ht).2])⟩

def PurityTests (P : Set (ι → ℂ)) : Set ℝ :=
  {p | ∀ A : Mat ι, A.PosSemidef → tr A = 1 → hs A ≤ p → Sep P A}
def BallTests (P : Set (ι → ℂ)) : Set ℝ :=
  {s | 0 ≤ s ∧ ∀ A : Mat ι, A.IsHermitian → tr A = 1 → radiusSq A ≤ s → Sep P A}
def Near (P : Set (ι → ℂ)) (p : ℝ) :=
  ∀ q : ℝ, p < q → ∃ A : Mat ι, A.PosDef ∧ tr A = 1 ∧ p < hs A ∧ hs A < q ∧ ¬Sep P A
theorem sharp_of_near [Nonempty ι] {p s : ℝ}
    (hp : ∀ A : Mat ι, A.IsHermitian → tr A = 1 → hs A ≤ p → Sep P A)
    (hs0 : 0 ≤ s) (he : s = p - 1/dimR ι) (hn : Near P p) :
    IsGreatest (PurityTests P) p ∧ IsGreatest (BallTests P) s := by
  constructor
  · refine ⟨fun A h => hp A h.1, ?_⟩
    intro q hq
    by_contra! h
    obtain ⟨A,ha,t,_,u,n⟩ := hn q h
    exact n (hq A ha.posSemidef t u.le)
  · refine ⟨⟨hs0,fun A h t e => hp A h t (by rw [radius_formula t] at e;linarith)⟩,?_⟩
    intro q hq
    by_contra! h
    obtain ⟨A,ha,t,_,u,n⟩ := hn (q + 1/dimR ι) (by linarith)
    exact n (hq.2 A ha.1 t (by rw [radius_formula t];linarith))
