import QSites
import QDual
import QRec
open Matrix ThreeQubitMatrixBridge ThreeQubitPauliCoordinates
noncomputable section
namespace Q
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {P : Set (ι → ℂ)} {A W : Mat ι} {C : ℝ}

theorem traceId : tr (1 : Mat ι) = dimR ι := by simp [tr, dimR]
theorem squareId : hs (1 : Mat ι) = dimR ι := by simp [hs, dimR]
theorem tsmul (b : ℝ) (X : Mat ι) : tr (b • X) = b * tr X := by
  simp only [tr, trace_smul, Complex.smul_re, smul_eq_mul]
theorem hsm (b : ℝ) (X : Mat ι) : hs (b • X) = b^2 * hs X := by
  simp only [hs, Matrix.smul_mul, Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul]
  ring
theorem tadd (X Y : Mat ι) : tr (X+Y) = tr X + tr Y := by simp [tr]
theorem tsub (X Y : Mat ι) : tr (X-Y) = tr X - tr Y := by simp [tr]
theorem tcomm (X Y : Mat ι) : tr (X*Y) = tr (Y*X) := by rw [tr,tr,trace_mul_comm]
theorem expandHs (X Y : Mat ι) (t : ℝ) :
    hs (X+t • Y) = hs X + 2*t*tr (X*Y) + t^2*hs Y := by
  change tr ((X+t • Y)*(X+t • Y)) = _
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add, Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_smul,tadd,tadd,tadd,tsmul,tsmul,tsmul,tsmul,tcomm Y X]
  change hs X + _ + (_ + t * (t * hs Y)) = _
  ring
theorem hreal (a : ℝ) (h : A.IsHermitian) : (a • A).IsHermitian := by
  rw [Matrix.IsHermitian,conjTranspose_smul,star_trivial,h.eq]
theorem hnn (h : A.IsHermitian) : 0 ≤ hs A := by
  rw [Rec.hs_eq h,Rec.f2]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
theorem qproj (W : Mat ι) (v : ι → ℂ) : tr (W * proj v) = qf W v := by
  unfold tr qf
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, proj, vecMulVec, Matrix.of_apply,
    dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def radiusSq (X : Mat ι) := hs (X - (1 / dimR ι : ℝ) • (1 : Mat ι))
theorem radius_formula [Nonempty ι] (ht : tr A = 1) :
    radiusSq A = hs A - 1 / dimR ι := by
  have hd : dimR ι ≠ 0 := by unfold dimR; positivity
  rw [radiusSq, sub_eq_add_neg, ← neg_smul, expandHs, squareId, Matrix.mul_one, ht]
  field_simp
  <;> ring

theorem orbit (U : Mat ι) (hu : U * Uᴴ = 1) (h : A.IsHermitian) :
    (Uᴴ*A*U).IsHermitian ∧ tr (Uᴴ*A*U) = tr A ∧ hs (Uᴴ*A*U) = hs A := by
  have eq (X : Mat ι) : tr (Uᴴ*X*U) = tr X := by
    rw [tcomm,← Matrix.mul_assoc,hu,one_mul]
  refine ⟨by rw [Matrix.IsHermitian,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose,h.eq, Matrix.mul_assoc],eq A,?_⟩
  have e : (Uᴴ*A*U)*(Uᴴ*A*U) = Uᴴ*(A*A)*U := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (Uᴴ*A) U Uᴴ,hu,mul_one,Matrix.mul_assoc Uᴴ A A]
  rw [hs,e]; exact eq _

def Absolute (P : Set (ι → ℂ)) (A : Mat ι) :=
  ∀ U : Mat ι, U * Uᴴ = 1 → Sep P (Uᴴ*A*U)

theorem purity [Nonempty ι] (hr : Regular P) (hb : Bound P C) (hc : 0 < C)
    (h : A.IsHermitian) (ht : tr A = 1) (hp : hs A ≤ (C+1)/(dimR ι*C)) :
    Sep P A ∧ Absolute P A := by
  refine ⟨sep_of_purity hr.comp hr.nontriv hr.scale hb hc h ht hp, ?_⟩
  intro U hu
  obtain ⟨hh,t,e⟩ := orbit U hu h
  exact sep_of_purity hr.comp hr.nontriv hr.scale hb hc hh (t.trans ht) (e.trans_le hp)

theorem dim3 : dimR ProductIndex = 8 := by norm_num [dimR, ProductIndex]
theorem dim4 : dimR (Fin 2 × ProductIndex) = 16 := by norm_num [dimR, ProductIndex]

theorem four : Bound P4 21 := by
  have t := extend_bound (by norm_num : (1:ℝ) ≤ 7) three
  norm_num at t; exact t

theorem ball3 {X : Witness} (h : X.IsHermitian) (ht : tr X = 1) (hp : hs X ≤ 1/7) :
    Sep P3 X ∧ Absolute P3 X :=
  purity reg3 three (by norm_num) h ht (by rw [dim3]; linarith)
theorem ball4 {X : Mat (Fin 2 × ProductIndex)} (h : X.IsHermitian)
    (ht : tr X = 1) (hp : hs X ≤ 11/168) : Sep P4 X ∧ Absolute P4 X :=
  purity reg4 four (by norm_num) h ht (by rw [dim4]; linarith)

def complement7 (v : ProductIndex → ℂ) : Witness := (1/7 : ℝ) • ((1 : Witness) - proj v)
theorem song_chen (v : ProductIndex → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1) :
    tr (complement7 v) = 1 ∧ hs (complement7 v) = 1/7 ∧
    Sep P3 (complement7 v) ∧ Absolute P3 (complement7 v) := by
  have p : tr (proj v) = 1 := by rw [tr,proj_trace,Complex.ofReal_re,hv]
  have t : tr (complement7 v) = 1 := by
    rw [complement7,tsmul,tsub,p,traceId,dim3];norm_num
  have e : hs (complement7 v) = 1/7 := by
    rw [complement7,hsm,sub_eq_add_neg,← neg_one_smul ℝ (proj v),expandHs,
      squareId,one_mul,rank_one,p,dim3];norm_num
  exact ⟨t,e,ball3 (hreal _ (isHermitian_one.sub (proj_herm v))) t e.le⟩
