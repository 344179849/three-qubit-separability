import QBase
import SharpFull
open Matrix ThreeQubitMatrixBridge ThreeQubitPauliCoordinates
noncomputable section
namespace Q
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev P3 : Set (ProductIndex → ℂ) := extend (extend (Set.univ : Set (Fin 2 → ℂ)))
abbrev P4 := extend P3

theorem oldBP {W : Witness} : BP P3 W ↔ W.IsHermitian ∧ BlockPositive W := by
  have e (x y z : QubitVector) :
      productVector x y z = fun i => x i.1 * (y i.2.1 * z i.2.2) := by
    funext i
    simp [productVector, mul_assoc]
  constructor
  · rintro ⟨h, b⟩
    exact ⟨h, fun x y z => b _ ⟨x, _, ⟨y, z, Set.mem_univ _, rfl⟩, e x y z⟩⟩
  · rintro ⟨h, b⟩
    refine ⟨h, ?_⟩
    rintro v ⟨x, _, ⟨y,z,_,rfl⟩,rfl⟩
    have t := b x y z
    unfold quadraticForm at t
    rw [e] at t
    exact t

theorem qscale (c : ℝ) (W : Mat ι) (v : ι → ℂ) :
    qf ((c : ℂ) • W) v = c * qf W v := by
  have h : ((c : ℂ) • W) *ᵥ v = (c : ℂ) • (W *ᵥ v) := by
    ext i : 1
    simp [mulVec, dotProduct, Finset.mul_sum,mul_assoc]
  unfold qf; rw [h,dotProduct_smul,smul_eq_mul,Complex.re_ofReal_mul]

theorem three : Bound P3 7 := by
  intro W b
  obtain ⟨h,hw⟩ := oldBP.mp b
  refine ⟨trace_nonneg h hw, ?_⟩
  by_cases hz : W = 0
  · simp [hz,hs,tr]
  have ht : 0 < tr W := trace_pos_of_ne_zero h hw hz
  let c := 8 / tr W
  have hc : 0 < c := by unfold c; positivity
  have a : admissible ((c : ℂ) • W) := by
    refine ⟨?_, ?_, ?_⟩
    · unfold Matrix.IsHermitian
      rw [conjTranspose_smul, h.eq, Complex.star_def, Complex.conj_ofReal]
    · exact (oldBP.mp ⟨by unfold Matrix.IsHermitian; rw [conjTranspose_smul, h.eq,
        Complex.star_def, Complex.conj_ofReal], fun v hv => by
          rw [qscale]; exact mul_nonneg hc.le (b.2 v hv)⟩).2
    · unfold traceNormalized
      rw [trace_smul, smul_eq_mul, ← trace_eq_real h]
      change (↑(8 / tr W) : ℂ) * ↑(tr W) = 8
      norm_cast
      exact div_mul_cancel₀ _ ht.ne'
  have u := sharp_trace _ a
  rw [smul_mul_assoc, mul_smul_comm, trace_smul,trace_smul,
    smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at u
  change (8 / tr W) * (8 / tr W * hs W) ≤ 64 at u
  field_simp at u
  rw [div_le_iff₀ (mul_pos ht ht)] at u
  have hd : dimR ProductIndex = 8 := by norm_num [dimR,ProductIndex]
  rw [hd]
  linarith

theorem proj_herm (v : ι → ℂ) : (proj v).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j : 1
  simp [proj,vecMulVec,mul_comm]

theorem proj_trace (v : ι → ℂ) :
    (proj v).trace = (↑(∑ i, Complex.normSq (v i)) : ℂ) := by
  simp [proj, trace, diag, vecMulVec,Complex.mul_conj]

theorem proj_square (v : ι → ℂ) : proj v * proj v = (proj v).trace • proj v := by
  ext i j : 1
  simp only [proj, Matrix.mul_apply, trace, diag_apply, vecMulVec_apply, smul_apply,
    smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun k _ => by ring)

theorem rank_one (v : ι → ℂ) : hs (proj v) = tr (proj v) ^ 2 := by
  simp [hs,tr,proj_square,trace_smul,proj_trace,pow_two]

theorem rank_one_scaled (v : ι → ℂ) (t : ℝ) :
    hs ((t : ℂ) • proj v) = tr ((t : ℂ) • proj v) ^ 2 := by
  unfold hs tr
  rw [smul_mul_assoc, mul_smul_comm, trace_smul,trace_smul,trace_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]
  change t * (t * hs (proj v)) = (t * tr (proj v))^2
  rw [rank_one];ring
