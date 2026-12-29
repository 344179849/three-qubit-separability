import QRays
import QSwap
open Matrix ThreeQubitMatrixBridge ThreeQubitPauliCoordinates
noncomputable section
namespace Q
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped ComplexOrder

variable {P : Set (ι → ℂ)} {K : Mat ι} {C : ℝ}

def EnergyRange (P : Set (ι → ℂ)) :=
  {e : ℝ | ∃ W : Mat ι, BP P W ∧ tr W = dimR ι ∧ hs W / dimR ι - 1 = e}

def Radii (P : Set (ι → ℂ)) : Set ℝ := {r | 0 ≤ r ∧ r^2 ∈ BallTests P}
theorem radii {s r : ℝ} (h : IsGreatest (BallTests P) s) (hr : 0 ≤ r) (he : r^2 = s) :
    IsGreatest (Radii P) r := by
  refine ⟨⟨hr, he.symm ▸ h.1⟩,?_⟩
  intro t ht
  have hh : t^2 ≤ s := h.2 ht.2
  nlinarith

theorem energy [Nonempty ι] (hb : Bound P C) (bp : BP P (1-K))
    (k : tr K = 0) (e : hs K = dimR ι * C) :
    IsGreatest (EnergyRange P) C := by
  have hd : 0 < dimR ι := by unfold dimR; positivity
  refine ⟨⟨1-K,bp,by rw [tsub,k,traceId,sub_zero],?_⟩,?_⟩
  · rw [sub_eq_add_neg (1 : Mat ι) K,← neg_one_smul ℝ K,expandHs,squareId,one_mul,k,e]
    field_simp
  · rintro x ⟨W,b,t,rfl⟩
    have g := (hb W b).2
    rw [t] at g
    rw [sub_le_iff_le_add,div_le_iff₀ hd]
    apply le_of_mul_le_mul_left _ hd
    linarith

theorem K3_norm : hs K3 = dimR ProductIndex * 7 := by rw [K3_hs,dim3];norm_num
theorem energy3 : IsGreatest (EnergyRange P3) 7 := energy three K3_bp K3_tr K3_norm

theorem outside3 (u : ℝ) (hu : 1/7 < u) (hv : u < 1/3) :
    (ray K3 u).PosDef ∧ tr (ray K3 u) = 1 ∧ hs (ray K3 u) = (1+7*u^2)/8 ∧
    tr ((1-K3)*ray K3 u) = 1-7*u ∧ ¬ Sep P3 (ray K3 u) := by
  refine ⟨ray_pd K3_herm ?_,ray_t K3_tr u,by rw [ray_hs K3_tr K3_norm,dim3],
    ray_pair K3_tr K3_norm u,ray_out K3_bp K3_tr K3_norm (by linarith)⟩
  intro v h
  have hn := mul_pos (sub_pos.mpr hv) (trproj_pos h)
  linarith only [hn,mul_le_mul_of_nonneg_left (K3_lower v) (by linarith : 0 ≤ u)]

theorem near3 : Near P3 (1/7) := by
  intro q hq
  obtain ⟨u,hu,hv,hp⟩ := exists_near (f:= fun x : ℝ => (1+7*x^2)/8)
    (by fun_prop) (p:=q) (a:=1/7) (b:=1/3) (by linarith) (by norm_num)
  obtain ⟨h,t,e,_,n⟩ := outside3 u hu hv
  exact ⟨_,h,t,lt_of_not_ge (fun hp' => n (ball3 h.1 t hp').1), e.trans_lt hp,n⟩

theorem exact3 : IsGreatest (PurityTests P3) (1/7) ∧ IsGreatest (BallTests P3) (1/56) :=
  sharp_of_near (fun _ h t p => (ball3 h t p).1) (by norm_num) (by rw [dim3];norm_num) near3

theorem radius3 : IsGreatest (Radii P3) (1 / Real.sqrt 56) :=
  radii exact3.2 (by positivity) (by rw [div_pow,Real.sq_sqrt (by norm_num)];norm_num)

/-- Same path with the unscaled parameter and partial swap B in Sec. IV. -/
theorem swap_path (t : ℝ) (ht : 1 < t) (hu : t < 2) :
    let B := (1/2:ℝ) • swap0
    let X := (1/(8-t):ℝ) • ((1 : Witness) - t • B)
    X.PosDef ∧ tr X = 1 ∧ tr (B*X) = (1-t)/(8-t) ∧
      hs X - 1/7 = (t-1)*(6*t+8)/(7*(8-t)^2) ∧ ¬Sep P3 X := by
  dsimp only
  have hd : 0 < 8-t := by linarith
  have e : (1/(8-t):ℝ) • ((1 : Witness) - t • ((1/2:ℝ) • swap0)) =
      ray K3 (t/(8-t)) := by
    simp only [ray,dim3,K3,sub_eq_add_neg,smul_add,smul_neg,smul_smul,← neg_smul]
    rw [← add_assoc,← add_smul]
    congr 2 <;> simp only [div_eq_mul_inv]
    · have g := mul_inv_cancel₀ hd.ne'
      rw [sub_eq_add_neg] at g
      linear_combination g / 8
    · ring
  obtain ⟨hp,he,hsq,_,hn⟩ := outside3 (t/(8-t))
    (by rw [lt_div_iff₀ hd];linarith) (by rw [div_lt_iff₀ hd];linarith)
  refine ⟨e.symm ▸ hp,by rw [e,he],?_,by rw [e,hsq];field_simp;ring,by rw [e];exact hn⟩
  rw [Matrix.mul_smul,Matrix.smul_mul,tsmul,tsmul,Matrix.mul_sub,mul_one,tsub,swap_t,
    Matrix.mul_smul,Matrix.mul_smul,tsmul,tsmul]
  have hh : tr (swap0 * swap0) = 4 := swap_s
  rw [hh]
  field_simp; ring
