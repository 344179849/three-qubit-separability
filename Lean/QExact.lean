import QSharp
import QFour
import QBip
open Matrix ThreeQubitMatrixBridge ThreeQubitPauliCoordinates
noncomputable section
namespace Q
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped ComplexOrder

theorem K4_norm : hs K4 = dimR (Fin 2 × ProductIndex) * 21 := by
  rw [K4_hs,dim4];norm_num
theorem energy4 : IsGreatest (EnergyRange P4) 21 := energy four K4_bp K4_tr K4_norm

theorem outside4 (t : ℝ) (ht : 1/21 < t) (hu : t < 1/Real.sqrt 336) :
    (ray K4 t).PosDef ∧ tr (ray K4 t) = 1 ∧ hs (ray K4 t) = (1+21*t^2)/16 ∧
    hs (ray K4 t) < 17/256 ∧ tr ((1-K4)*ray K4 t) = 1-21*t ∧ ¬Sep P4 (ray K4 t) := by
  have e : hs (ray K4 t) = (1+21*t^2)/16 := by rw [ray_hs K4_tr K4_norm,dim4]
  have hc : t^2*336 < 1 := by
    have g := pow_lt_pow_left₀ hu (by linarith) (by decide : 2 ≠ 0)
    rw [div_pow,Real.sq_sqrt (by norm_num)] at g
    linarith
  exact ⟨ray_pd_small K4_herm (by rw [K4_hs];exact hc),ray_t K4_tr t,e,by linarith,
    ray_pair K4_tr K4_norm t,ray_out K4_bp K4_tr K4_norm (by linarith)⟩

theorem all_cuts {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Nonempty β]
    (t : ℝ) (ht : 1/21 < t) (hu : t < 1/Real.sqrt 336)
    (e : α × β ≃ Fin 2 × ProductIndex) (U : Matrix.unitaryGroup (α × β) ℂ) :
    ¬Sep P4 (ray K4 t) ∧
    Sep (bip α β) (U.valᴴ * ((ray K4 t).submatrix e e) * U.val) := by
  obtain ⟨h,r,_,p,_,n⟩ := outside4 t ht hu
  exact ⟨n,bip_sep_unitary h.1 r (by rw [dim4];linarith) e U⟩

theorem near4 : Near P4 (11/168) := by
  intro q hq
  have hb : (1:ℝ)/21 < 1/Real.sqrt 336 := by
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 336)]
  obtain ⟨u,hu,hv,hp⟩ := exists_near (f:= fun x : ℝ => (1+21*x^2)/16)
    (by fun_prop) (p:=q) (by linarith) hb
  obtain ⟨h,t,e,_,_,n⟩ := outside4 u hu hv
  exact ⟨_,h,t,lt_of_not_ge (fun hp' => n (ball4 h.1 t hp').1), e.trans_lt hp,n⟩

theorem exact4 : IsGreatest (PurityTests P4) (11/168) ∧ IsGreatest (BallTests P4) (1/336) :=
  sharp_of_near (fun _ h t p => (ball4 h t p).1) (by norm_num) (by rw [dim4];norm_num) near4

theorem radius4 : IsGreatest (Radii P4) (1 / Real.sqrt 336) :=
  radii exact4.2 (by positivity) (by rw [div_pow,Real.sq_sqrt (by norm_num)];norm_num)

theorem main :
    IsGreatest (Radii P3) (1 / Real.sqrt 56) ∧ IsGreatest (PurityTests P3) (1/7) ∧
    Near P3 (1/7) ∧ IsGreatest (Radii P4) (1 / Real.sqrt 336) ∧
    IsGreatest (PurityTests P4) (11/168) ∧ Near P4 (11/168) :=
  ⟨radius3, exact3.1, near3, radius4, exact4.1, near4⟩
#print axioms main
#print axioms all_cuts
