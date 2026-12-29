import QSharp
/-! Three qubits. The noise fraction q multiplies I/8. -/
noncomputable section
open Matrix ThreeQubitMatrixBridge
open scoped ComplexOrder
namespace Q.Noise

def mix (A : Witness) (q : ℝ) : Witness :=
  (1-q) • A + (q/8) • (1 : Witness)

def level (P : ℝ) : ℝ :=
  if P ≤ 1/7 then 0 else 1 - 1/Real.sqrt (56*P-7)

def fractions (A : Witness) : Set ℝ :=
  {q | 0 ≤ q ∧ q ≤ 1 ∧ Sep P3 (mix A q)}

def common (P : ℝ) : Set ℝ :=
  {q | 0 ≤ q ∧ q ≤ 1 ∧ ∀ A : Witness, A.PosSemidef → tr A = 1 → hs A = P →
    Sep P3 (mix A q)}

lemma mix_trace {A : Witness} (ht : tr A = 1) (q : ℝ) : tr (mix A q) = 1 := by
  rw [mix, tadd, tsmul, tsmul, ht, traceId, dim3]
  ring

lemma mix_purity {A : Witness} (ht : tr A = 1) (q : ℝ) :
    hs (mix A q) = 1/8 + (1-q)^2*(hs A-1/8) := by
  rw [mix, expandHs, hsm, Matrix.mul_one, tsmul, ht, squareId, dim3]
  ring

lemma level_ok (P : ℝ) :
    0 ≤ level P ∧ level P ≤ 1 ∧ 1/8 + (1-level P)^2*(P-1/8) ≤ 1/7 := by
  unfold level
  split_ifs with h
  · refine ⟨le_rfl,by norm_num,?_⟩
    linarith
  · have hx : 1 < Real.sqrt (56*P-7) := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    have hp : 0 < Real.sqrt (56*P-7) := by linarith
    refine ⟨sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith)),
      sub_le_self _ (by positivity), ?_⟩
    rw [sub_sub_cancel, div_pow, Real.sq_sqrt (by linarith)]
    have hh : 0 < 56*P-7 := by linarith
    rw [div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ hh]
    nlinarith

theorem guarantee (P : ℝ) : level P ∈ common P := by
  obtain ⟨hl,hu,hp⟩ := level_ok P
  refine ⟨hl, hu, ?_⟩
  intro A ha ht he
  have hm : (mix A (level P)).IsHermitian :=
    (hreal _ ha.1).add (hreal _ isHermitian_one)
  exact (ball3 hm (mix_trace ht _) (by rw [mix_purity ht, he]; exact hp)).1

lemma ray_psd {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1/3) : (ray K3 u).PosSemidef := by
  have h := ray_h K3_herm u
  refine ⟨h,fun v => ?_⟩
  have e : star (star v ⬝ᵥ (ray K3 u *ᵥ v)) = star v ⬝ᵥ (ray K3 u *ᵥ v) := by
    rw [← star_dotProduct, star_mulVec, h.eq, ← dotProduct_mulVec]
  have hi := (Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using e)).symm
  have hp : 0 ≤ qf (ray K3 u) v := by
    rw [← qproj,ray,Matrix.smul_mul,tsmul,Matrix.add_mul,tadd,one_mul,Matrix.smul_mul,tsmul]
    apply mul_nonneg (by unfold dimR; positivity)
    have hn : 0 ≤ tr (proj v) := by
      by_cases hz : v = 0
      · rw [hz,tr,proj_trace];simp
      · exact (trproj_pos hz).le
    linarith only [mul_le_mul_of_nonneg_left (K3_lower v) hu,
      mul_nonneg (sub_nonneg.mpr hv) hn]
  exact Complex.nonneg_iff.mpr ⟨hp,hi⟩

lemma ray_mix (u q : ℝ) : mix (ray K3 u) q = ray K3 ((1-q)*u) := by
  rw [mix,ray,ray,dim3]
  simp only [smul_add, smul_smul]
  rw [add_right_comm, ← add_smul]
  congr 2 <;> ring

theorem attainer (P : ℝ) (lo : 1/8 ≤ P) (hi : P ≤ 2/9) :
    ∃ A : Witness, A.PosSemidef ∧ tr A = 1 ∧ hs A = P ∧
      IsLeast (fractions A) (level P) := by
  let x := Real.sqrt (56*P-7)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have he : x^2 = 56*P-7 := Real.sq_sqrt (by linarith)
  have hx' : x/7 ≤ 1/3 := by nlinarith
  have ha := ray_psd (by positivity : 0 ≤ x/7) hx'
  have ht := ray_t K3_tr (x/7)
  have hp : hs (ray K3 (x/7)) = P := by
    rw [ray_hs K3_tr K3_norm,dim3]
    nlinarith
  obtain ⟨h1,h2,h3⟩ := guarantee P
  refine ⟨_,ha,ht,hp,⟨h1,h2,h3 _ ha ht hp⟩,?_⟩
  rintro q ⟨hq,_,hs⟩
  unfold level
  split_ifs with h
  · exact hq
  · have hpos : 0 < x := by nlinarith
    rw [ray_mix] at hs
    have g := sep_nonneg hs K3_bp
    rw [ray_pair K3_tr K3_norm] at g
    change 1 - 1/x ≤ q
    rw [sub_le_comm, le_div_iff₀ hpos]
    linarith

theorem sharp (P : ℝ) (lo : 1/8 ≤ P) (hi : P ≤ 2/9) :
    IsLeast (common P) (level P) := by
  obtain ⟨A, ha, ht, hp, hl⟩ := attainer P lo hi
  refine ⟨guarantee P, ?_⟩
  rintro q ⟨h1,h2,h3⟩
  exact hl.2 ⟨h1,h2,h3 A ha ht hp⟩
end Q.Noise
