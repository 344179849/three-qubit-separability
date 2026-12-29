import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ThreeQubitSingularSlice

open scoped RealInnerProductSpace

/-- Algebraic part of the two-focus ellipse estimate, including the degenerate
case when the sum of the two focal distances is zero. -/
theorem transverse_sq_le_of_focal_data {s d t h p : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (ht : t ^ 2 ≤ s ^ 2) (hh : h ^ 2 ≤ s ^ 2)
    (hprod : s * d = t * h) (hsum : s ^ 2 + d ^ 2 = h ^ 2 + p + t ^ 2)
    (hzero : s = 0 → d = 0) :
    p ≤ (1 - t ^ 2) * (1 - h ^ 2) := by
  by_cases hs0 : s = 0
  · have hd0 := hzero hs0
    subst s
    subst d
    have ht0 : t = 0 := by nlinarith only [ht]
    have hh0 : h = 0 := by nlinarith only [hh]
    subst t
    subst h
    nlinarith only [hsum]
  · have hsq : s ^ 2 ≤ 1 := by nlinarith only [hs, hs1, mul_nonneg hs (sub_nonneg.mpr hs1)]
    have hh1 : h ^ 2 ≤ 1 := hh.trans hsq
    have hth : t ^ 2 * h ^ 2 ≤ s ^ 2 := calc
      _ ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left hh1 (sq_nonneg t)
      _ ≤ _ := by simpa using ht
    have hfac : 0 ≤ (1 - s ^ 2) * (s ^ 2 - t ^ 2 * h ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hsq) (sub_nonneg.mpr hth)
    have hd : s ^ 2 * d ^ 2 = t ^ 2 * h ^ 2 := by
      calc
        _ = (s * d) ^ 2 := by ring
        _ = (t * h) ^ 2 := by rw [hprod]
        _ = _ := by ring
    have hp : s ^ 2 * p = (s ^ 2 - t ^ 2) * (s ^ 2 - h ^ 2) := by
      have hhScaled : s ^ 2 * (s ^ 2 + d ^ 2) = s ^ 2 * (h ^ 2 + p + t ^ 2) :=
        congrArg (fun x : ℝ => s ^ 2 * x) hsum
      nlinarith only [hhScaled, hd]
    have heq :
        s ^ 2 * ((1 - t ^ 2) * (1 - h ^ 2) - p) =
          (1 - s ^ 2) * (s ^ 2 - t ^ 2 * h ^ 2) := by
      rw [mul_sub, hp]
      ring
    have hpos : 0 < s ^ 2 := sq_pos_of_ne_zero hs0
    have hn : 0 ≤ s ^ 2 * ((1 - t ^ 2) * (1 - h ^ 2) - p) := heq.symm ▸ hfac
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn hpos)

/-- The scalar focal data are supplied by the Euclidean distances. -/
theorem transverse_sq_le_of_focal_distances
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (l e : V) (t : ℝ) (he : ‖e‖ = 1) (ht : 0 ≤ t)
    (hfocus : ‖l + t • e‖ + ‖l - t • e‖ ≤ 2) :
    ‖l‖ ^ 2 - ⟪l, e⟫ ^ 2 ≤ (1 - t ^ 2) * (1 - ⟪l, e⟫ ^ 2) := by
  let rp := ‖l + t • e‖
  let rm := ‖l - t • e‖
  let s := (rp + rm) / 2
  let d := (rp - rm) / 2
  have hrp : 0 ≤ rp := norm_nonneg _
  have hrm : 0 ≤ rm := norm_nonneg _
  have hs : 0 ≤ s := by dsimp [s]; linarith only [hrp, hrm]
  have hs1 : s ≤ 1 := by dsimp [s]; linarith only [hfocus]
  have htv : ‖t • e‖ = t := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, he, mul_one]
  have hl : ‖l‖ ≤ s := by
    have ha : (2 : ℝ) • l = l + t • e + (l - t • e) := by
      rw [two_smul]
      abel
    have h := norm_add_le (l + t • e) (l - t • e)
    rw [← ha, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
    change 2 * ‖l‖ ≤ rp + rm at h
    dsimp [s]
    linarith only [h]
  have htS : t ≤ s := by
    have ha : (2 : ℝ) • (t • e) = l + t • e - (l - t • e) := by
      rw [two_smul]
      abel
    have h := norm_sub_le (l + t • e) (l - t • e)
    rw [← ha, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), htv] at h
    change 2 * t ≤ rp + rm at h
    dsimp [s]
    linarith only [h]
  have hle : |⟪l, e⟫| ≤ s := by
    have h := abs_real_inner_le_norm l e
    rw [he, mul_one] at h
    exact h.trans hl
  have htsq := (sq_le_sq₀ ht hs).mpr htS
  have hhsq := (sq_le_sq₀ (abs_nonneg _) hs).mpr hle
  rw [sq_abs] at hhsq
  have hp2 : rp ^ 2 = ‖l‖ ^ 2 + 2 * (t * ⟪l, e⟫) + t ^ 2 := by
    dsimp [rp]
    rw [norm_add_sq_real, real_inner_smul_right, htv]
  have hm2 : rm ^ 2 = ‖l‖ ^ 2 - 2 * (t * ⟪l, e⟫) + t ^ 2 := by
    dsimp [rm]
    rw [norm_sub_sq_real, real_inner_smul_right, htv]
  have hprod : s * d = t * ⟪l, e⟫ := by
    dsimp [s, d]
    nlinarith only [hp2, hm2]
  have hsum : s ^ 2 + d ^ 2 =
      ⟪l, e⟫ ^ 2 + (‖l‖ ^ 2 - ⟪l, e⟫ ^ 2) + t ^ 2 := by
    dsimp [s, d]
    nlinarith only [hp2, hm2]
  have hd0 : s = 0 → d = 0 := by
    dsimp [s, d]
    intro hz
    linarith only [hz, hrp, hrm]
  exact transverse_sq_le_of_focal_data hs hs1 htsq hhsq hprod hsum hd0


private theorem sq_linear_le_of_cross_sq {h x c s : ℝ}
    (hh : h ^ 2 ≤ 1) (hs : 0 ≤ s) (hc : c ^ 2 ≤ (1 - h ^ 2) * s) :
    (h * x + c) ^ 2 ≤ x ^ 2 + s := by
  rcases eq_or_lt_of_le hh with he | he
  · have hz : c = 0 := by rw [he] at hc; nlinarith only [hc]
    calc
      _ = h ^ 2 * x ^ 2 := by rw [hz, add_zero, mul_pow]
      _ ≤ _ := by rw [he, one_mul]; linarith only [hs]
  · have hpos : 0 < 1 - h ^ 2 := sub_pos.mpr he
    have hid :
        (1 - h ^ 2) * (x ^ 2 + s - (h * x + c) ^ 2) =
          ((1 - h ^ 2) * x - h * c) ^ 2 + ((1 - h ^ 2) * s - c ^ 2) := by ring
    have hn : 0 ≤ (1 - h ^ 2) * (x ^ 2 + s - (h * x + c) ^ 2) := by
      rw [hid]
      exact add_nonneg (sq_nonneg _) (sub_nonneg.mpr hc)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn hpos)

/-- Support of the two-focus ellipsoid. The estimate remains valid when
the transverse axis vanishes at t = 1. -/
theorem inner_sq_le_of_focal_distances
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (l e x : V) (t : ℝ) (he : ‖e‖ = 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hl : ‖l‖ ≤ 1)
    (hfocus : ‖l + t • e‖ + ‖l - t • e‖ ≤ 2) :
    ⟪l, x⟫ ^ 2 ≤ (1 - t ^ 2) * ‖x‖ ^ 2 + (t * ⟪e, x⟫) ^ 2 := by
  let h := ⟪l, e⟫
  let a := ⟪e, x⟫
  let lp := l - h • e
  let xp := x - a • e
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hnorm (w : V) :
      ‖w - ⟪w, e⟫ • e‖ ^ 2 = ‖w‖ ^ 2 - ⟪w, e⟫ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right]
    ring
  have hlp : ‖lp‖ ^ 2 = ‖l‖ ^ 2 - h ^ 2 := hnorm l
  have hxp : ‖xp‖ ^ 2 = ‖x‖ ^ 2 - a ^ 2 := by
    simpa only [xp, a, real_inner_comm e x] using hnorm x
  have hlpa : ‖lp‖ ^ 2 ≤ (1 - t ^ 2) * (1 - h ^ 2) := by
    rw [hlp]
    exact transverse_sq_le_of_focal_distances l e t he ht0 hfocus
  have htSq := (sq_le_sq₀ ht0 (by norm_num : (0 : ℝ) ≤ 1)).mpr ht1
  have hu : 0 ≤ 1 - t ^ 2 := by linarith only [htSq]
  have hh : h ^ 2 ≤ 1 := by
    have ha := abs_real_inner_le_norm l e
    rw [he, mul_one] at ha
    have hbound : |h| ≤ 1 := ha.trans hl
    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg h) (by norm_num : (0 : ℝ) ≤ 1)).mpr hbound
  have hc : ⟪lp, xp⟫ ^ 2 ≤ (1 - h ^ 2) * ((1 - t ^ 2) * ‖xp‖ ^ 2) := by
    calc
      _ ≤ (‖lp‖ * ‖xp‖) ^ 2 := by
        have hb := abs_real_inner_le_norm lp xp
        simpa [sq_abs] using
          (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hb
      _ = ‖lp‖ ^ 2 * ‖xp‖ ^ 2 := by rw [mul_pow]
      _ ≤ ((1 - t ^ 2) * (1 - h ^ 2)) * ‖xp‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hlpa (sq_nonneg _)
      _ = _ := by ring
  have hdecomp : h * a + ⟪lp, xp⟫ = ⟪l, x⟫ := by
    dsimp [lp, xp]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hee]
    change h * a + (⟪l, x⟫ - h * a - (a * h - a * (h * 1))) = ⟪l, x⟫
    ring
  have hb := sq_linear_le_of_cross_sq (x := a) hh (mul_nonneg hu (sq_nonneg _)) hc
  rw [hdecomp, hxp] at hb
  calc
    _ ≤ a ^ 2 + (1 - t ^ 2) * (‖x‖ ^ 2 - a ^ 2) := hb
    _ = _ := by dsimp [a]; ring


private theorem norms_le_one_of_focal_distances
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (l v : V)
    (hfocus : ‖l + v‖ + ‖l - v‖ ≤ 2) : ‖l‖ ≤ 1 ∧ ‖v‖ ≤ 1 := by
  have hsum : (2 : ℝ) • l = (l + v) + (l - v) := by rw [two_smul]; abel
  have hdif : (2 : ℝ) • v = (l + v) - (l - v) := by rw [two_smul]; abel
  have h₁ := norm_add_le (l + v) (l - v)
  have h₂ := norm_sub_le (l + v) (l - v)
  rw [← hsum, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h₁
  rw [← hdif, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h₂
  constructor <;> linarith only [hfocus, h₁, h₂]

/-- Coordinate-free ellipse bound with an arbitrary axis, including v = 0. -/
theorem inner_sq_le_of_two_focus
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (l v x : V) (hfocus : ‖l + v‖ + ‖l - v‖ ≤ 2) :
    ⟪l, x⟫ ^ 2 ≤ (1 - ‖v‖ ^ 2) * ‖x‖ ^ 2 + ⟪v, x⟫ ^ 2 := by
  obtain ⟨hl, hv⟩ := norms_le_one_of_focal_distances l v hfocus
  rcases eq_or_ne v 0 with rfl | hv0
  · simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, one_mul,
      inner_zero_left, add_zero]
    have habs := (abs_real_inner_le_norm l x).trans
      (by simpa using mul_le_mul_of_nonneg_right hl (norm_nonneg x))
    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg x)).mpr habs
  · let e := ‖v‖⁻¹ • v
    have hne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
    have he : ‖e‖ = 1 := by
      simp [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), hne]
    have heq : ‖v‖ • e = v := by simp [e, smul_smul, mul_inv_cancel₀ hne]
    have hm := inner_sq_le_of_focal_distances l e x ‖v‖ he (norm_nonneg v) hv hl
      (by simpa only [heq] using hfocus)
    rw [← real_inner_smul_left, heq] at hm
    exact hm

/-- Full affine bounds on the unit sphere imply the elliptic support bound for
the linear term. The affine constant is used before eliminating the direction. -/
theorem inner_sq_le_of_affine_unit_bound
    (l v x : EuclideanSpace ℝ (Fin 3)) (b : ℝ)
    (hbound : ∀ z : EuclideanSpace ℝ (Fin 3), ‖z‖ = 1 →
      |b + ⟪l, z⟫| ≤ 1 + ⟪v, z⟫) :
    ⟪l, x⟫ ^ 2 ≤ (1 - ‖v‖ ^ 2) * ‖x‖ ^ 2 + ⟪v, x⟫ ^ 2 := by
  have norm_of_unit (u : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
      (hc : ∀ z : EuclideanSpace ℝ (Fin 3), ‖z‖ = 1 → ⟪u, z⟫ ≤ c) : ‖u‖ ≤ c := by
    by_cases hu : u = 0
    · simpa [hu] using hc (EuclideanSpace.single 0 1) (by simp [EuclideanSpace.norm_single])
    · let z := ‖u‖⁻¹ • u
      have hne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
      have hz : ‖z‖ = 1 := by
        simp [z, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)), hne]
      have hzinner : ⟪u, z⟫ = ‖u‖ := by
        change ⟪u, ‖u‖⁻¹ • u⟫ = ‖u‖
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
          inv_mul_cancel₀ hne, one_mul]
      simpa only [hzinner] using hc z hz
  have hminus : ‖l - v‖ ≤ 1 - b := by
    apply norm_of_unit
    intro z hz
    have h := (abs_le.mp (hbound z hz)).2
    rw [inner_sub_left]
    linarith only [h]
  have hplus : ‖l + v‖ ≤ 1 + b := by
    rw [← norm_neg]
    apply norm_of_unit
    intro z hz
    have h := (abs_le.mp (hbound z hz)).1
    rw [inner_neg_left, inner_add_left]
    linarith only [h]
  exact inner_sq_le_of_two_focus l v x (by linarith only [hminus, hplus])

end ThreeQubitSingularSlice

#print axioms ThreeQubitSingularSlice.transverse_sq_le_of_focal_data
#print axioms ThreeQubitSingularSlice.transverse_sq_le_of_focal_distances

#print axioms ThreeQubitSingularSlice.inner_sq_le_of_focal_distances

#print axioms ThreeQubitSingularSlice.inner_sq_le_of_two_focus
#print axioms ThreeQubitSingularSlice.inner_sq_le_of_affine_unit_bound
