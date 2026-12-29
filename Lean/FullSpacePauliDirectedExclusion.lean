import FullSpacePauliSiteSectors

/-!
# M7 candidate A: conditional directed exclusion (scalar shell)

This file formalises the *scalar arithmetic* of
`verification/fullspace_singular_slices.md` §6.3 as a conditional theorem.
Every analytic/geometric input is an explicit hypothesis carrying the full
physical quantifiers (global energy maximizer `W`, site `i`, compatible
orthogonal unit singular frame, unit kernel vectors, stationarity budget,
filter bounds and affine slice bounds).  No unproved assertion or opaque
definition is introduced, and no conclusion is buried in a hypothesis.

`directed_exclusion_31_4` proves `E < 31/4`; `directed_purity_35_248` converts
`E < 31/4` into `p_FS = 1/8 + 1/(8E) > 35/248`.  This remains a conditional
result: `E ≤ 7` and the original full-separability conjecture are not proved.
-/

namespace ThreeQubitDirectedExclusion

open scoped BigOperators
open ThreeQubitMatrixBridge
open ThreeQubitPauliCoordinates

set_option maxHeartbeats 2000000

/-! ### Site-resolved scalar data derived from the compiled sector modules -/

/-- One-body energy carried by site `i` (`0,1,2` = first, second, third). -/
noncomputable def siteOneBody (W : Witness) : Fin 3 → ℝ
  | 0 => siteOne W
  | 1 => siteTwo W
  | 2 => siteThree W

/-- Two-body energy of the pair complementary to site `i`. -/
noncomputable def siteComplementPair (W : Witness) : Fin 3 → ℝ
  | 0 => pair23 W
  | 1 => pair13 W
  | 2 => pair12 W

theorem sum_siteOneBody (W : Witness) : (∑ i : Fin 3, siteOneBody W i) = oneBodyEnergy W := by
  rw [show (∑ i : Fin 3, siteOneBody W i) = siteOne W + siteTwo W + siteThree W by
    simp [siteOneBody, Fin.sum_univ_three]]
  exact (oneBodyEnergy_eq_site_sectors W).symm

theorem sum_siteComplementPair (W : Witness) :
    (∑ i : Fin 3, siteComplementPair W i) = twoBodyEnergy W := by
  rw [show (∑ i : Fin 3, siteComplementPair W i) = pair23 W + pair13 W + pair12 W by
    simp [siteComplementPair, Fin.sum_univ_three]]
  rw [twoBodyEnergy_eq_pair_sectors]
  ring

theorem siteOne_nonneg (W : Witness) : 0 ≤ siteOne W := by
  unfold siteOne
  exact Finset.sum_nonneg (fun r _ => by
    split_ifs <;> positivity)

theorem siteTwo_nonneg (W : Witness) : 0 ≤ siteTwo W := by
  unfold siteTwo
  exact Finset.sum_nonneg (fun r _ => by
    split_ifs <;> positivity)

theorem siteThree_nonneg (W : Witness) : 0 ≤ siteThree W := by
  unfold siteThree
  exact Finset.sum_nonneg (fun r _ => by
    split_ifs <;> positivity)

theorem pair12_nonneg (W : Witness) : 0 ≤ pair12 W := by
  unfold pair12
  exact Finset.sum_nonneg (fun r _ => by
    split_ifs <;> positivity)

theorem pair13_nonneg (W : Witness) : 0 ≤ pair13 W := by
  unfold pair13
  exact Finset.sum_nonneg (fun r _ => by
    split_ifs <;> positivity)

theorem pair23_nonneg (W : Witness) : 0 ≤ pair23 W := by
  unfold pair23
  exact Finset.sum_nonneg (fun r _ => by
    split_ifs <;> positivity)

theorem siteOneBody_nonneg (W : Witness) (i : Fin 3) : 0 ≤ siteOneBody W i := by
  fin_cases i <;> simp [siteOneBody, siteOne_nonneg W, siteTwo_nonneg W,
    siteThree_nonneg W]

theorem siteComplementPair_nonneg (W : Witness) (i : Fin 3) :
    0 ≤ siteComplementPair W i := by
  fin_cases i <;> simp [siteComplementPair, pair12_nonneg W, pair13_nonneg W,
    pair23_nonneg W]

/-! ### Geometric data (explicit analytic inputs; no reconstruction here) -/

/-- Unit vector in the three-dimensional singular/completion space. -/
def UnitVec (v : Fin 3 → ℝ) : Prop := (∑ k : Fin 3, v k ^ 2) = 1

/-- Orthogonality of two vectors in that space. -/
def OrthVec (v w : Fin 3 → ℝ) : Prop := (∑ k : Fin 3, v k * w k) = 0

/-- Two orthogonal unit singular directions `z₁,z₂` together with the unit
    completion direction `z₃` (a three-dimensional orthonormal frame). -/
structure SingularFrame where
  z₁ : Fin 3 → ℝ
  z₂ : Fin 3 → ℝ
  z₃ : Fin 3 → ℝ
  hz₁ : UnitVec z₁
  hz₂ : UnitVec z₂
  hz₃ : UnitVec z₃
  hz₁₂ : OrthVec z₁ z₂
  hz₁₃ : OrthVec z₁ z₃
  hz₂₃ : OrthVec z₂ z₃

/-- A unit kernel vector of one singular slice. -/
structure KernelVector where
  v : Fin 3 → ℝ
  hv : UnitVec v

/-! ### Main conditional exclusion -/

/-- Conditional scalar exclusion `E < 31/4`.

Analytic inputs (all explicit, all quantified over a global energy maximizer):

* `SingCompat` — relation recording that a frame consists of two compatible
  orthogonal unit singular directions of the slice at a site and that the two
  kernel vectors are unit kernels (freely chosen inside degenerate kernels);
* `hS8` — §6 eq. (S8): `d ≤ A + max{0, 3a_i − d√a_i}` for every maximizer,
  site, singular frame and compatible kernel pair;
* `hCompat` — existence of such compatible frames/kernels at every site;
* `hBudget` — §3 stationary budget `5E − 2A − 2C + dR ≤ 27`;
* `hFilter` — §3 local filter bound `C ≤ 7 + m_i − 7a_i`;
* `hSlice` — §3 affine slice bound `a_i + m_i + C ≤ 7`.

The equalities `E = A+B+C`, `A = Σ a_i`, `B = Σ m_i`, `r_i = √(3a_i)` and
`a_i, m_i ≥ 0` are *not* hypotheses: they are proved from the compiled site
sector modules `matrixEnergy_eq_site_sectors`, `oneBodyEnergy_eq_site_sectors`
and `twoBodyEnergy_eq_pair_sectors`. -/
theorem directed_exclusion_31_4
    (SingCompat : Witness → Fin 3 → SingularFrame → KernelVector → KernelVector → Prop)
    (W : Witness) (hW : admissible W)
    (hmax : ∀ V, admissible V → matrixEnergy V ≤ matrixEnergy W)
    (hS8 :
      ∀ (V : Witness), admissible V →
        (∀ U, admissible U → matrixEnergy U ≤ matrixEnergy V) →
        ∀ (i : Fin 3) (F : SingularFrame) (x y : KernelVector),
          SingCompat V i F x y →
          matrixEnergy V - 7 ≤ oneBodyEnergy V +
            max 0 (3 * siteOneBody V i - (matrixEnergy V - 7) * Real.sqrt (siteOneBody V i)))
    (hCompat :
      ∀ (V : Witness), admissible V →
        (∀ U, admissible U → matrixEnergy U ≤ matrixEnergy V) →
        ∀ i : Fin 3, ∃ F : SingularFrame, ∃ x : KernelVector, ∃ y : KernelVector,
          SingCompat V i F x y)
    (hBudget :
      ∀ (V : Witness), admissible V →
        (∀ U, admissible U → matrixEnergy U ≤ matrixEnergy V) →
        5 * matrixEnergy V - 2 * oneBodyEnergy V - 2 * threeBodyEnergy V +
          (matrixEnergy V - 7) *
            (∑ i : Fin 3, Real.sqrt (3 * siteOneBody V i)) ≤ 27)
    (hFilter :
      ∀ (V : Witness), admissible V →
        (∀ U, admissible U → matrixEnergy U ≤ matrixEnergy V) →
        ∀ i : Fin 3,
          threeBodyEnergy V ≤ 7 + siteComplementPair V i - 7 * siteOneBody V i)
    (hSlice :
      ∀ (V : Witness), admissible V →
        (∀ U, admissible U → matrixEnergy U ≤ matrixEnergy V) →
        ∀ i : Fin 3,
          siteOneBody V i + siteComplementPair V i + threeBodyEnergy V ≤ 7) :
    matrixEnergy W < 31 / 4 := by
  let A : ℝ := oneBodyEnergy W
  let B : ℝ := twoBodyEnergy W
  let C : ℝ := threeBodyEnergy W
  let E : ℝ := matrixEnergy W
  let d : ℝ := E - 7
  let a : Fin 3 → ℝ := siteOneBody W
  let m : Fin 3 → ℝ := siteComplementPair W
  let r : Fin 3 → ℝ := fun i => Real.sqrt (3 * a i)
  let R : ℝ := ∑ i : Fin 3, r i
  have hAdef : A = oneBodyEnergy W := rfl
  have hBdef : B = twoBodyEnergy W := rfl
  have hCdef : C = threeBodyEnergy W := rfl
  have hEdef : E = matrixEnergy W := rfl
  have hadef : a = siteOneBody W := rfl
  have hmdef : m = siteComplementPair W := rfl
  have hrdef : r = fun i => Real.sqrt (3 * a i) := rfl
  have hRdef : R = ∑ i : Fin 3, r i := rfl
  let k₁ : ℝ := (13 : ℝ) / 20
  let k₂ : ℝ := (3 : ℝ) / 7
  have hk1def : k₁ = (13 : ℝ) / 20 := rfl
  have hk2def : k₂ = (3 : ℝ) / 7 := rfl

  have hA_sum : A = ∑ i : Fin 3, a i := by
    dsimp [A, a]
    exact (sum_siteOneBody W).symm
  have hB_sum : B = ∑ i : Fin 3, m i := by
    dsimp [B, m]
    exact (sum_siteComplementPair W).symm
  have hA_sum3 : A = a 0 + a 1 + a 2 := by
    simpa [Fin.sum_univ_three] using hA_sum
  have hB_sum3 : B = m 0 + m 1 + m 2 := by
    simpa [Fin.sum_univ_three] using hB_sum
  have hRsum3 : R = r 0 + r 1 + r 2 := by
    simp [R, Fin.sum_univ_three]
  have hEABC : E = A + B + C := by
    dsimp [E, A, B, C]
    rw [matrixEnergy_eq_site_sectors hW, oneBodyEnergy_eq_site_sectors,
      twoBodyEnergy_eq_pair_sectors]
    ring
  have hdE : d = E - 7 := rfl
  have ha0 : ∀ i, 0 ≤ a i := by
    intro i
    dsimp [a]
    exact siteOneBody_nonneg W i
  have hm0 : ∀ i, 0 ≤ m i := by
    intro i
    dsimp [m]
    exact siteComplementPair_nonneg W i
  have hr0 : ∀ i, 0 ≤ r i := by
    intro i
    dsimp [r]
    exact Real.sqrt_nonneg _
  have hrsq : ∀ i, (r i) ^ 2 = 3 * a i := by
    intro i
    dsimp [r]
    rw [Real.sq_sqrt]
    nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, ha0 i]
  have hR0 : 0 ≤ R := by
    dsimp [R]
    exact Finset.sum_nonneg (fun i _ => hr0 i)

  have hBudgetW : 5 * E - 2 * A - 2 * C + d * R ≤ 27 := by
    simpa [E, A, C, d, R, r, a] using hBudget W hW hmax
  have hFilterW : ∀ i, C ≤ 7 + m i - 7 * a i := by
    intro i
    simpa [C, m, a] using hFilter W hW hmax i
  have hSliceW : ∀ i, a i + m i + C ≤ 7 := by
    intro i
    simpa [a, m, C] using hSlice W hW hmax i
  have hS8W : ∀ i, d ≤ A + max 0 (3 * a i - d * Real.sqrt (a i)) := by
    intro i
    rcases hCompat W hW hmax i with ⟨F, x, y, hcomp⟩
    simpa [d, A, a] using hS8 W hW hmax i F x y hcomp

  -- Turn the scalar abbreviations into free variables so that the arithmetic
  -- tactics treat them uniformly; their defining equations remain available.
  clear_value A
  clear_value B
  clear_value C
  clear_value E
  clear_value d
  clear_value a
  clear_value m
  clear_value r
  clear_value R

  have hfsum : 3 * C ≤ 21 + B - 7 * A := by
    have h0 := hFilterW 0
    have h1 := hFilterW 1
    have h2 := hFilterW 2
    nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, h0, h1, h2, hA_sum3, hB_sum3]
  have hFilterSum : 4 * C ≤ E + 21 - 8 * A := by
    nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hfsum, hEABC]
  have hmid1 : 2 * A + d * R ≤ 27 - 5 * E + 4 * A + 2 * C := by
    nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hBudgetW]
  have hmid2 : 27 - 5 * E + 4 * A + 2 * C ≤ 6 - 9 * d / 2 := by
    nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hFilterSum, hdE]
  have hStrong : 2 * A + d * R ≤ 6 - 9 * d / 2 := le_trans hmid1 hmid2

  by_contra hnot
  have hEge : 31 / 4 ≤ E := by
    rw [hEdef]
    exact le_of_not_gt hnot
  have hdge : (3 : ℝ) / 4 ≤ d := by nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hdE, hEge]
  have hStrongCap : 2 * A + d * R ≤ (21 : ℝ) / 8 := by nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hStrong, hdge]

  by_cases hAd : d ≤ A
  · -- Case 1: A ≥ d.  Equality analysis forces a site with a_i = 0 and C ≥ 7,
    -- contradicting the summed affine slice bound.
    have hRsq_expand : R ^ 2 = 3 * A + 2 * (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) := by
      rw [hRsum3, hA_sum3]
      ring_nf
      nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hrsq 0, hrsq 1, hrsq 2]
    have hRsq : (3 : ℝ) * A ≤ R ^ 2 := by
      have h01 : 0 ≤ r 0 * r 1 := mul_nonneg (hr0 0) (hr0 1)
      have h02 : 0 ≤ r 0 * r 2 := mul_nonneg (hr0 0) (hr0 2)
      have h12 : 0 ≤ r 1 * r 2 := mul_nonneg (hr0 1) (hr0 2)
      nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hRsq_expand, h01, h02, h12]
    have hRge : (3 : ℝ) / 2 ≤ R := by
      have hs : ((3 : ℝ) / 2) ^ 2 ≤ R ^ 2 := by nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hRsq, hAd, hdge]
      exact (sq_le_sq₀ (by norm_num) hR0).mp hs
    have hd_eq : d = (3 : ℝ) / 4 := by nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hStrong, hAd, hdge, hRge]
    have hA_eq : A = (3 : ℝ) / 4 := by nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hStrong, hAd, hdge, hRge, hd_eq]
    have hR_eq : R = (3 : ℝ) / 2 := by
      nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hStrong, hAd, hdge, hRge, hd_eq, hA_eq]
    have hBudget_eq : 2 * A + d * R = 6 - 9 * d / 2 := by
      nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hStrong, hd_eq, hA_eq, hR_eq]
    have hmid1_eq : 27 - 5 * E + 4 * A + 2 * C = 6 - 9 * d / 2 := by
      nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hBudget_eq, hmid1, hmid2]
    have h4Ceq : 4 * C = E + 21 - 8 * A := by
      nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hmid1_eq, hdE]
    have hfsum_eq : 3 * C = 21 + B - 7 * A := by
      nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, h4Ceq, hEABC]
    have hf0eq : C = 7 + m 0 - 7 * a 0 := by
      have h0 := hFilterW 0
      have h1 := hFilterW 1
      have h2 := hFilterW 2
      nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, h0, h1, h2, hfsum_eq, hA_sum3, hB_sum3]
    have hf1eq : C = 7 + m 1 - 7 * a 1 := by
      have h0 := hFilterW 0
      have h1 := hFilterW 1
      have h2 := hFilterW 2
      nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, h0, h1, h2, hfsum_eq, hA_sum3, hB_sum3]
    have hf2eq : C = 7 + m 2 - 7 * a 2 := by
      have h0 := hFilterW 0
      have h1 := hFilterW 1
      have h2 := hFilterW 2
      nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, h0, h1, h2, hfsum_eq, hA_sum3, hB_sum3]
    have hRsum : r 0 + r 1 + r 2 = (3 : ℝ) / 2 := by
      rw [hRdef] at hR_eq
      simpa [Fin.sum_univ_three] using hR_eq
    have hsumcross : r 0 * r 1 + r 0 * r 2 + r 1 * r 2 = 0 := by
      nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hrsq 0, hrsq 1, hrsq 2, hA_sum3, hA_eq, hRsum]
    have ha_zero_one : a 0 = 0 ∨ a 1 = 0 ∨ a 2 = 0 := by
      have h01zero : r 0 * r 1 = 0 := by
        have h01n : 0 ≤ r 0 * r 1 := mul_nonneg (hr0 0) (hr0 1)
        have h02n : 0 ≤ r 0 * r 2 := mul_nonneg (hr0 0) (hr0 2)
        have h12n : 0 ≤ r 1 * r 2 := mul_nonneg (hr0 1) (hr0 2)
        nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, h01n, h02n, h12n, hsumcross]
      rcases mul_eq_zero.mp h01zero with h0 | h1
      · left
        nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hrsq 0, h0]
      · right; left
        nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hrsq 1, h1]
    have hCge7 : 7 ≤ C := by
      rcases ha_zero_one with hz | hz | hz
      · nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hf0eq, hm0 0, hz]
      · nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hf1eq, hm0 1, hz]
      · nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hf2eq, hm0 2, hz]
    have hslice_sum : E + 2 * C ≤ 21 := by
      have h0 := hSliceW 0
      have h1 := hSliceW 1
      have h2 := hSliceW 2
      nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, h0, h1, h2, hA_sum3, hB_sum3, hEABC]
    nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hslice_sum, hCge7, hEge]
  · -- Case 2: A < d.  S8 + a rational two-region certificate on A forces
    -- 2A + dR > 21/8, contradicting hStrongCap.
    have hA_lt_d : A < d := lt_of_not_ge hAd
    have hd2ge : (27 : ℝ) / 49 ≤ d ^ 2 := by
      have hsq : ((3 : ℝ) / 4) ^ 2 ≤ d ^ 2 := by
        nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hdge, sq_nonneg (d - (3 : ℝ) / 4)]
      norm_num at hsq
      nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hsq]
    have hS8low : ∀ i, d - A ≤ (r i) ^ 2 - (3 : ℝ) / 7 * r i := by
      intro i
      have hs8 := hS8W i
      have hu : 3 * a i - d * Real.sqrt (a i) ≥ d - A := by
        by_cases hc : 0 ≤ 3 * a i - d * Real.sqrt (a i)
        · rw [max_eq_right hc] at hs8
          linarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hs8]
        · rw [max_eq_left (le_of_not_ge hc)] at hs8
          exfalso
          linarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hs8, hA_lt_d]
      have hs_i : (Real.sqrt (a i)) ^ 2 = a i := Real.sq_sqrt (ha0 i)
      have hs_nonneg : 0 ≤ Real.sqrt (a i) := Real.sqrt_nonneg _
      have har_nonneg : 0 ≤ (3 : ℝ) / 7 * r i := mul_nonneg (by norm_num) (hr0 i)
      have hd_nonneg : 0 ≤ d := le_trans (by norm_num) hdge
      have hd_s_nonneg : 0 ≤ d * Real.sqrt (a i) := mul_nonneg hd_nonneg hs_nonneg
      have hmul : 0 ≤ (d ^ 2 - (27 : ℝ) / 49) * a i :=
        mul_nonneg (sub_nonneg.mpr hd2ge) (ha0 i)
      have hsqcomp : ((3 : ℝ) / 7 * r i) ^ 2 ≤ (d * Real.sqrt (a i)) ^ 2 := by
        nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hrsq i, hs_i, hmul]
      have hds : (3 : ℝ) / 7 * r i ≤ d * Real.sqrt (a i) := by
        exact (sq_le_sq₀ har_nonneg hd_s_nonneg).mp hsqcomp
      rw [← hrsq i] at hu
      linarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hu, hds]
    have hr_gt_alpha : ∀ i, (3 : ℝ) / 7 < r i := by
      intro i
      have hlow := hS8low i
      by_cases hrle : r i ≤ (3 : ℝ) / 7
      · have hprod : 0 ≤ r i * ((3 : ℝ) / 7 - r i) :=
          mul_nonneg (hr0 i) (sub_nonneg.mpr hrle)
        exfalso
        nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hlow, hprod, hA_lt_d]
      · exact lt_of_not_ge hrle
    have hA_gt_A0 : (21 : ℝ) / 40 < A := by
      by_cases hAle : A ≤ (21 : ℝ) / 40
      · have hri_gt_k0 : ∀ i, (29 : ℝ) / 40 < r i := by
          intro i
          have hlow := hS8low i
          have hlow' : (9 : ℝ) / 40 ≤ (r i) ^ 2 - (3 : ℝ) / 7 * r i := by
            nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hlow, hdge, hAle]
          have hfk : ((29 : ℝ) / 40) ^ 2 - (3 : ℝ) / 7 * ((29 : ℝ) / 40) =
              (2407 : ℝ) / 11200 := by norm_num
          have hprodpos : 0 < (r i - (29 : ℝ) / 40) *
              (r i + (29 : ℝ) / 40 - (3 : ℝ) / 7) := by
            nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hlow', hfk]
          have hfacpos : 0 < r i + (29 : ℝ) / 40 - (3 : ℝ) / 7 := by
            nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hr_gt_alpha i]
          have hpos : 0 < r i - (29 : ℝ) / 40 :=
            pos_of_mul_pos_left hprodpos (le_of_lt hfacpos)
          nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hpos]
        have h0sq : ((29 : ℝ) / 40) ^ 2 < (r 0) ^ 2 := by
          have hp : 0 < (r 0 - (29 : ℝ) / 40) * (r 0 + (29 : ℝ) / 40) := by
            exact mul_pos (sub_pos.mpr (hri_gt_k0 0)) (by nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hri_gt_k0 0])
          nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hp]
        have h1sq : ((29 : ℝ) / 40) ^ 2 < (r 1) ^ 2 := by
          have hp : 0 < (r 1 - (29 : ℝ) / 40) * (r 1 + (29 : ℝ) / 40) := by
            exact mul_pos (sub_pos.mpr (hri_gt_k0 1)) (by nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hri_gt_k0 1])
          nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hp]
        have h2sq : ((29 : ℝ) / 40) ^ 2 < (r 2) ^ 2 := by
          have hp : 0 < (r 2 - (29 : ℝ) / 40) * (r 2 + (29 : ℝ) / 40) := by
            exact mul_pos (sub_pos.mpr (hri_gt_k0 2)) (by nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hri_gt_k0 2])
          nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hp]
        nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hA_sum3, hrsq 0, hrsq 1, hrsq 2, h0sq, h1sq, h2sq, hAle]
      · exact lt_of_not_ge hAle
    clear_value k₁
    clear_value k₂
    have hR_lower (k : ℝ) (hk0 : 0 ≤ k) (hrk : ∀ i, k ≤ r i)
        (hrad : 0 ≤ 3 * A - 2 * k ^ 2) :
        2 * k + Real.sqrt (3 * A - 2 * k ^ 2) ≤ R := by
      have h01 : 0 ≤ (r 0 - k) * (r 1 - k) :=
        mul_nonneg (sub_nonneg.mpr (hrk 0)) (sub_nonneg.mpr (hrk 1))
      have h02 : 0 ≤ (r 0 - k) * (r 2 - k) :=
        mul_nonneg (sub_nonneg.mpr (hrk 0)) (sub_nonneg.mpr (hrk 2))
      have h12 : 0 ≤ (r 1 - k) * (r 2 - k) :=
        mul_nonneg (sub_nonneg.mpr (hrk 1)) (sub_nonneg.mpr (hrk 2))
      have hid : (R - 2 * k) ^ 2 - (3 * A - 2 * k ^ 2) =
          2 * ((r 0 - k) * (r 1 - k) + (r 0 - k) * (r 2 - k) +
            (r 1 - k) * (r 2 - k)) := by
        rw [hRsum3, hA_sum3]
        ring_nf
        nlinarith only [hrsq 0, hrsq 1, hrsq 2]
      have hsq_le : 3 * A - 2 * k ^ 2 ≤ (R - 2 * k) ^ 2 := by
        nlinarith only [hid, h01, h02, h12]
      have hR2k0 : 0 ≤ R - 2 * k := by
        nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hrk 0, hrk 1, hrk 2, hk0, hRsum3]
      have hsqrt_le : Real.sqrt (3 * A - 2 * k ^ 2) ≤ R - 2 * k := by
        have hsq := Real.sq_sqrt hrad
        exact (sq_le_sq₀ (Real.sqrt_nonneg _) hR2k0).mp (by nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hsq_le, hsq])
      nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hsqrt_le]
    by_cases hA_small : A ≤ (57 : ℝ) / 100
    · have hrk1 : ∀ i, k₁ ≤ r i := by
        intro i
        have hlow := hS8low i
        have hlow' : (9 : ℝ) / 50 ≤ (r i) ^ 2 - (3 : ℝ) / 7 * r i := by
          nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hlow, hdge, hA_small]
        have hfk1 : k₁ ^ 2 - (3 : ℝ) / 7 * k₁ ≤ (9 : ℝ) / 50 := by
          rw [hk1def]; norm_num
        have hprod : 0 ≤ (r i - k₁) * (r i + k₁ - (3 : ℝ) / 7) := by
          nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hlow', hfk1]
        have hfac : 0 < r i + k₁ - (3 : ℝ) / 7 := by
          nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hr_gt_alpha i]
        have hnonneg : 0 ≤ r i - k₁ := nonneg_of_mul_nonneg_left hprod hfac
        nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hnonneg]
      have hrad1 : 0 ≤ 3 * A - 2 * k₁ ^ 2 := by nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hA_gt_A0]
      have hRlow := hR_lower k₁ (by rw [hk1def]; norm_num) hrk1 hrad1
      have hrad1gt : ((17 : ℝ) / 20) ^ 2 < 3 * A - 2 * k₁ ^ 2 := by
        nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hA_gt_A0]
      have hsqrt1 : (17 : ℝ) / 20 < Real.sqrt (3 * A - 2 * k₁ ^ 2) := by
        have hsq := Real.sq_sqrt hrad1
        have hsn := Real.sqrt_nonneg (3 * A - 2 * k₁ ^ 2)
        nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hsq, hsn, hrad1gt]
      have hRgt : (43 : ℝ) / 20 < R := by nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hRlow, hsqrt1]
      have hfloor : (213 : ℝ) / 80 < 2 * A + d * R := by
        nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hA_gt_A0, hdge, hRgt]
      nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hStrongCap, hfloor]
    · have hA_ge : (57 : ℝ) / 100 ≤ A := le_of_not_ge hA_small
      have hrk2 : ∀ i, k₂ ≤ r i := by
        intro i
        rw [hk2def]
        exact le_of_lt (hr_gt_alpha i)
      have hrad2 : 0 ≤ 3 * A - 2 * k₂ ^ 2 := by nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hA_ge]
      have hRlow := hR_lower k₂ (by rw [hk2def]; norm_num) hrk2 hrad2
      have hrad2gt : ((23 : ℝ) / 20) ^ 2 < 3 * A - 2 * k₂ ^ 2 := by
        nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hA_ge]
      have hsqrt2 : (23 : ℝ) / 20 < Real.sqrt (3 * A - 2 * k₂ ^ 2) := by
        have hsq := Real.sq_sqrt hrad2
        have hsn := Real.sqrt_nonneg (3 * A - 2 * k₂ ^ 2)
        nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hsq, hsn, hrad2gt]
      have hRgt : (281 : ℝ) / 140 < R := by nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hRlow, hsqrt2]
      have hfloor : (7407 : ℝ) / 2800 < 2 * A + d * R := by
        nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hA_ge, hdge, hRgt]
      nlinarith only [hAdef, hBdef, hCdef, hEdef, hdE, hRdef, hk1def, hk2def, hStrongCap, hfloor]

/-! ### Purity conversion -/

/-- From `E < 31/4` and the M2 purity relation `p_FS = 1/8 + 1/(8E)` obtain
`p_FS > 35/248`.  The `E = 8p − 1` conversion itself is not reproved: only the
rational arithmetic of the new endpoint is checked. -/
theorem directed_purity_35_248 {E p : ℝ}
    (hp : p = 1 / 8 + 1 / (8 * E))
    (h7 : 7 ≤ E) (hE : E < 31 / 4) :
    35 / 248 < p := by
  have hEpos : 0 < E := by linarith only [h7]
  have hden : 0 < 8 * E := by positivity
  have hrewrite : 1 / 8 + 1 / (8 * E) = (E + 1) / (8 * E) := by
    field_simp
  rw [hp, hrewrite]
  rw [lt_div_iff₀ hden]
  nlinarith only [hE]

end ThreeQubitDirectedExclusion

#check ThreeQubitDirectedExclusion.directed_exclusion_31_4
#check ThreeQubitDirectedExclusion.directed_purity_35_248
#print axioms ThreeQubitDirectedExclusion.directed_exclusion_31_4
#print axioms ThreeQubitDirectedExclusion.directed_purity_35_248
