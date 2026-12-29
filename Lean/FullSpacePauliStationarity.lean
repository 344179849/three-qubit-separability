import FullSpaceBound
import FullSpaceFilterNormalization

/-!
# Matrix-level trace identities for one-site Hermitian filters

This module connects the concrete matrix filtering of `FullSpaceMatrixBridge`
and `FullSpaceFilterNormalization` to the scalar stationarity theorem
`ThreeQubitFullSpace.filter_stationary_trace`.

For a Hermitian `2 x 2` direction `H` with `H * H = 1` and the one-site
filter `F_s = I + s H`, the filtered witness is `W_s = F_s W F_s`
(embedded with `localTensor`).  The polynomial trace identities proved here
are

* `Tr(W_s) = (1+s^2) Tr(W) + 2s Tr(H W)`,
* `Tr(W_s^2) = (1+s^2)^2 Tr(W^2) + 4s(1+s^2) Tr(H W^2) + 4s^2 Tr(H W H W)`.

At a global energy maximizer the cleared Frobenius-ratio comparison is exactly
the hypothesis of `filter_stationary_trace`, and the final theorem derives
`Tr(W) * Tr(H W^2) = Tr(W^2) * Tr(H W)`.

The Pauli-coordinate rewriting `2 Dᵀ g = (E-1) v` is not asserted here.
-/

namespace ThreeQubitMatrixBridge

noncomputable section
open scoped BigOperators
open Matrix

abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ

/-- The embedded one-site Hermitian direction, tensored with the identities. -/
def oneSiteMatrix (H : QubitMatrix) : Witness :=
  localTensor H 1 1

/-- The one-site Hermitian filter `I + s H`, tensored with the identities. -/
def oneSiteFilter (H : QubitMatrix) (s : ℝ) : Witness :=
  localTensor (1 + (s : ℂ) • H) 1 1

theorem oneSiteFilter_eq (H : QubitMatrix) (s : ℝ) :
    oneSiteFilter H s = 1 + (s : ℂ) • oneSiteMatrix H := by
  unfold oneSiteFilter oneSiteMatrix
  rw [localTensor_add, localTensor_smul, localTensor_one]

theorem oneSiteMatrix_mul_self {H : QubitMatrix} (hH2 : H * H = 1) :
    oneSiteMatrix H * oneSiteMatrix H = 1 := by
  unfold oneSiteMatrix
  rw [localTensor_mul, hH2]
  simp only [Matrix.mul_one]
  rw [localTensor_one]

/-- Entrywise form of `H * H = 1` for the four entries of a two-by-two matrix. -/
theorem qubitMatrix_sq_entries {H : QubitMatrix} (hH2 : H * H = 1) :
    H 0 0 * H 0 0 + H 0 1 * H 1 0 = 1 ∧
    H 0 0 * H 0 1 + H 0 1 * H 1 1 = 0 ∧
    H 1 0 * H 0 0 + H 1 1 * H 1 0 = 0 ∧
    H 1 0 * H 0 1 + H 1 1 * H 1 1 = 1 := by
  have h : ∀ i j : Fin 2, H i 0 * H 0 j + H i 1 * H 1 j = (1 : QubitMatrix) i j := by
    intro i j
    have := congrFun (congrFun hH2 i) j
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using h 0 0
  · simpa using h 0 1
  · simpa using h 1 0
  · simpa using h 1 1

/-- The square of the one-site filter, expanded into constant and linear terms. -/
theorem oneSiteFilter_sq {H : QubitMatrix} (hH2 : H * H = 1) (s : ℝ) :
    oneSiteFilter H s * oneSiteFilter H s =
      (1 + (s : ℂ) ^ 2) • (1 : Witness) + (2 * (s : ℂ)) • oneSiteMatrix H := by
  obtain ⟨h00, h01, h10, h11⟩ := qubitMatrix_sq_entries hH2
  have hmul : (1 + (s : ℂ) • H) * (1 + (s : ℂ) • H) =
      (1 + (s : ℂ) ^ 2) • (1 : QubitMatrix) + (2 * (s : ℂ)) • H := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Fin.sum_univ_two, smul_eq_mul]
    · linear_combination ((s : ℂ) ^ 2) * h00
    · linear_combination ((s : ℂ) ^ 2) * h01
    · linear_combination ((s : ℂ) ^ 2) * h10
    · linear_combination ((s : ℂ) ^ 2) * h11
  unfold oneSiteFilter
  rw [localTensor_mul, hmul]
  simp only [Matrix.mul_one]
  rw [localTensor_add, localTensor_smul, localTensor_smul, localTensor_one]
  rfl

theorem oneSiteMatrix_hermitian {H : QubitMatrix} (hH : H.IsHermitian) :
    (oneSiteMatrix H).IsHermitian :=
  localTensor_hermitian hH Matrix.isHermitian_one Matrix.isHermitian_one

theorem oneSiteFilter_hermitian {H : QubitMatrix} (hH : H.IsHermitian) (s : ℝ) :
    (oneSiteFilter H s).IsHermitian := by
  have hL : (1 + (s : ℂ) • H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hH.eq]
    simp [Complex.conj_ofReal]
  unfold oneSiteFilter
  exact localTensor_hermitian hL Matrix.isHermitian_one Matrix.isHermitian_one

/-- The conjugation form of the filtered witness. -/
theorem filteredMatrix_oneSite {W : Witness} {H : QubitMatrix} (hH : H.IsHermitian)
    (s : ℝ) :
    filteredMatrix W (1 + (s : ℂ) • H) 1 1 =
      oneSiteFilter H s * W * oneSiteFilter H s := by
  unfold filteredMatrix
  rw [show (localTensor (1 + (s : ℂ) • H) 1 1)ᴴ = oneSiteFilter H s from
    (oneSiteFilter_hermitian hH s).eq]
  rfl

theorem trace_conj_mul (F W : Witness) :
    Matrix.trace (F * W * F) = Matrix.trace (W * (F * F)) := by
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]

theorem trace_mul_smul_add (W A B : Witness) (c d : ℂ) :
    Matrix.trace (W * (c • A + d • B)) =
      c * Matrix.trace (W * A) + d * Matrix.trace (W * B) := by
  rw [Matrix.mul_add, mul_smul_comm, mul_smul_comm, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul]
  simp [smul_eq_mul]

/-- Trace of the one-site filtered witness. -/
theorem trace_oneSiteFilter (W : Witness) {H : QubitMatrix} (hH2 : H * H = 1) (s : ℝ) :
    Matrix.trace (oneSiteFilter H s * W * oneSiteFilter H s) =
      (1 + (s : ℂ) ^ 2) * Matrix.trace W +
        (2 * (s : ℂ)) * Matrix.trace (oneSiteMatrix H * W) := by
  rw [trace_conj_mul, oneSiteFilter_sq hH2, trace_mul_smul_add, Matrix.mul_one,
    Matrix.trace_mul_comm W (oneSiteMatrix H)]

/-- The square of a filtered witness is trace-equivalent to the conjugated square. -/
theorem trace_filter_sq (F W : Witness) :
    Matrix.trace (F * W * F * F * W * F) =
      Matrix.trace ((F * F) * W * (F * F) * W) := by
  rw [show F * W * F * F * W * F = (F * W * F * F) * (W * F) by noncomm_ring]
  rw [Matrix.trace_mul_comm]
  rw [show (W * F) * (F * W * F * F) = W * (F * F) * W * (F * F) by noncomm_ring]
  rw [show W * (F * F) * W * (F * F) = W * ((F * F) * W * (F * F)) by noncomm_ring]
  rw [Matrix.trace_mul_comm]

/-- Expansion of the square of a two-term one-site filter. -/
theorem trace_two_term_sq (W A : Witness) (α β : ℂ) :
    Matrix.trace ((α • (1 : Witness) + β • A) * W *
        (α • (1 : Witness) + β • A) * W) =
      (α * α) * Matrix.trace (W * W) +
        (α * β) * Matrix.trace (W * A * W) +
        (β * α) * Matrix.trace (A * W * W) +
        (β * β) * Matrix.trace (A * W * A * W) := by
  have hstep : (α • (1 : Witness) + β • A) * W =
      α • W + β • (A * W) := by
    rw [Matrix.add_mul, smul_mul_assoc, smul_mul_assoc]
    simp only [Matrix.one_mul]
  rw [hstep]
  have hstep2 : (α • W + β • (A * W)) * (α • (1 : Witness) + β • A) =
      (α * α) • W + (α * β) • (W * A) + (β * α) • (A * W) +
        (β * β) • (A * W * A) := by
    rw [Matrix.add_mul, Matrix.mul_add]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_add, smul_mul_assoc,
      mul_smul_comm, smul_smul]
    module
  rw [hstep2]
  simp only [Matrix.add_mul, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul]

/-- Trace of the square of the one-site filtered witness. -/
theorem traceSq_oneSiteFilter (W : Witness) {H : QubitMatrix} (hH2 : H * H = 1) (s : ℝ) :
    Matrix.trace (oneSiteFilter H s * W * oneSiteFilter H s *
        (oneSiteFilter H s * W * oneSiteFilter H s)) =
      (1 + (s : ℂ) ^ 2) ^ 2 * Matrix.trace (W * W) +
        4 * (s : ℂ) * (1 + (s : ℂ) ^ 2) *
          Matrix.trace (oneSiteMatrix H * (W * W)) +
        4 * (s : ℂ) ^ 2 *
          Matrix.trace (oneSiteMatrix H * W * (oneSiteMatrix H * W)) := by
  rw [show oneSiteFilter H s * W * oneSiteFilter H s *
      (oneSiteFilter H s * W * oneSiteFilter H s) =
      oneSiteFilter H s * W * oneSiteFilter H s * oneSiteFilter H s * W *
        oneSiteFilter H s by noncomm_ring]
  rw [trace_filter_sq, oneSiteFilter_sq hH2]
  rw [trace_two_term_sq]
  have hWQ : Matrix.trace (W * oneSiteMatrix H * W) =
      Matrix.trace (oneSiteMatrix H * (W * W)) := by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
  have hQ : Matrix.trace (oneSiteMatrix H * W * W) =
      Matrix.trace (oneSiteMatrix H * (W * W)) := by
    congr 1
    exact Matrix.mul_assoc (oneSiteMatrix H) W W
  have hR : Matrix.trace (oneSiteMatrix H * W * oneSiteMatrix H * W) =
      Matrix.trace (oneSiteMatrix H * W * (oneSiteMatrix H * W)) := by
    congr 1
    exact Matrix.mul_assoc (oneSiteMatrix H * W) (oneSiteMatrix H) W
  rw [hWQ, hQ, hR]
  ring

/-! ### The Frobenius energy as a trace polynomial -/

/-- The squared Frobenius norm is the real part of the trace of the square. -/
theorem sum_normSq_eq_trace_mul {X : Witness} (hX : X.IsHermitian) :
    (∑ p, ∑ q, Complex.normSq (X p q)) = (Matrix.trace (X * X)).re := by
  rw [Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [← hX.apply q p, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

/-- `matrixEnergy` is the trace polynomial `(Tr W^2 - 2 Tr W + 8) / 8`. -/
theorem matrixEnergy_eq_trace {W : Witness} (hW : W.IsHermitian) :
    matrixEnergy W = ((Matrix.trace (W * W)).re - 2 * (Matrix.trace W).re + 8) / 8 := by
  have hX : (W - 1).IsHermitian := hW.sub Matrix.isHermitian_one
  have hsum : (∑ p, ∑ q, Complex.normSq ((W - 1) p q)) =
      (Matrix.trace ((W - 1) * (W - 1))).re := sum_normSq_eq_trace_mul hX
  have hsq : (W - 1) * (W - 1) = W * W - W - W + 1 := by noncomm_ring
  unfold matrixEnergy
  simp only [← Matrix.sub_apply]
  rw [hsum, hsq]
  simp [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_one, Fintype.card_prod,
    Fintype.card_fin, Complex.sub_re, Complex.add_re, Complex.ofReal_re]
  ring

theorem trace_real_smul (r : ℝ) (X : Witness) :
    Matrix.trace (r • X) = (r : ℂ) * Matrix.trace X := by
  rw [Matrix.trace_smul, Complex.real_smul]

theorem real_smul_mul_self (r : ℝ) (X : Witness) :
    (r • X) * (r • X) = (r * r) • (X * X) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

/-- Energy of a trace-normalized Hermitian matrix, as a purity ratio. -/
theorem matrixEnergy_normalizeTrace {X : Witness} (hX : X.IsHermitian)
    (ht : (Matrix.trace X).re ≠ 0) :
    matrixEnergy (normalizeTrace X) =
      8 * (Matrix.trace (X * X)).re / ((Matrix.trace X).re) ^ 2 - 1 := by
  have hsmul : normalizeTrace X = (8 / (Matrix.trace X).re : ℝ) • X := rfl
  rw [hsmul, matrixEnergy_eq_trace (real_smul_hermitian hX _), trace_real_smul,
    real_smul_mul_self, trace_real_smul]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    sub_zero, mul_zero, zero_mul]
  field_simp [ht]
  ring

/-! ### From the maximizer comparison to the cleared ratio inequality -/

/-- The matrix-level ratio inequality at a global maximizer. -/
theorem filter_ratio_ineq {W : Witness} (hW : admissible W)
    (hmax : ∀ V, admissible V → matrixEnergy V ≤ matrixEnergy W)
    {H : QubitMatrix} (hH : H.IsHermitian) (s : ℝ) :
    ((Matrix.trace W).re) ^ 2 *
        (Matrix.trace (oneSiteFilter H s * W * oneSiteFilter H s *
          (oneSiteFilter H s * W * oneSiteFilter H s))).re
      ≤ (Matrix.trace (W * W)).re *
        ((Matrix.trace (oneSiteFilter H s * W * oneSiteFilter H s)).re) ^ 2 := by
  by_cases hz : oneSiteFilter H s * W * oneSiteFilter H s = 0
  · simp [hz]
  · have hHerm : (oneSiteFilter H s * W * oneSiteFilter H s).IsHermitian := by
      rw [← filteredMatrix_oneSite hH s]
      exact filteredMatrix_hermitian hW.1 _ _ _
    have hBP : BlockPositive (oneSiteFilter H s * W * oneSiteFilter H s) := by
      rw [← filteredMatrix_oneSite hH s]
      exact filteredMatrix_blockPositive hW.2.1 _ _ _
    have hne : oneSiteFilter H s * W * oneSiteFilter H s ≠ 0 := hz
    have hadm := normalizeTrace_admissible hHerm hBP hne
    have hcmp := hmax _ hadm
    have htpos : 0 < (Matrix.trace (oneSiteFilter H s * W * oneSiteFilter H s)).re :=
      trace_pos_of_ne_zero hHerm hBP hne
    have htne : (Matrix.trace (oneSiteFilter H s * W * oneSiteFilter H s)).re ≠ 0 :=
      ne_of_gt htpos
    rw [matrixEnergy_normalizeTrace hHerm htne] at hcmp
    have hEW : matrixEnergy W = (Matrix.trace (W * W)).re / 8 - 1 := by
      rw [matrixEnergy_eq_trace hW.1, hW.2.2]
      norm_num
      ring
    rw [hEW] at hcmp
    have hT8 : (Matrix.trace W).re = 8 := by
      rw [hW.2.2]
      norm_num
    rw [hT8]
    have hT2 : 0 < ((Matrix.trace (oneSiteFilter H s * W * oneSiteFilter H s)).re) ^ 2 :=
      sq_pos_of_ne_zero htne
    have hs1 : 8 * (Matrix.trace (oneSiteFilter H s * W * oneSiteFilter H s *
        (oneSiteFilter H s * W * oneSiteFilter H s))).re /
          ((Matrix.trace (oneSiteFilter H s * W * oneSiteFilter H s)).re) ^ 2 ≤
        (Matrix.trace (W * W)).re / 8 := by
      linarith
    have h1 : 8 * (Matrix.trace (oneSiteFilter H s * W * oneSiteFilter H s *
        (oneSiteFilter H s * W * oneSiteFilter H s))).re ≤
        (Matrix.trace (W * W)).re / 8 *
          ((Matrix.trace (oneSiteFilter H s * W * oneSiteFilter H s)).re) ^ 2 := by
      rwa [div_le_iff₀ hT2] at hs1
    nlinarith [h1]

/-- The same comparison written in the trace polynomial of `filter_stationary_trace`. -/
theorem filter_ratio_ineq_polynomial {W : Witness} (hW : admissible W)
    (hmax : ∀ V, admissible V → matrixEnergy V ≤ matrixEnergy W)
    {H : QubitMatrix} (hH : H.IsHermitian) (hH2 : H * H = 1) :
    ∀ s : ℝ,
      ((Matrix.trace W).re) ^ 2 *
          ((1 + s ^ 2) ^ 2 * (Matrix.trace (W * W)).re +
            4 * s * (1 + s ^ 2) *
              (Matrix.trace (oneSiteMatrix H * (W * W))).re +
            4 * s ^ 2 *
              (Matrix.trace (oneSiteMatrix H * W * (oneSiteMatrix H * W))).re)
        ≤ (Matrix.trace (W * W)).re *
          ((1 + s ^ 2) * (Matrix.trace W).re +
            2 * s * (Matrix.trace (oneSiteMatrix H * W)).re) ^ 2 := by
  intro s
  have h := filter_ratio_ineq hW hmax hH s
  have hT : (Matrix.trace (oneSiteFilter H s * W * oneSiteFilter H s)).re =
      (1 + s ^ 2) * (Matrix.trace W).re +
        2 * s * (Matrix.trace (oneSiteMatrix H * W)).re := by
    have h1 : (1 + (s : ℂ) ^ 2) = ((1 + s ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have h2 : (2 * (s : ℂ)) = ((2 * s : ℝ) : ℂ) := by push_cast; ring
    rw [trace_oneSiteFilter W hH2 s, h1, h2]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero, add_zero]
  have hP : (Matrix.trace (oneSiteFilter H s * W * oneSiteFilter H s *
        (oneSiteFilter H s * W * oneSiteFilter H s))).re =
      (1 + s ^ 2) ^ 2 * (Matrix.trace (W * W)).re +
        4 * s * (1 + s ^ 2) *
          (Matrix.trace (oneSiteMatrix H * (W * W))).re +
        4 * s ^ 2 *
          (Matrix.trace (oneSiteMatrix H * W * (oneSiteMatrix H * W))).re := by
    have h1 : (1 + (s : ℂ) ^ 2) ^ 2 = (((1 + s ^ 2) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    have h2 : 4 * (s : ℂ) * (1 + (s : ℂ) ^ 2) = ((4 * s * (1 + s ^ 2) : ℝ) : ℂ) := by
      push_cast; ring
    have h3 : 4 * (s : ℂ) ^ 2 = ((4 * s ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [traceSq_oneSiteFilter W hH2 s, h1, h2, h3]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero, add_zero]
  rw [hT, hP] at h
  exact h

/-- Pauli-axis stationarity: `Tr W * Tr(H W^2) = Tr(W^2) * Tr(H W)`. -/
theorem pauli_filter_stationarity {W : Witness} (hW : admissible W)
    (hmax : ∀ V, admissible V → matrixEnergy V ≤ matrixEnergy W)
    {H : QubitMatrix} (hH : H.IsHermitian) (hH2 : H * H = 1) :
    (Matrix.trace W).re * (Matrix.trace (oneSiteMatrix H * (W * W))).re =
      (Matrix.trace (W * W)).re * (Matrix.trace (oneSiteMatrix H * W)).re := by
  have hpoly := filter_ratio_ineq_polynomial hW hmax hH hH2
  have hT8 : (Matrix.trace W).re = 8 := by
    rw [hW.2.2]
    norm_num
  exact ThreeQubitFullSpace.filter_stationary_trace (T := (Matrix.trace W).re)
    (U := (Matrix.trace (oneSiteMatrix H * W)).re)
    (P := (Matrix.trace (W * W)).re)
    (Q := (Matrix.trace (oneSiteMatrix H * (W * W))).re)
    (R := (Matrix.trace (oneSiteMatrix H * W * (oneSiteMatrix H * W))).re)
    (by rw [hT8]; norm_num) hpoly

#print axioms oneSiteFilter_sq
#print axioms trace_oneSiteFilter
#print axioms traceSq_oneSiteFilter
#print axioms matrixEnergy_eq_trace
#print axioms matrixEnergy_normalizeTrace
#print axioms filter_ratio_ineq
#print axioms filter_ratio_ineq_polynomial
#print axioms pauli_filter_stationarity

end
end ThreeQubitMatrixBridge

