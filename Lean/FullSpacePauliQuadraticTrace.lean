import FullSpacePauliCoordinates

/-!
# M4b: summed first-site anticommutator and quadratic trace

This file builds on `FullSpacePauliCoordinates` without modifying it.  It first
sums the per-basis anticommutator `oneSite_anticomm_tensor`, then aims at the
quadratic trace identity

`Tr(H_j W²) = 16 ∑_{ν,λ} t_{0νλ} t_{jνλ}`,  `H_j = σ_j ⊗ I ⊗ I`, `j ≠ 0`.

The summed anticommutator is kept in the zero-supported form (an `if` on the
first Pauli index); the trace step will collapse it with `Tr(Σ_r W) = 8 t_r`.
-/

namespace ThreeQubitPauliCoordinates

open scoped BigOperators
open ThreeQubitMatrixBridge

/-- Summed first-site anticommutator, with the zero-supported first index kept
as an `if`. -/
theorem oneSite_anticomm_sum (W : Witness) (j : PauliIndex) (hj : j ≠ 0) :
    oneSiteMatrix (pauli j) * W + W * oneSiteMatrix (pauli j) =
      ∑ r : PauliMultiIndex, pauliCoeff W r •
        (if r.1 = 0 then (2 : ℂ) • pauliTensor (j, r.2.1, r.2.2)
          else if r.1 = j then (2 : ℂ) • pauliTensor (0, r.2.1, r.2.2) else 0) := by
  conv_lhs => rw [← pauli_reconstruction W]
  rw [Finset.mul_sum, Finset.sum_mul]
  simp only [mul_smul_comm, smul_mul_assoc]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [← smul_add, oneSite_anticomm_tensor j r.1 r.2.1 r.2.2 hj]

/-- Trace of one summed anticommutator term. -/
theorem trace_oneSite_anticomm_term (W : Witness) (j : PauliIndex) (r : PauliMultiIndex)
    (hj : j ≠ 0) :
    Matrix.trace ((if r.1 = 0 then (2 : ℂ) • pauliTensor (j, r.2.1, r.2.2)
        else if r.1 = j then (2 : ℂ) • pauliTensor (0, r.2.1, r.2.2) else 0) * W) =
      (if r.1 = 0 then 16 * pauliCoeff W (j, r.2.1, r.2.2)
        else if r.1 = j then 16 * pauliCoeff W (0, r.2.1, r.2.2) else 0) := by
  by_cases h0 : r.1 = 0
  · simp only [h0, if_true, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    unfold pauliCoeff
    ring
  · by_cases hjμ : r.1 = j
    · simp only [h0, hjμ, hj, if_false, if_true, smul_mul_assoc, Matrix.trace_smul,
        smul_eq_mul]
      unfold pauliCoeff
      ring
    · simp [h0, hjμ]

/-- Quadratic trace in the if-supported sum form. -/
theorem trace_oneSiteMatrix_mul_sq_if (W : Witness) (j : PauliIndex) (hj : j ≠ 0) :
    2 * Matrix.trace (oneSiteMatrix (pauli j) * W * W) =
      ∑ r : PauliMultiIndex, pauliCoeff W r *
        (if r.1 = 0 then 16 * pauliCoeff W (j, r.2.1, r.2.2)
          else if r.1 = j then 16 * pauliCoeff W (0, r.2.1, r.2.2) else 0) := by
  have hcyc : 2 * Matrix.trace (oneSiteMatrix (pauli j) * W * W) =
      Matrix.trace ((oneSiteMatrix (pauli j) * W + W * oneSiteMatrix (pauli j)) * W) := by
    rw [Matrix.add_mul, Matrix.trace_add]
    have h1 : Matrix.trace (W * oneSiteMatrix (pauli j) * W) =
        Matrix.trace (oneSiteMatrix (pauli j) * W * W) := by
      rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
      rw [← Matrix.mul_assoc]
    rw [h1]
    ring
  rw [oneSite_anticomm_sum W j hj, Finset.sum_mul] at hcyc
  simp only [smul_mul_assoc, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul] at hcyc
  rw [hcyc]
  apply Finset.sum_congr rfl
  intro r _
  rw [trace_oneSite_anticomm_term W j r hj]

/-- Compact quadratic trace identity. -/
theorem trace_oneSiteMatrix_mul_sq (W : Witness) (j : PauliIndex) (hj : j ≠ 0) :
    Matrix.trace (oneSiteMatrix (pauli j) * W * W) =
      16 * ∑ ν : Fin 4, ∑ l : Fin 4,
        pauliCoeff W (0, ν, l) * pauliCoeff W (j, ν, l) := by
  let s (a b : Fin 4) : ℂ :=
    ∑ ν : Fin 4, ∑ l : Fin 4, pauliCoeff W (a, ν, l) * pauliCoeff W (b, ν, l)
  have hsum (a b : Fin 4) :
      (∑ ν : Fin 4, ∑ l : Fin 4, pauliCoeff W (a, ν, l) * (16 * pauliCoeff W (b, ν, l))) =
        16 * s a b := by
    unfold s
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ν _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hswap : s j 0 = s 0 j := by simp [s, mul_comm]
  have h := trace_oneSiteMatrix_mul_sq_if W j hj
  simp only [PauliMultiIndex, Fintype.sum_prod_type] at h
  have htwice : 2 * Matrix.trace (oneSiteMatrix (pauli j) * W * W) = 2 * (16 * s 0 j) := calc
    _ = _ := h
    _ = ∑ μ : Fin 4,
        ((if μ = 0 then 16 * s 0 j else 0) + (if μ = j then 16 * s 0 j else 0)) := by
      apply Finset.sum_congr rfl
      intro μ _
      by_cases h0 : μ = 0
      · subst μ
        simp [Ne.symm hj, hsum]
      · by_cases hm : μ = j
        · subst μ
          simp [hj, hsum, hswap]
        · simp [h0, hm]
    _ = _ := by simp [Finset.sum_add_distrib, two_mul]
  change _ = 16 * s 0 j
  linear_combination htwice / 2

/-- Every Pauli matrix squares to the identity. -/
theorem pauli_sq (j : PauliIndex) : pauli j * pauli j = (1 : QubitMatrix) := by
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Complex.ext_iff] <;> ring

/-- First-site coordinate stationarity on an admissible global maximizer. -/
theorem first_site_stationarity (W : Witness) (hW : admissible W)
    (hmax : ∀ V, admissible V → matrixEnergy V ≤ matrixEnergy W)
    (j : PauliIndex) (hj : j ≠ 0) :
    2 * ∑ ν : Fin 4, ∑ l : Fin 4, (if (ν, l) = (0, 0) then 0 else
      (pauliCoeff W (j, ν, l)).re * (pauliCoeff W (0, ν, l)).re) =
      (matrixEnergy W - 1) * (pauliCoeff W (j, 0, 0)).re := by
  let f (ν l : Fin 4) := (pauliCoeff W (0, ν, l)).re * (pauliCoeff W (j, ν, l)).re
  have hT : (Matrix.trace W).re = 8 := by rw [hW.2.2]; norm_num
  have hE := matrixEnergy_eq_trace hW.1
  rw [hT] at hE
  have hP : (Matrix.trace (W * W)).re = 8 * (matrixEnergy W + 1) := by linarith only [hE]
  have hU := congrArg Complex.re (trace_oneSiteMatrix_mul W j)
  simp [Complex.mul_re] at hU
  have hQ := congrArg Complex.re (trace_oneSiteMatrix_mul_sq W j hj)
  simp [Complex.mul_re, Complex.re_sum, pauliCoeff_im_eq_zero hW.1] at hQ
  change _ = 16 * (∑ ν : Fin 4, ∑ l : Fin 4, f ν l) at hQ
  have hstat := pauli_filter_stationarity hW hmax (pauli_hermitian j) (pauli_sq j)
  rw [← mul_assoc, hT, hQ, hP, hU] at hstat
  have h0 : f 0 0 = (pauliCoeff W (j, 0, 0)).re := by
    change (pauliCoeff W (0 : PauliMultiIndex)).re * _ = _
    rw [pauliCoeff_zero_re hW, one_mul]
  have hmass : (∑ ν : Fin 4, ∑ l : Fin 4,
       if (ν, l) = (0, 0) then f 0 0 else 0) = f 0 0 := by
    have heq (ν l : Fin 4) : (if (ν, l) = (0, 0) then f 0 0 else 0) =
        if ν = 0 then (if l = 0 then f 0 0 else 0) else 0 := by
      by_cases hv : ν = 0 <;> simp [Prod.mk.injEq, hv]
    simp_rw [heq]
    simp
  have hsplit : (∑ ν : Fin 4, ∑ l : Fin 4, f ν l) =
       f 0 0 + ∑ ν : Fin 4, ∑ l : Fin 4, (if (ν, l) = (0, 0) then 0 else f ν l) := by
    calc
      _ = ∑ ν : Fin 4, ∑ l : Fin 4,
          ((if (ν, l) = (0, 0) then f 0 0 else 0) +
            (if (ν, l) = (0, 0) then 0 else f ν l)) := by
        apply Finset.sum_congr rfl
        intro ν _
        apply Finset.sum_congr rfl
        intro l _
        by_cases h : (ν, l) = (0, 0)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          simp
        · simp only [if_neg h, zero_add]
      _ = _ := by simp only [Finset.sum_add_distrib, hmass]
  rw [hsplit, h0] at hstat
  have hgoal : 2 * (∑ ν : Fin 4, ∑ l : Fin 4, if (ν, l) = (0, 0) then 0 else f ν l) =
      (matrixEnergy W - 1) * (pauliCoeff W (j, 0, 0)).re := by
    linear_combination hstat / 64
  simpa [f, mul_comm] using hgoal

end ThreeQubitPauliCoordinates

#print axioms ThreeQubitPauliCoordinates.oneSite_anticomm_sum
#print axioms ThreeQubitPauliCoordinates.trace_oneSite_anticomm_term
#print axioms ThreeQubitPauliCoordinates.trace_oneSiteMatrix_mul_sq_if
#print axioms ThreeQubitPauliCoordinates.trace_oneSiteMatrix_mul_sq
#print axioms ThreeQubitPauliCoordinates.pauli_sq
#print axioms ThreeQubitPauliCoordinates.first_site_stationarity

