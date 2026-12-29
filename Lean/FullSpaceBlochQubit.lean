import FullSpaceFirstSiteConditional

/-!
# M7-B Bloch qubit realization and first-site coefficient bridge

This file reuses the supervision construction `exists_bloch_qubit` (every real
unit Bloch vector has a complex qubit realization, including the south pole and
the Pauli-Y sign) and merges it with the first-site coefficient vectors
`siteV`/`siteG` of `FullSpaceFirstSiteConditional.lean`.

The unit-norm hypotheses are explicit: normalization of the coefficient vector
is part of the remaining conditional-matrix bridge, not assumed silently.
-/

namespace ThreeQubitPauliCoordinates

open ThreeQubitMatrixBridge Matrix

noncomputable def qubitPauliMoment (q : QubitVector) (i : PauliIndex) : ℝ :=
  (star q ⬝ᵥ (pauli i *ᵥ q)).re

private noncomputable def blochSpinor (r s t : ℝ) : QubitVector :=
  ![(r : ℂ), (s : ℂ) + (t : ℂ) * Complex.I]

private theorem blochSpinor_moments (r s t : ℝ) :
    qubitPauliMoment (blochSpinor r s t) 0 = r ^ 2 + s ^ 2 + t ^ 2 ∧
    qubitPauliMoment (blochSpinor r s t) 1 = 2 * r * s ∧
    qubitPauliMoment (blochSpinor r s t) 2 = 2 * r * t ∧
    qubitPauliMoment (blochSpinor r s t) 3 = r ^ 2 - s ^ 2 - t ^ 2 := by
  have py : pauli 2 = !![0, -Complex.I; Complex.I, 0] := rfl
  have pz : pauli 3 = !![1, 0; 0, -1] := rfl
  simp only [qubitPauliMoment, py, pz]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [blochSpinor, pauli, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im] <;> ring

/-- Every real point of the unit Bloch sphere is represented by a normalized
qubit, with Pauli moments in the convention used for witness coefficients. -/
theorem exists_bloch_qubit (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ∃ q : QubitVector,
      qubitPauliMoment q 0 = 1 ∧ qubitPauliMoment q 1 = x ∧
      qubitPauliMoment q 2 = y ∧ qubitPauliMoment q 3 = z := by
  have hz : -1 ≤ z := by nlinarith [sq_nonneg x, sq_nonneg y]
  by_cases hSouth : z = -1
  · have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    obtain ⟨h0, h1, h2, h3⟩ := blochSpinor_moments 0 1 0
    refine ⟨blochSpinor 0 1 0, ?_, ?_, ?_, ?_⟩
    · norm_num at h0; exact h0
    · rw [h1, hx]; ring
    · rw [h2, hy]; ring
    · rw [h3, hSouth]; ring
  · have hzpos : 0 < 1 + z := by
      have : -1 < z := lt_of_le_of_ne hz (Ne.symm hSouth)
      linarith
    let r := Real.sqrt ((1 + z) / 2)
    let s := x / (2 * r)
    let t := y / (2 * r)
    have hr : r ^ 2 = (1 + z) / 2 := Real.sq_sqrt (by positivity)
    have hrpos : 0 < r := Real.sqrt_pos.2 (by positivity)
    have hden : (2 * r) ^ 2 = 2 * (1 + z) := by nlinarith only [hr]
    have htail : s ^ 2 + t ^ 2 = (1 - z) / 2 := by
      dsimp [s, t]
      rw [div_pow, div_pow, ← add_div, hden]
      apply (div_eq_iff (by positivity : (2 * (1 + z) : ℝ) ≠ 0)).2
      nlinarith only [h]
    obtain ⟨h0, h1, h2, h3⟩ := blochSpinor_moments r s t
    refine ⟨blochSpinor r s t, ?_, ?_, ?_, ?_⟩
    · linarith only [h0, hr, htail]
    · rw [h1]
      exact mul_div_cancel₀ x (by positivity : (2 * r : ℝ) ≠ 0)
    · rw [h2]
      exact mul_div_cancel₀ y (by positivity : (2 * r : ℝ) ≠ 0)
    · linarith only [h3, hr, htail]

/-- Vector form: every real unit three-vector has a qubit realization. -/
theorem exists_bloch_qubit_of_unit (v : Fin 3 → ℝ)
    (hv : (∑ i : Fin 3, v i ^ 2) = 1) :
    ∃ q : QubitVector,
      qubitPauliMoment q 0 = 1 ∧ qubitPauliMoment q 1 = v 0 ∧
      qubitPauliMoment q 2 = v 1 ∧ qubitPauliMoment q 3 = v 2 := by
  have h : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    simpa [Fin.sum_univ_three] using hv
  exact exists_bloch_qubit (v 0) (v 1) (v 2) h

/-- First-site vector `siteV` realized by a qubit, with explicit unit norm. -/
theorem siteV_bloch_qubit (W : Witness)
    (hv : (∑ i : Fin 3, (siteV W i) ^ 2) = 1) :
    ∃ q : QubitVector,
      qubitPauliMoment q 0 = 1 ∧ qubitPauliMoment q 1 = siteV W 0 ∧
      qubitPauliMoment q 2 = siteV W 1 ∧ qubitPauliMoment q 3 = siteV W 2 :=
  exists_bloch_qubit_of_unit (siteV W) hv

/-- Second-site constant vector `siteG` realized by a qubit, with explicit unit norm. -/
theorem siteG_bloch_qubit (W : Witness)
    (hv : (∑ j : Fin 3, (siteG W j) ^ 2) = 1) :
    ∃ q : QubitVector,
      qubitPauliMoment q 0 = 1 ∧ qubitPauliMoment q 1 = siteG W 0 ∧
      qubitPauliMoment q 2 = siteG W 1 ∧ qubitPauliMoment q 3 = siteG W 2 :=
  exists_bloch_qubit_of_unit (siteG W) hv

end ThreeQubitPauliCoordinates

#print axioms ThreeQubitPauliCoordinates.exists_bloch_qubit
#print axioms ThreeQubitPauliCoordinates.exists_bloch_qubit_of_unit
#print axioms ThreeQubitPauliCoordinates.siteV_bloch_qubit
#print axioms ThreeQubitPauliCoordinates.siteG_bloch_qubit
