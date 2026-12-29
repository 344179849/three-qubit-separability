import FullSpaceMatrixBridge

/-!
Positive-trace normalization of complex block-positive witnesses and
feasibility of invertible local filters at a global energy maximizer.
-/

namespace ThreeQubitMatrixBridge

noncomputable section
open scoped BigOperators
open Matrix

def normalizeTrace (W : Witness) : Witness := (8 / (Matrix.trace W).re : ℝ) • W

theorem quadraticForm_real_smul (r : ℝ) (W : Witness) (x y z : QubitVector) :
    quadraticForm (r • W) x y z = r * quadraticForm W x y z := by
  simp [quadraticForm, complexForm, Matrix.smul_mulVec_assoc, dotProduct_smul,
    Complex.smul_re]

theorem real_smul_hermitian {W : Witness} (hW : W.IsHermitian) (r : ℝ) :
    (r • W).IsHermitian := by
  simp only [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hW.eq]

theorem normalizeTrace_admissible {W : Witness} (hH : W.IsHermitian)
    (hW : BlockPositive W) (hne : W ≠ 0) : admissible (normalizeTrace W) := by
  have ht := trace_pos_of_ne_zero hH hW hne
  refine ⟨real_smul_hermitian hH _, ?_, ?_⟩
  · intro x y z
    rw [normalizeTrace, quadraticForm_real_smul]
    exact mul_nonneg (div_nonneg (by norm_num) ht.le) (hW x y z)
  · unfold traceNormalized normalizeTrace
    rw [Matrix.trace_smul, ← trace_eq_real hH]
    rw [Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re, div_mul_cancel₀ _ ht.ne']
    norm_num

theorem admissible_ne_zero {W : Witness} (hW : admissible W) : W ≠ 0 := by
  intro h
  have ht := hW.2.2
  simp [traceNormalized, h] at ht

/-- A right inverse of the filter suffices to recover W from its congruence. -/
theorem congruence_ne_zero {W F G : Witness} (hW : W ≠ 0) (hFG : F * G = 1) :
    F.conjTranspose * W * F ≠ 0 := by
  intro hz
  have he : G.conjTranspose * (F.conjTranspose * W * F) * G = W := by
    calc
      G.conjTranspose * (F.conjTranspose * W * F) * G =
          (F * G).conjTranspose * W * (F * G) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = W := by rw [hFG]; simp
  rw [hz] at he
  simp only [mul_zero, zero_mul] at he
  exact hW he.symm

theorem normalized_filter_admissible {W : Witness} (hW : admissible W)
    (L M N : Matrix (Fin 2) (Fin 2) ℂ) {G : Witness}
    (hG : localTensor L M N * G = 1) :
    admissible (normalizeTrace (filteredMatrix W L M N)) := by
  apply normalizeTrace_admissible (filteredMatrix_hermitian hW.1 L M N)
    (filteredMatrix_blockPositive hW.2.1 L M N)
  exact congruence_ne_zero (admissible_ne_zero hW) hG

/-- Three invertible local filters have an explicit inverse local tensor. -/
theorem localTensor_rightInverse {L M N L' M' N' : Matrix (Fin 2) (Fin 2) ℂ}
    (hL : L * L' = 1) (hM : M * M' = 1) (hN : N * N' = 1) :
    localTensor L M N * localTensor L' M' N' = 1 := by
  rw [localTensor_mul, hL, hM, hN, localTensor_one]

/-- Invertible local filters keep the positive-trace normalization admissible. -/
theorem normalized_filter_admissible_of_invertible {W : Witness} (hW : admissible W)
    {L M N L' M' N' : Matrix (Fin 2) (Fin 2) ℂ}
    (hL : L * L' = 1) (hM : M * M' = 1) (hN : N * N' = 1) :
    admissible (normalizeTrace (filteredMatrix W L M N)) :=
  normalized_filter_admissible hW L M N (localTensor_rightInverse hL hM hN)

/-- The local-filter comparison is justified by the global maximizer theorem. -/
theorem max_energy_normalized_filter {W : Witness} (hW : admissible W)
    (hmax : ∀ V, admissible V → matrixEnergy V ≤ matrixEnergy W)
    (L M N : Matrix (Fin 2) (Fin 2) ℂ) {G : Witness}
    (hG : localTensor L M N * G = 1) :
    matrixEnergy (normalizeTrace (filteredMatrix W L M N)) ≤ matrixEnergy W :=
  hmax _ (normalized_filter_admissible hW L M N hG)

/-- The maximizer comparison for an explicitly invertible complex local filter. -/
theorem max_energy_normalized_filter_of_invertible {W : Witness} (hW : admissible W)
    (hmax : ∀ V, admissible V → matrixEnergy V ≤ matrixEnergy W)
    {L M N L' M' N' : Matrix (Fin 2) (Fin 2) ℂ}
    (hL : L * L' = 1) (hM : M * M' = 1) (hN : N * N' = 1) :
    matrixEnergy (normalizeTrace (filteredMatrix W L M N)) ≤ matrixEnergy W :=
  max_energy_normalized_filter hW hmax L M N (localTensor_rightInverse hL hM hN)

#print axioms trace_pos_of_ne_zero
#print axioms normalizeTrace_admissible
#print axioms normalized_filter_admissible
#print axioms localTensor_rightInverse
#print axioms normalized_filter_admissible_of_invertible
#print axioms max_energy_normalized_filter
#print axioms max_energy_normalized_filter_of_invertible

end
end ThreeQubitMatrixBridge
