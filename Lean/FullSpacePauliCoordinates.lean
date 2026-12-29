import FullSpacePauliStationarity

/-!
# Pauli-coordinate layer for the three-qubit matrix bridge

This module starts the coordinate layer described in
`verification/fullspace_matrix_to_scalar.md` §1.  It defines the four Pauli
matrices, the 64-element tensor basis, the Pauli coefficients of a witness,
and proves the finite orthogonality and reconstruction identities.

The scalar-limit statements are stated for the existing `admissible`
witnesses and global energy maximizers from `FullSpaceMatrixBridge`.
-/

namespace ThreeQubitPauliCoordinates

open scoped BigOperators
open Matrix
open ThreeQubitMatrixBridge

abbrev PauliIndex := Fin 4
abbrev PauliMultiIndex := Fin 4 × Fin 4 × Fin 4

/-- The Pauli matrices `I, X, Y, Z`. -/
def pauli : PauliIndex → QubitMatrix :=
  ![!![1, 0; 0, 1], !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0],
    !![1, 0; 0, -1]]

/-- The threefold tensor basis `σ_i ⊗ σ_j ⊗ σ_k`. -/
def pauliTensor (r : PauliMultiIndex) : Witness :=
  localTensor (pauli r.1) (pauli r.2.1) (pauli r.2.2)

/-- The Pauli coefficient `t_r = Tr(Σ_r W) / 8`. -/
noncomputable def pauliCoeff (W : Witness) (r : PauliMultiIndex) : ℂ :=
  (1 / 8 : ℂ) * Matrix.trace (pauliTensor r * W)

theorem pauli_trace_mul (i j : PauliIndex) :
    Matrix.trace (pauli i * pauli j) = (if i = j then (2 : ℂ) else 0) := by
  fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.diag,
      Complex.ext_iff] <;> norm_num

theorem pauli_trace (i : PauliIndex) :
    Matrix.trace (pauli i) = (if i = 0 then (2 : ℂ) else 0) := by
  fin_cases i <;> simp [pauli, Matrix.trace, Matrix.diag] <;> norm_num

/-- The entrywise sum identity `∑_i (σ_i)_{ab}(σ_i)_{cd} = 2 δ_{ad} δ_{bc}`. -/
theorem pauli_entry_sum (a b c d : Fin 2) :
    (∑ i : PauliIndex, pauli i a b * pauli i c d) =
      (if a = d ∧ b = c then (2 : ℂ) else 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [pauli, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

/-- Product of three `2`-or-`0` indicators. -/
theorem ite_two_mul_three (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R] :
    ((if P then (2 : ℂ) else 0) * (if Q then 2 else 0) * (if R then 2 else 0)) =
      (8 : ℂ) * (if P ∧ Q ∧ R then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;>
    simp [hP, hQ, hR] <;> norm_num

/-- Orthogonality of the 64 tensor Pauli matrices. -/
theorem pauliTensor_orthogonality (a b p q : ProductIndex) :
    (∑ r : PauliMultiIndex, pauliTensor r a b * pauliTensor r p q) =
      (8 : ℂ) * (if a = q ∧ b = p then 1 else 0) := by
  have hterm : ∀ r : PauliMultiIndex,
      pauliTensor r a b * pauliTensor r p q =
        (pauli r.1 a.1 b.1 * pauli r.1 p.1 q.1) *
        (pauli r.2.1 a.2.1 b.2.1 * pauli r.2.1 p.2.1 q.2.1) *
        (pauli r.2.2 a.2.2 b.2.2 * pauli r.2.2 p.2.2 q.2.2) := by
    intro r
    simp only [pauliTensor, localTensor]
    ring
  simp_rw [hterm]
  rw [sum_triple_product (fun i => pauli i a.1 b.1 * pauli i p.1 q.1)
    (fun j => pauli j a.2.1 b.2.1 * pauli j p.2.1 q.2.1)
    (fun k => pauli k a.2.2 b.2.2 * pauli k p.2.2 q.2.2)]
  rw [pauli_entry_sum, pauli_entry_sum, pauli_entry_sum]
  rw [ite_two_mul_three]
  congr 1
  have hiff : ((a.1 = q.1 ∧ b.1 = p.1) ∧ (a.2.1 = q.2.1 ∧ b.2.1 = p.2.1) ∧
      a.2.2 = q.2.2 ∧ b.2.2 = p.2.2) ↔ (a = q ∧ b = p) := by
    simp [Prod.ext_iff, and_assoc, and_left_comm, and_comm]
  rw [if_congr hiff rfl rfl]

/-- Swap the order of three finite sums. -/
theorem sum_swap_triple {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    (f : ι → α → β → ℂ) :
    (∑ r, ∑ a, ∑ b, f r a b) = ∑ a, ∑ b, ∑ r, f r a b := by
  calc
    (∑ r, ∑ a, ∑ b, f r a b) = ∑ a, ∑ r, ∑ b, f r a b := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ r, f r a b := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm

/-- Reconstruction from the orthogonality of a finite matrix family. -/
theorem reconstruction_of_orthogonality {ι : Type*} [Fintype ι]
    (P : ι → Witness)
    (hP : ∀ a b p q : ProductIndex,
      (∑ r, P r a b * P r p q) = (8 : ℂ) * (if a = q ∧ b = p then 1 else 0))
    (W : Witness) :
    (∑ r, ((1 / 8 : ℂ) * Matrix.trace (P r * W)) • P r) = W := by
  ext p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have htrace : ∀ r, Matrix.trace (P r * W) =
      ∑ x, ∑ y, P r x y * W y x := by
    intro r
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  simp_rw [htrace]
  have hstep : ∀ r, ((1 / 8 : ℂ) * (∑ x, ∑ y, P r x y * W y x)) * P r p q =
      ∑ x, ∑ y, (1 / 8 : ℂ) * (P r x y * W y x * P r p q) := by
    intro r
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  simp_rw [hstep]
  rw [sum_swap_triple (f := fun r x y =>
    (1 / 8 : ℂ) * (P r x y * W y x * P r p q))]
  have h1 : ∀ x y, (∑ r, (1 / 8 : ℂ) * (P r x y * W y x * P r p q)) =
      W y x * (if x = q ∧ y = p then (1 : ℂ) else 0) := by
    intro x y
    simp_rw [show ∀ r, (1 / 8 : ℂ) * (P r x y * W y x * P r p q) =
        (1 / 8 : ℂ) * (W y x * (P r x y * P r p q)) from fun r => by ring]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hP]
    ring
  simp_rw [h1]
  have h2 : ∀ x, (∑ y, W y x * (if x = q ∧ y = p then (1 : ℂ) else 0)) =
      if x = q then W p q else 0 := by
    intro x
    by_cases hx : x = q
    · subst hx
      rw [Finset.sum_eq_single p]
      · simp
      · intro y _ hy
        simp [hy]
      · intro hp
        simp at hp
    · simp [hx]
  simp_rw [h2]
  rw [Finset.sum_eq_single q]
  · simp
  · intro x _ hx
    simp [hx]
  · intro hq
    simp at hq

theorem pauliMultiIndex_card : Fintype.card PauliMultiIndex = 64 := by
  norm_num [PauliMultiIndex, Fintype.card_prod, Fintype.card_fin]

theorem pauli_hermitian (i : PauliIndex) : (pauli i).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [pauli, Complex.ext_iff]

theorem pauliTensor_hermitian (r : PauliMultiIndex) :
    (pauliTensor r).IsHermitian :=
  localTensor_hermitian (pauli_hermitian r.1) (pauli_hermitian r.2.1)
    (pauli_hermitian r.2.2)

/-- The 64-term Pauli reconstruction of an arbitrary complex witness. -/
theorem pauli_reconstruction (W : Witness) :
    (∑ r : PauliMultiIndex, pauliCoeff W r • pauliTensor r) = W := by
  simpa [pauliCoeff] using
    reconstruction_of_orthogonality pauliTensor pauliTensor_orthogonality W

/-- Trace square as eight times the sum of squared Pauli coefficients. -/
theorem trace_sq_eq_sum_coeff_sq (W : Witness) :
    Matrix.trace (W * W) = 8 * ∑ r : PauliMultiIndex, (pauliCoeff W r) ^ 2 := by
  nth_rewrite 1 [← pauli_reconstruction W]
  rw [Finset.sum_mul]
  have hcoeff : ∀ r, Matrix.trace (pauliTensor r * W) = 8 * pauliCoeff W r := by
    intro r
    unfold pauliCoeff
    ring
  simp_rw [smul_mul_assoc, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  simp_rw [hcoeff]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- Hermitian witnesses have real Pauli coefficients. -/
theorem pauliCoeff_im_eq_zero {W : Witness} (hW : W.IsHermitian) (r : PauliMultiIndex) :
    (pauliCoeff W r).im = 0 := by
  have htr : star (Matrix.trace (pauliTensor r * W)) =
      Matrix.trace (pauliTensor r * W) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      (pauliTensor_hermitian r).eq, hW.eq, Matrix.trace_mul_comm]
  have him : (Matrix.trace (pauliTensor r * W)).im = 0 := by
    rw [← Complex.conj_eq_iff_im]
    simpa [Complex.star_def] using htr
  unfold pauliCoeff
  rw [Complex.mul_im]
  simp [him]

/-- Real trace-square identity for Hermitian witnesses. -/
theorem trace_sq_eq_sum_real_sq {W : Witness} (hW : W.IsHermitian) :
    (Matrix.trace (W * W)).re = 8 * ∑ r : PauliMultiIndex, ((pauliCoeff W r).re) ^ 2 := by
  rw [trace_sq_eq_sum_coeff_sq]
  have hsum : (∑ r : PauliMultiIndex, (pauliCoeff W r) ^ 2).re =
      ∑ r : PauliMultiIndex, ((pauliCoeff W r).re) ^ 2 := by
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [pow_two, Complex.mul_re, pauliCoeff_im_eq_zero hW r]
    ring
  rw [show (8 * (∑ r : PauliMultiIndex, (pauliCoeff W r) ^ 2) : ℂ).re =
      8 * (∑ r : PauliMultiIndex, (pauliCoeff W r) ^ 2).re by
    simp [Complex.mul_re]]
  rw [hsum]

/-- Number of non-identity tensor factors in a Pauli multi-index. -/
def supportSize (r : PauliMultiIndex) : ℕ :=
  (if r.1 = 0 then 0 else 1) + (if r.2.1 = 0 then 0 else 1) +
    (if r.2.2 = 0 then 0 else 1)

/-- Sum of squared coefficients over the Pauli indices of a given support size. -/
noncomputable def sectorEnergy (W : Witness) (n : ℕ) : ℝ :=
  ∑ r in Finset.univ.filter (fun r : PauliMultiIndex => supportSize r = n),
    ((pauliCoeff W r).re) ^ 2

noncomputable def oneBodyEnergy (W : Witness) : ℝ := sectorEnergy W 1
noncomputable def twoBodyEnergy (W : Witness) : ℝ := sectorEnergy W 2
noncomputable def threeBodyEnergy (W : Witness) : ℝ := sectorEnergy W 3

theorem pauli_zero : pauli (0 : PauliIndex) = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauli, Matrix.one_apply]

theorem pauliTensor_zero : pauliTensor (0 : PauliMultiIndex) = (1 : Witness) := by
  rw [show (0 : PauliMultiIndex) = (0, 0, 0) from rfl, pauliTensor, pauli_zero]
  simp only [localTensor_one]

/-- For trace-eight witnesses the identity coefficient is one. -/
theorem pauliCoeff_zero_re {W : Witness} (hW : admissible W) :
    (pauliCoeff W 0).re = 1 := by
  unfold pauliCoeff
  rw [pauliTensor_zero, Matrix.one_mul, hW.2.2]
  norm_num

/-- The non-identity coefficients split into the one-, two- and three-body sectors. -/
theorem sum_nonzero_eq_sectors (W : Witness) :
    (∑ r in Finset.univ.filter (fun r : PauliMultiIndex => r ≠ 0),
        ((pauliCoeff W r).re) ^ 2) =
      oneBodyEnergy W + twoBodyEnergy W + threeBodyEnergy W := by
  simp only [oneBodyEnergy, twoBodyEnergy, threeBodyEnergy, sectorEnergy,
    Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rcases r with ⟨a, b, c⟩
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
    simp [supportSize, ha, hb, hc, Prod.ext_iff]

/-- Energy of an admissible witness equals `A + B + C`. -/
theorem matrixEnergy_eq_sectors {W : Witness} (hW : admissible W) :
    matrixEnergy W = oneBodyEnergy W + twoBodyEnergy W + threeBodyEnergy W := by
  have hP := trace_sq_eq_sum_real_sq hW.1
  have hE := matrixEnergy_eq_trace hW.1
  have hT : (Matrix.trace W).re = 8 := by
    rw [hW.2.2]
    norm_num
  have h0 := pauliCoeff_zero_re hW
  have hsplit : (∑ r : PauliMultiIndex, ((pauliCoeff W r).re) ^ 2) =
      1 + ∑ r in Finset.univ.filter (fun r : PauliMultiIndex => r ≠ 0),
        ((pauliCoeff W r).re) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun r : PauliMultiIndex => r = 0)]
    have hsingle : (∑ r in Finset.univ.filter (fun r : PauliMultiIndex => r = 0),
        ((pauliCoeff W r).re) ^ 2) = 1 := by
      rw [Finset.sum_filter, Finset.sum_ite_eq']
      simp [h0]
    rw [hsingle]
  have hEcalc : matrixEnergy W = (∑ r : PauliMultiIndex, ((pauliCoeff W r).re) ^ 2) - 1 := by
    rw [hE, hP, hT]
    ring
  rw [hEcalc, hsplit, sum_nonzero_eq_sectors]
  ring

/-- Trace of a threefold local tensor is the product of the three traces. -/
theorem trace_localTensor (A B C : QubitMatrix) :
    Matrix.trace (localTensor A B C) =
      Matrix.trace A * Matrix.trace B * Matrix.trace C := by
  simp only [Matrix.trace, Matrix.diag, localTensor]
  rw [sum_triple_product (fun a => A a a) (fun b => B b b) (fun c => C c c)]

/-- Linear first-site trace identity: `Tr(σ_j ⊗ I ⊗ I · W) = 8 t_{j00}`. -/
theorem trace_oneSiteMatrix_mul (W : Witness) (j : PauliIndex) :
    Matrix.trace (oneSiteMatrix (pauli j) * W) =
      8 * pauliCoeff W (j, 0, 0) := by
  conv_lhs => rw [← pauli_reconstruction W]
  rw [Finset.mul_sum]
  simp only [Matrix.trace_sum, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
  have hterm : ∀ r : PauliMultiIndex,
      Matrix.trace (oneSiteMatrix (pauli j) * pauliTensor r) =
        (if j = r.1 then (2 : ℂ) else 0) *
          (if r.2.1 = 0 then (2 : ℂ) else 0) *
          (if r.2.2 = 0 then (2 : ℂ) else 0) := by
    intro r
    rw [oneSiteMatrix, pauliTensor, localTensor_mul]
    simp only [Matrix.one_mul]
    rw [trace_localTensor, pauli_trace_mul, pauli_trace, pauli_trace]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (j, 0, 0)]
  · simp
    unfold pauliCoeff
    ring
  · intro r _ hr
    by_cases h1 : j = r.1
    · by_cases h2 : r.2.1 = 0
      · by_cases h3 : r.2.2 = 0
        · exfalso
          apply hr
          rcases r with ⟨a, b, c⟩
          simp only [Prod.mk.injEq] at h1 h2 h3 ⊢
          exact ⟨h1.symm, h2, h3⟩
        · simp [h1, h2, h3]
      · simp [h1, h2]
    · simp [h1]
  · intro h
    simp at h

/-- Pauli anticommutator: for `j ≠ 0`, `{σ_j, σ_μ}` is `2σ_j` at `μ=0`,
`2I` at `μ=j`, and zero otherwise. -/
theorem pauli_anticomm (j μ : PauliIndex) (hj : j ≠ 0) :
    pauli j * pauli μ + pauli μ * pauli j =
      (if μ = 0 then (2 : ℂ) • pauli j
        else if μ = j then (2 : ℂ) • (1 : QubitMatrix) else 0) := by
  ext a b
  fin_cases j <;> fin_cases μ <;> fin_cases a <;> fin_cases b <;>
    simp_all [pauli, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Fin.sum_univ_two] <;> ring

theorem localTensor_zero (B C : QubitMatrix) :
    localTensor (0 : QubitMatrix) B C = 0 := by
  ext i j
  simp [localTensor]

/-- Tensor anticommutator per basis element: for `j ≠ 0`,
`{σ_j⊗I⊗I, Σ_{μνl}}` is `2Σ_{jνl}` at `μ=0`, `2Σ_{0νl}` at `μ=j`,
and zero otherwise. -/
theorem oneSite_anticomm_tensor (j μ ν l : PauliIndex) (hj : j ≠ 0) :
    oneSiteMatrix (pauli j) * pauliTensor (μ, ν, l) +
      pauliTensor (μ, ν, l) * oneSiteMatrix (pauli j) =
      (if μ = 0 then (2 : ℂ) • pauliTensor (j, ν, l)
        else if μ = j then (2 : ℂ) • pauliTensor (0, ν, l) else 0) := by
  unfold oneSiteMatrix pauliTensor
  simp only [localTensor_mul, Matrix.one_mul, Matrix.mul_one]
  rw [← localTensor_add, pauli_anticomm j μ hj]
  by_cases h0 : μ = 0
  · simp [h0, localTensor_smul]
  · by_cases hjμ : μ = j
    · simp [h0, hjμ, hj, pauli_zero, localTensor_smul]
    · simp [h0, hjμ, localTensor_zero]

end ThreeQubitPauliCoordinates

#print axioms ThreeQubitPauliCoordinates.pauli_trace_mul
#print axioms ThreeQubitPauliCoordinates.pauli_trace
#print axioms ThreeQubitPauliCoordinates.pauli_entry_sum
#print axioms ThreeQubitPauliCoordinates.pauliTensor_orthogonality
#print axioms ThreeQubitPauliCoordinates.reconstruction_of_orthogonality
#print axioms ThreeQubitPauliCoordinates.pauliMultiIndex_card
#print axioms ThreeQubitPauliCoordinates.pauli_hermitian
#print axioms ThreeQubitPauliCoordinates.pauliTensor_hermitian
#print axioms ThreeQubitPauliCoordinates.pauli_reconstruction
#print axioms ThreeQubitPauliCoordinates.trace_sq_eq_sum_coeff_sq
#print axioms ThreeQubitPauliCoordinates.pauliCoeff_im_eq_zero
#print axioms ThreeQubitPauliCoordinates.trace_sq_eq_sum_real_sq
#print axioms ThreeQubitPauliCoordinates.pauli_zero
#print axioms ThreeQubitPauliCoordinates.pauliTensor_zero
#print axioms ThreeQubitPauliCoordinates.pauliCoeff_zero_re
#print axioms ThreeQubitPauliCoordinates.sum_nonzero_eq_sectors
#print axioms ThreeQubitPauliCoordinates.matrixEnergy_eq_sectors
#print axioms ThreeQubitPauliCoordinates.trace_localTensor
#print axioms ThreeQubitPauliCoordinates.trace_oneSiteMatrix_mul
#print axioms ThreeQubitPauliCoordinates.pauli_anticomm
#print axioms ThreeQubitPauliCoordinates.localTensor_zero
#print axioms ThreeQubitPauliCoordinates.oneSite_anticomm_tensor
