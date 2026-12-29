import FullSpaceBlochQubit
import FullSpaceTwoQubitAffineNorm

/-!
# M7-B Pauli moments and first-site conditional 16-term form

This file reuses the supervision `quadraticForm_pauli_moments` identity
(64-term real Pauli expansion) and regroups it by the first-site Pauli index,
giving the 16 conditional two-qubit coefficients

`condCoeff W mx j k = ∑ i, Re t_{i,j,k} * mx i`.

The affine-norm interface lives in `FullSpaceTwoQubitAffineNorm`.
-/

namespace ThreeQubitPauliCoordinates

open scoped BigOperators
open Matrix ThreeQubitMatrixBridge

private theorem pauli_moment_is_real (q : QubitVector) (i : PauliIndex) :
    (star q ⬝ᵥ (pauli i *ᵥ q)).im = 0 := by
  have h : star (star q ⬝ᵥ (pauli i *ᵥ q)) = star q ⬝ᵥ (pauli i *ᵥ q) := by
    rw [← star_dotProduct, star_mulVec, (pauli_hermitian i).eq, ← dotProduct_mulVec]
  rw [← Complex.conj_eq_iff_im]
  simpa [Complex.star_def] using h

private theorem product_dotProduct (a b c d e f : QubitVector) :
    star (productVector a b c) ⬝ᵥ productVector d e f =
      (star a ⬝ᵥ d) * (star b ⬝ᵥ e) * (star c ⬝ᵥ f) := by
  unfold dotProduct
  rw [← sum_triple_product]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Pi.star_apply, productVector, StarMul.star_mul]
  ring

/-- The expectation of a three-site Pauli tensor factors into local moments. -/
theorem pauliTensor_product_expectation (r : PauliMultiIndex) (x y z : QubitVector) :
    quadraticForm (pauliTensor r) x y z =
      qubitPauliMoment x r.1 * qubitPauliMoment y r.2.1 * qubitPauliMoment z r.2.2 := by
  unfold quadraticForm complexForm pauliTensor qubitPauliMoment
  rw [localTensor_mulVec_product, product_dotProduct]
  simp only [Complex.mul_re, Complex.mul_im, pauli_moment_is_real,
    mul_zero, zero_mul, sub_zero, add_zero]

private theorem complexForm_finset_sum {ι : Type*} (s : Finset ι) (M : ι → Witness)
    (v : ProductIndex → ℂ) :
    complexForm (∑ i in s, M i) v = ∑ i in s, complexForm (M i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [complexForm]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [← ih]
    simp [complexForm, Matrix.add_mulVec, dotProduct_add]

private theorem complexForm_smul (a : ℂ) (W : Witness) (v : ProductIndex → ℂ) :
    complexForm (a • W) v = a * complexForm W v := by
  simp [complexForm, Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]

/-- Exact Pauli coefficient expansion of the real product-state expectation. -/
theorem quadraticForm_pauli_moments (W : Witness) (hW : W.IsHermitian)
    (x y z : QubitVector) :
    quadraticForm W x y z =
      ∑ r : PauliMultiIndex, (pauliCoeff W r).re *
        (qubitPauliMoment x r.1 * qubitPauliMoment y r.2.1 * qubitPauliMoment z r.2.2) := by
  conv_lhs => rw [← pauli_reconstruction W]
  unfold quadraticForm
  simp only [complexForm_finset_sum, complexForm_smul, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Complex.mul_re, pauliCoeff_im_eq_zero hW, zero_mul, sub_zero]
  exact congrArg (fun t => (pauliCoeff W r).re * t) (pauliTensor_product_expectation r x y z)

/-- First-site conditional two-qubit coefficient:
`condCoeff W mx j k = ∑ i, Re t_{i,j,k} * mx i`. -/
noncomputable def condCoeff (W : Witness) (mx : Fin 4 → ℝ) (j k : Fin 4) : ℝ :=
  ∑ i : Fin 4, (pauliCoeff W (i, j, k)).re * mx i


/-- Collect the first-factor moments into the sixteen conditional coefficients. -/
theorem quadraticForm_firstSite_conditional (W : Witness) (hW : W.IsHermitian)
    (z x y : QubitVector) :
    quadraticForm W z x y =
      ∑ j : Fin 4, ∑ k : Fin 4, condCoeff W (qubitPauliMoment z) j k *
        (qubitPauliMoment x j * qubitPauliMoment y k) := by
  rw [quadraticForm_pauli_moments W hW z x y]
  simp only [PauliMultiIndex, Fintype.sum_prod_type, condCoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem pair_pauli_moments_affine (B : Fin 4 → Fin 4 → ℝ)
    (x y : Fin 4 → ℝ) (hx : x 0 = 1) (hy : y 0 = 1) :
    (∑ j : Fin 4, ∑ k : Fin 4, B j k * (x j * y k)) =
      B 0 0 + (∑ j : Fin 3, B j.succ 0 * x j.succ) +
        ∑ k : Fin 3, (B 0 k.succ + ∑ j : Fin 3, B j.succ k.succ * x j.succ) * y k.succ := by
  rw [Finset.sum_comm]
  have hinner (k : Fin 4) :
      (∑ j : Fin 4, B j k * (x j * y k)) =
        (B 0 k + ∑ j : Fin 3, B j.succ k * x j.succ) * y k := by
    rw [Fin.sum_univ_succ, hx, one_mul, add_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hinner]
  rw [Fin.sum_univ_succ, hy, mul_one]

/-- A genuine three-qubit block-positive witness supplies the nonnegative
two-qubit conditional form and hence its nonconstant-coefficient bound. -/
theorem firstSite_conditional_norm_of_blockPositive (W : Witness)
    (hH : W.IsHermitian) (hW : BlockPositive W) (z : QubitVector) :
    let B := condCoeff W (qubitPauliMoment z)
    (∑ i : Fin 3, ∑ k : Fin 3, (B k.succ i.succ)^2) +
      (∑ k : Fin 3, (B k.succ 0)^2) + (∑ i : Fin 3, (B 0 i.succ)^2) ≤ 3 * (B 0 0)^2 := by
  let B := condCoeff W (qubitPauliMoment z)
  apply ThreeQubitFullSpace.twoQubit_norm_of_real_block_nonnegative
    (fun k => B k.succ 0) (fun i => B 0 i.succ) (fun i k => B k.succ i.succ) (B 0 0)
  intro u v hu hv
  have hu' : (u 0)^2 + (u 1)^2 + (u 2)^2 = 1 := by
    simpa only [Fin.sum_univ_three] using hu
  have hv' : (v 0)^2 + (v 1)^2 + (v 2)^2 = 1 := by
    simpa only [Fin.sum_univ_three] using hv
  obtain ⟨x, hx0, hx1, hx2, hx3⟩ := exists_bloch_qubit (u 0) (u 1) (u 2) hu'
  obtain ⟨y, hy0, hy1, hy2, hy3⟩ := exists_bloch_qubit (v 0) (v 1) (v 2) hv'
  have hx (i : Fin 3) : qubitPauliMoment x i.succ = u i := by
    fin_cases i
    · exact hx1
    · exact hx2
    · exact hx3
  have hy (i : Fin 3) : qubitPauliMoment y i.succ = v i := by
    fin_cases i
    · exact hy1
    · exact hy2
    · exact hy3
  have h := hW z x y
  rw [quadraticForm_firstSite_conditional W hH z x y] at h
  change 0 ≤ ∑ j : Fin 4, ∑ k : Fin 4, B j k *
    (qubitPauliMoment x j * qubitPauliMoment y k) at h
  rw [pair_pauli_moments_affine B _ _ hx0 hy0] at h
  simpa only [hx, hy] using h

/-- The identity conditional coefficient: `c = 1 + v·z`. -/
theorem condCoeff_zero_zero (W : Witness) (hW : admissible W) (mx : Fin 4 → ℝ)
    (h0 : mx 0 = 1) :
    condCoeff W mx 0 0 = 1 + ∑ i : Fin 3, siteV W i * mx i.succ := by
  unfold condCoeff
  rw [Fin.sum_univ_succ, h0, mul_one]
  have h000 : (pauliCoeff W (0, 0, 0)).re = 1 := by
    simpa using pauliCoeff_zero_re hW
  rw [h000]
  simp [siteV]

/-- The first non-identity family: `B 0 (k+1) = g_k + (D z)_k`. -/
theorem condCoeff_zero_succ (W : Witness) (mx : Fin 4 → ℝ) (h0 : mx 0 = 1)
    (k : Fin 3) :
    condCoeff W mx 0 k.succ =
      (pauliCoeff W (0, 0, k.succ)).re +
        ∑ i : Fin 3, (pauliCoeff W (Fin.succ i, 0, k.succ)).re * mx i.succ := by
  unfold condCoeff
  rw [Fin.sum_univ_succ, h0, mul_one]

theorem condCoeff_succ_zero (W : Witness) (mx : Fin 4 → ℝ) (h0 : mx 0 = 1)
    (k : Fin 3) :
    condCoeff W mx k.succ 0 =
      (pauliCoeff W (0, k.succ, 0)).re +
        ∑ i : Fin 3, (pauliCoeff W (Fin.succ i, k.succ, 0)).re * mx i.succ := by
  unfold condCoeff
  rw [Fin.sum_univ_succ, h0, mul_one]

theorem condCoeff_succ_succ (W : Witness) (mx : Fin 4 → ℝ) (h0 : mx 0 = 1)
    (k i : Fin 3) :
    condCoeff W mx k.succ i.succ =
      (pauliCoeff W (0, k.succ, i.succ)).re +
        ∑ l : Fin 3, (pauliCoeff W (Fin.succ l, k.succ, i.succ)).re * mx l.succ := by
  unfold condCoeff
  rw [Fin.sum_univ_succ, h0, mul_one]

end ThreeQubitPauliCoordinates

#print axioms ThreeQubitPauliCoordinates.quadraticForm_pauli_moments
#print axioms ThreeQubitPauliCoordinates.quadraticForm_firstSite_conditional
#print axioms ThreeQubitPauliCoordinates.firstSite_conditional_norm_of_blockPositive
#print axioms ThreeQubitPauliCoordinates.condCoeff_zero_zero
#print axioms ThreeQubitPauliCoordinates.condCoeff_zero_succ
#print axioms ThreeQubitPauliCoordinates.condCoeff_succ_zero
#print axioms ThreeQubitPauliCoordinates.condCoeff_succ_succ

