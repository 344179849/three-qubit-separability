import Mathlib.Analysis.Matrix
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
A finite product-vector frame for complex three-qubit witnesses.
The six local probes are unnormalised Pauli eigenvectors. Their projectors
sum to 5 I. The dual frame reconstructs arbitrary complex matrix entries.
-/

namespace ThreeQubitMatrixBridge

noncomputable section
open scoped BigOperators
open Matrix

abbrev ProductIndex := Fin 2 × Fin 2 × Fin 2
abbrev ProbeIndex := Fin 6 × Fin 6 × Fin 6
abbrev QubitVector := Fin 2 → ℂ
abbrev Witness := Matrix ProductIndex ProductIndex ℂ

def productVector (x y z : QubitVector) (p : ProductIndex) : ℂ :=
  x p.1 * y p.2.1 * z p.2.2

def complexForm (W : Witness) (v : ProductIndex → ℂ) : ℂ :=
  star v ⬝ᵥ (W *ᵥ v)

def quadraticForm (W : Witness) (x y z : QubitVector) : ℝ :=
  (complexForm W (productVector x y z)).re

def BlockPositive (W : Witness) : Prop :=
  ∀ x y z, 0 ≤ quadraticForm W x y z

theorem complexForm_eq_real {W : Witness} (hW : W.IsHermitian)
    (v : ProductIndex → ℂ) :
    ((complexForm W v).re : ℂ) = complexForm W v := by
  apply Complex.conj_eq_iff_re.mp
  change star (star v ⬝ᵥ (W *ᵥ v)) = star v ⬝ᵥ (W *ᵥ v)
  rw [← star_dotProduct, star_mulVec, hW.eq, ← dotProduct_mulVec]

def probe (s : Fin 6) : QubitVector :=
  ![![1, 0], ![0, 1], ![1, 1], ![1, -1], ![1, Complex.I], ![1, -Complex.I]] s

def dual (i j : Fin 2) (s : Fin 6) : ℂ :=
  if i = 0 then
    if j = 0 then ![1, 0, 0, 0, 0, 0] s
    else ![0, 0, 1/4, -1/4, -Complex.I/4, Complex.I/4] s
  else
    if j = 0 then ![0, 0, 1/4, -1/4, Complex.I/4, -Complex.I/4] s
    else ![0, 1, 0, 0, 0, 0] s

theorem probe_sum (i j : Fin 2) :
    ∑ s, star (probe s i) * probe s j = if i = j then 5 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [probe, Fin.sum_univ_succ, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

theorem dual_reconstruct (i j a b : Fin 2) :
    ∑ s, dual i j s * (star (probe s a) * probe s b) =
      if a = i ∧ b = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [dual, probe, Fin.sum_univ_succ, Complex.ext_iff,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]

theorem dual_norm_le (i j : Fin 2) (s : Fin 6) : ‖dual i j s‖ ≤ 1 := by
  fin_cases i <;> fin_cases j <;> fin_cases s <;>
    norm_num [dual, norm_div, norm_neg, Complex.norm_I]

def probeVector (s : ProbeIndex) : ProductIndex → ℂ :=
  productVector (probe s.1) (probe s.2.1) (probe s.2.2)

def productDual (p q : ProductIndex) (s : ProbeIndex) : ℂ :=
  dual p.1 q.1 s.1 * dual p.2.1 q.2.1 s.2.1 * dual p.2.2 q.2.2 s.2.2

theorem sum_triple_product {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → ℂ) (g : β → ℂ) (h : γ → ℂ) :
    ∑ s : α × β × γ, f s.1 * g s.2.1 * h s.2.2 =
      (∑ s, f s) * (∑ s, g s) * (∑ s, h s) := by
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

theorem product_probe_sum (p q : ProductIndex) :
    ∑ s, star (probeVector s p) * probeVector s q =
      if p = q then 125 else 0 := by
  have hterm (s : ProbeIndex) :
      star (probeVector s p) * probeVector s q =
        (star (probe s.1 p.1) * probe s.1 q.1) *
        (star (probe s.2.1 p.2.1) * probe s.2.1 q.2.1) *
        (star (probe s.2.2 p.2.2) * probe s.2.2 q.2.2) := by
    simp only [probeVector, productVector, StarMul.star_mul]
    ring
  simp_rw [hterm]
  rw [sum_triple_product (fun s => star (probe s p.1) * probe s q.1)
    (fun s => star (probe s p.2.1) * probe s q.2.1)
    (fun s => star (probe s p.2.2) * probe s q.2.2), probe_sum, probe_sum, probe_sum]
  rcases p with ⟨p, r, t⟩
  rcases q with ⟨q, s, u⟩
  by_cases h₁ : p = q <;> by_cases h₂ : r = s <;> by_cases h₃ : t = u <;>
    norm_num [h₁, h₂, h₃]

theorem product_dual_reconstruct (p q a b : ProductIndex) :
    ∑ s, productDual p q s * (star (probeVector s a) * probeVector s b) =
      if a = p ∧ b = q then 1 else 0 := by
  have hterm (s : ProbeIndex) :
      productDual p q s * (star (probeVector s a) * probeVector s b) =
        (dual p.1 q.1 s.1 * (star (probe s.1 a.1) * probe s.1 b.1)) *
        (dual p.2.1 q.2.1 s.2.1 * (star (probe s.2.1 a.2.1) * probe s.2.1 b.2.1)) *
        (dual p.2.2 q.2.2 s.2.2 * (star (probe s.2.2 a.2.2) * probe s.2.2 b.2.2)) := by
    simp only [productDual, probeVector, productVector, StarMul.star_mul]
    ring
  simp_rw [hterm]
  rw [sum_triple_product
    (fun s => dual p.1 q.1 s * (star (probe s a.1) * probe s b.1))
    (fun s => dual p.2.1 q.2.1 s * (star (probe s a.2.1) * probe s b.2.1))
    (fun s => dual p.2.2 q.2.2 s * (star (probe s a.2.2) * probe s b.2.2)),
    dual_reconstruct, dual_reconstruct, dual_reconstruct]
  simp only [ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero]
  split_ifs <;> simp_all [Prod.ext_iff, and_assoc, and_left_comm, and_comm]

theorem productDual_norm_le (p q : ProductIndex) (s : ProbeIndex) :
    ‖productDual p q s‖ ≤ 1 := by
  simp only [productDual, norm_mul]
  exact (mul_le_mul (mul_le_mul (dual_norm_le _ _ _) (dual_norm_le _ _ _)
    (norm_nonneg _) (by norm_num)) (dual_norm_le _ _ _) (norm_nonneg _)
    (by norm_num)).trans_eq (by norm_num)

theorem complexForm_expansion (W : Witness) (v : ProductIndex → ℂ) :
    complexForm W v = ∑ p, ∑ q, W p q * (star (v p) * v q) := by
  simp only [complexForm, dotProduct, mulVec, Finset.mul_sum, Pi.star_apply]
  congr 1
  ext p
  congr 1
  ext q
  ring

theorem probeForm_sum (W : Witness) :
    ∑ s, complexForm W (probeVector s) = 125 * Matrix.trace W := by
  simp_rw [complexForm_expansion]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  simp_rw [product_probe_sum]
  simp [Matrix.trace, mul_ite, Finset.mul_sum, mul_comm]

theorem entry_reconstruction (W : Witness) (p q : ProductIndex) :
    ∑ s, productDual p q s * complexForm W (probeVector s) = W p q := by
  simp_rw [complexForm_expansion, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  have hterm (a b : ProductIndex) (s : ProbeIndex) :
      productDual p q s * (W a b * (star (probeVector s a) * probeVector s b)) =
        W a b * (productDual p q s * (star (probeVector s a) * probeVector s b)) := by ring
  simp_rw [hterm, ← Finset.mul_sum, product_dual_reconstruct]
  simp [mul_ite, ite_and]

theorem entry_norm_le_trace {W : Witness} (hH : W.IsHermitian)
    (hW : BlockPositive W) (p q : ProductIndex) :
    ‖W p q‖ ≤ 125 * (Matrix.trace W).re := by
  have hnonneg (s : ProbeIndex) : 0 ≤ (complexForm W (probeVector s)).re :=
    hW (probe s.1) (probe s.2.1) (probe s.2.2)
  have hnorm (s : ProbeIndex) :
      ‖complexForm W (probeVector s)‖ = (complexForm W (probeVector s)).re := by
    rw [← complexForm_eq_real hH]
    simp [Complex.norm_real, abs_of_nonneg (hnonneg s)]
  rw [← entry_reconstruction W p q]
  calc
    ‖∑ s, productDual p q s * complexForm W (probeVector s)‖
        ≤ ∑ s, ‖productDual p q s * complexForm W (probeVector s)‖ := norm_sum_le _ _
    _ ≤ ∑ s, (complexForm W (probeVector s)).re := by
      apply Finset.sum_le_sum
      intro s _
      rw [norm_mul, hnorm]
      exact mul_le_of_le_one_left (hnonneg s) (productDual_norm_le p q s)
    _ = 125 * (Matrix.trace W).re := by
      have h := congrArg Complex.re (probeForm_sum W)
      simpa using h

theorem trace_eq_real {W : Witness} (hW : W.IsHermitian) :
    ((Matrix.trace W).re : ℂ) = Matrix.trace W := by
  apply Complex.conj_eq_iff_re.mp
  change star (Matrix.trace W) = Matrix.trace W
  rw [← Matrix.trace_conjTranspose, hW.eq]

theorem trace_nonneg {W : Witness} (hH : W.IsHermitian) (hW : BlockPositive W) :
    0 ≤ (Matrix.trace W).re := by
  have h := (norm_nonneg (W (0, 0, 0) (0, 0, 0))).trans
    (entry_norm_le_trace hH hW (0, 0, 0) (0, 0, 0))
  linarith

theorem eq_zero_of_trace_zero {W : Witness} (hH : W.IsHermitian)
    (hW : BlockPositive W) (ht : (Matrix.trace W).re = 0) : W = 0 := by
  ext p q
  have h := entry_norm_le_trace hH hW p q
  rw [ht, mul_zero] at h
  exact norm_le_zero_iff.mp h

theorem trace_pos_of_ne_zero {W : Witness} (hH : W.IsHermitian)
    (hW : BlockPositive W) (hne : W ≠ 0) : 0 < (Matrix.trace W).re := by
  apply lt_of_le_of_ne (trace_nonneg hH hW)
  intro h
  exact hne (eq_zero_of_trace_zero hH hW h.symm)

end
end ThreeQubitMatrixBridge
