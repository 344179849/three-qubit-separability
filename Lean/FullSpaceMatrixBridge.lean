import FullSpaceProductFrame

/-!
Complex Hermitian matrix foundation for the three-qubit witness problem.
The feasible set has no assumed energy cutoff. Its boundedness follows
from the finite product-vector frame in FullSpaceProductFrame.
The energy is the squared Frobenius distance from I divided by 8.
-/

namespace ThreeQubitMatrixBridge

noncomputable section
open scoped BigOperators
open Matrix

local instance : NormedAddCommGroup Witness := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Witness := Matrix.normedSpace

def matrixEnergy (W : Witness) : ℝ :=
  (∑ p, ∑ q, Complex.normSq (W p q - (1 : Witness) p q)) / 8

def traceNormalized (W : Witness) : Prop := Matrix.trace W = 8

def admissible (W : Witness) : Prop :=
  W.IsHermitian ∧ BlockPositive W ∧ traceNormalized W

theorem quadraticForm_continuous (x y z : QubitVector) :
    Continuous (fun W : Witness => quadraticForm W x y z) := by
  simp only [quadraticForm, complexForm_expansion]
  fun_prop

theorem continuous_matrixEnergy : Continuous matrixEnergy := by
  unfold matrixEnergy
  fun_prop

theorem matrixEnergy_nonneg (W : Witness) : 0 ≤ matrixEnergy W := by
  unfold matrixEnergy
  apply div_nonneg _ (by norm_num)
  exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => Complex.normSq_nonneg _

theorem isClosed_blockPositive : IsClosed {W : Witness | BlockPositive W} := by
  rw [show {W : Witness | BlockPositive W} =
      ⋂ x, ⋂ y, ⋂ z, {W | 0 ≤ quadraticForm W x y z} by
    ext W
    simp [BlockPositive]]
  refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun z => ?_
  exact isClosed_le continuous_const (quadraticForm_continuous x y z)

theorem isClosed_traceNormalized : IsClosed {W : Witness | traceNormalized W} := by
  unfold traceNormalized
  apply isClosed_eq
  · unfold Matrix.trace
    fun_prop
  · fun_prop

theorem isClosed_hermitian : IsClosed {W : Witness | W.IsHermitian} := by
  change IsClosed {W : Witness | W.conjTranspose = W}
  apply isClosed_eq
  · change Continuous (fun W : Witness => fun i j => star (W j i))
    fun_prop
  · fun_prop

theorem isClosed_admissible : IsClosed {W : Witness | admissible W} := by
  exact isClosed_hermitian.inter (isClosed_blockPositive.inter isClosed_traceNormalized)

theorem identity_blockPositive : BlockPositive (1 : Witness) := by
  intro x y z
  unfold quadraticForm complexForm
  simp only [Matrix.one_mulVec, dotProduct, Complex.re_sum, Pi.star_apply]
  apply Finset.sum_nonneg
  intro p _
  simpa [Complex.mul_re, Complex.normSq_apply, RCLike.star_def] using
    Complex.normSq_nonneg (productVector x y z p)

theorem identity_traceNormalized : traceNormalized (1 : Witness) := by
  norm_num [traceNormalized, Matrix.trace, Fintype.card_prod]

theorem identity_energy_zero : matrixEnergy (1 : Witness) = 0 := by
  simp [matrixEnergy]

theorem identity_admissible : admissible (1 : Witness) :=
  ⟨Matrix.isHermitian_one, identity_blockPositive, identity_traceNormalized⟩

/-- A deliberately loose bound, used only for compactness, not the purity estimate. -/
theorem admissible_norm_le {W : Witness} (hW : admissible W) : ‖W‖ ≤ 1000 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro p
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro q
  have h := entry_norm_le_trace hW.1 hW.2.1 p q
  rw [hW.2.2] at h
  norm_num at h ⊢
  exact h

theorem isBounded_admissible : Bornology.IsBounded {W : Witness | admissible W} := by
  rw [isBounded_iff_forall_norm_le]
  exact ⟨1000, fun _ hW => admissible_norm_le hW⟩

theorem isCompact_admissible : IsCompact {W : Witness | admissible W} :=
  Metric.isCompact_of_isClosed_isBounded isClosed_admissible isBounded_admissible

/-- A global maximum over every trace-eight Hermitian block-positive witness. -/
theorem exists_max_energy :
    ∃ W, admissible W ∧ ∀ V, admissible V → matrixEnergy V ≤ matrixEnergy W := by
  obtain ⟨W, hW, hmax⟩ := isCompact_admissible.exists_isMaxOn
    ⟨1, identity_admissible⟩ continuous_matrixEnergy.continuousOn
  exact ⟨W, hW, fun V hV => hmax hV⟩

/-- Eight times the computational-basis product projector. -/
def cornerWitness : Witness :=
  fun p q => if p = (0, 0, 0) ∧ q = (0, 0, 0) then 8 else 0

theorem cornerWitness_hermitian : cornerWitness.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro p q
  simp [cornerWitness, apply_ite, and_comm]

theorem cornerWitness_form (x y z : QubitVector) :
    quadraticForm cornerWitness x y z =
      8 * Complex.normSq (productVector x y z (0, 0, 0)) := by
  simp [quadraticForm, complexForm_expansion, cornerWitness, mul_ite, ite_and,
    Complex.mul_re, Complex.normSq_apply, RCLike.star_def]

theorem cornerWitness_admissible : admissible cornerWitness := by
  refine ⟨cornerWitness_hermitian, ?_, ?_⟩
  · intro x y z
    rw [cornerWitness_form]
    exact mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
  · simp [traceNormalized, Matrix.trace, cornerWitness]

theorem cornerWitness_energy : matrixEnergy cornerWitness = 7 := by
  norm_num [matrixEnergy, cornerWitness, Matrix.one_apply, Fintype.sum_prod_type,
    Fin.sum_univ_succ, Complex.normSq_apply]

theorem exists_max_energy_ge_seven :
    ∃ W, admissible W ∧ 7 ≤ matrixEnergy W ∧
      ∀ V, admissible V → matrixEnergy V ≤ matrixEnergy W := by
  obtain ⟨W, hW, hmax⟩ := exists_max_energy
  refine ⟨W, hW, ?_, hmax⟩
  simpa [cornerWitness_energy] using hmax cornerWitness cornerWitness_admissible

def localTensor (L M N : Matrix (Fin 2) (Fin 2) ℂ) : Witness :=
  fun p q => L p.1 q.1 * M p.2.1 q.2.1 * N p.2.2 q.2.2

theorem localTensor_mulVec_product (L M N : Matrix (Fin 2) (Fin 2) ℂ)
    (x y z : QubitVector) :
    localTensor L M N *ᵥ productVector x y z =
      productVector (L *ᵥ x) (M *ᵥ y) (N *ᵥ z) := by
  ext p
  simp only [localTensor, productVector, Matrix.mulVec, dotProduct]
  have hterm (q : ProductIndex) :
      (L p.1 q.1 * M p.2.1 q.2.1 * N p.2.2 q.2.2) * (x q.1 * y q.2.1 * z q.2.2) =
        (L p.1 q.1 * x q.1) * (M p.2.1 q.2.1 * y q.2.1) * (N p.2.2 q.2.2 * z q.2.2) := by
    ring
  simp_rw [hterm]
  exact sum_triple_product (fun a : Fin 2 => L p.1 a * x a)
    (fun b : Fin 2 => M p.2.1 b * y b) (fun c : Fin 2 => N p.2.2 c * z c)

def filteredMatrix (W : Witness) (L M N : Matrix (Fin 2) (Fin 2) ℂ) : Witness :=
  (localTensor L M N).conjTranspose * W * localTensor L M N

theorem complexForm_congruence (W F : Witness) (v : ProductIndex → ℂ) :
    complexForm (F.conjTranspose * W * F) v = complexForm W (F *ᵥ v) := by
  simp only [complexForm, Matrix.mulVec_mulVec, Matrix.star_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc]

theorem filteredMatrix_form (W : Witness) (L M N : Matrix (Fin 2) (Fin 2) ℂ)
    (x y z : QubitVector) :
    quadraticForm (filteredMatrix W L M N) x y z =
      quadraticForm W (L *ᵥ x) (M *ᵥ y) (N *ᵥ z) := by
  simp only [quadraticForm, filteredMatrix, complexForm_congruence,
    localTensor_mulVec_product]

/-- Arbitrary complex local filters, including singular filters, preserve block positivity. -/
theorem filteredMatrix_blockPositive {W : Witness} (hW : BlockPositive W)
    (L M N : Matrix (Fin 2) (Fin 2) ℂ) : BlockPositive (filteredMatrix W L M N) := by
  intro x y z
  rw [filteredMatrix_form]
  exact hW (L *ᵥ x) (M *ᵥ y) (N *ᵥ z)

theorem filteredMatrix_hermitian {W : Witness} (hW : W.IsHermitian)
    (L M N : Matrix (Fin 2) (Fin 2) ℂ) : (filteredMatrix W L M N).IsHermitian :=
  Matrix.isHermitian_conjTranspose_mul_mul _ hW

/-! ### Algebra of the local tensor -/

theorem localTensor_add (L L' M N : Matrix (Fin 2) (Fin 2) ℂ) :
    localTensor (L + L') M N = localTensor L M N + localTensor L' M N := by
  ext p q
  simp only [localTensor, Matrix.add_apply, add_mul]

theorem localTensor_smul (c : ℂ) (L M N : Matrix (Fin 2) (Fin 2) ℂ) :
    localTensor (c • L) M N = c • localTensor L M N := by
  ext p q
  simp only [localTensor, Matrix.smul_apply, smul_eq_mul]
  ring

theorem localTensor_one :
    localTensor (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by
  ext p q
  rcases p with ⟨a, b, c⟩
  rcases q with ⟨a', b', c'⟩
  by_cases h₁ : a = a' <;> by_cases h₂ : b = b' <;> by_cases h₃ : c = c' <;>
    simp [localTensor, Matrix.one_apply, h₁, h₂, h₃, Prod.ext_iff]

theorem localTensor_mul (L M N L' M' N' : Matrix (Fin 2) (Fin 2) ℂ) :
    localTensor L M N * localTensor L' M' N' =
      localTensor (L * L') (M * M') (N * N') := by
  ext p q
  simp only [localTensor, Matrix.mul_apply]
  rw [← sum_triple_product (fun a : Fin 2 => L p.1 a * L' a q.1)
    (fun b : Fin 2 => M p.2.1 b * M' b q.2.1)
    (fun c : Fin 2 => N p.2.2 c * N' c q.2.2)]
  apply Finset.sum_congr rfl
  intro r _
  rcases r with ⟨a, b, c⟩
  ring

theorem localTensor_hermitian {L M N : Matrix (Fin 2) (Fin 2) ℂ}
    (hL : L.IsHermitian) (hM : M.IsHermitian) (hN : N.IsHermitian) :
    (localTensor L M N).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro p q
  simp only [localTensor, StarMul.star_mul,
    hL.apply p.1 q.1, hM.apply p.2.1 q.2.1, hN.apply p.2.2 q.2.2]
  ring

#print axioms entry_norm_le_trace
#print axioms isCompact_admissible
#print axioms exists_max_energy
#print axioms exists_max_energy_ge_seven
#print axioms filteredMatrix_form
#print axioms filteredMatrix_blockPositive
#print axioms filteredMatrix_hermitian
#print axioms localTensor_add
#print axioms localTensor_smul
#print axioms localTensor_one
#print axioms localTensor_mul
#print axioms localTensor_hermitian

end
end ThreeQubitMatrixBridge

