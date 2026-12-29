import FullSpaceProductFrame
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
Exact conditional-matrix form of three-qubit block positivity.
The quantifiers over both conditioning vectors are retained in full.
These results do not assert the sharp global Frobenius bound.
-/

namespace ThreeQubitMatrixBridge

noncomputable section
open Matrix
open scoped BigOperators ComplexOrder

def productEmbedding (x y : QubitVector) : Matrix ProductIndex (Fin 2) ℂ :=
  fun p k => if p.2.2 = k then x p.1 * y p.2.1 else 0

theorem productEmbedding_mulVec (x y z : QubitVector) :
    productEmbedding x y *ᵥ z = productVector x y z := by
  ext p
  simp [productEmbedding, Matrix.mulVec, dotProduct, productVector]

def conditionalMatrix (W : Witness) (x y : QubitVector) : Matrix (Fin 2) (Fin 2) ℂ :=
  (productEmbedding x y).conjTranspose * W * productEmbedding x y

theorem conditionalMatrix_hermitian {W : Witness} (hW : W.IsHermitian)
    (x y : QubitVector) : (conditionalMatrix W x y).IsHermitian :=
  Matrix.isHermitian_conjTranspose_mul_mul _ hW

theorem conditionalMatrix_form (W : Witness) (x y z : QubitVector) :
    star z ⬝ᵥ (conditionalMatrix W x y *ᵥ z) =
      complexForm W (productVector x y z) := by
  rw [← productEmbedding_mulVec x y z]
  simp only [conditionalMatrix, complexForm, Matrix.mulVec_mulVec,
    Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc]

/-- This is an equivalence for actual complex 8-by-8 matrices, not a
finite-direction relaxation or a list of necessary norm inequalities. -/
theorem blockPositive_iff_conditional_posSemidef {W : Witness} (hW : W.IsHermitian) :
    BlockPositive W ↔ ∀ x y : QubitVector, (conditionalMatrix W x y).PosSemidef := by
  constructor
  · intro h x y
    refine ⟨conditionalMatrix_hermitian hW x y, fun z => ?_⟩
    rw [conditionalMatrix_form, ← complexForm_eq_real hW]
    exact_mod_cast h x y z
  · intro h x y z
    have hz := (h x y).re_dotProduct_nonneg z
    simpa only [conditionalMatrix_form, quadraticForm, RCLike.re_to_complex] using hz

/-- A zero product expectation forces the full conditional matrix to
annihilate that local vector. This retains contact equations that disappear
under averaged Frobenius-norm estimates. -/
theorem product_zero_conditional_kernel {W : Witness} (hW : W.IsHermitian)
    (hB : BlockPositive W) (x y z : QubitVector)
    (hz : quadraticForm W x y z = 0) :
    conditionalMatrix W x y *ᵥ z = 0 := by
  have hP := (blockPositive_iff_conditional_posSemidef hW).mp hB x y
  apply (hP.dotProduct_mulVec_zero_iff z).mp
  rw [conditionalMatrix_form, ← complexForm_eq_real hW]
  change (quadraticForm W x y z : ℂ) = 0
  rw [hz, Complex.ofReal_zero]

#print axioms blockPositive_iff_conditional_posSemidef
#print axioms product_zero_conditional_kernel

end
end ThreeQubitMatrixBridge
