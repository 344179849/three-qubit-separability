import FullSpacePauliQuadraticTrace

/-!
# M5: tensor-factor relabeling

This file starts the relabeling layer.  A relabeling is `W ↦ W.submatrix e e`
for a permutation `e` of the three tensor factors.  The first block proves
that Hermitianity, trace and `matrixEnergy` are preserved.  Block positivity
needs a genuine factor permutation (not an arbitrary basis relabeling), which
is added separately.
-/

namespace ThreeQubitPauliCoordinates

open scoped BigOperators
open ThreeQubitMatrixBridge Matrix

/-- Swap the first two tensor factors. -/
def swap12 : ProductIndex ≃ ProductIndex where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv := by rintro ⟨a, b, c⟩; rfl
  right_inv := by rintro ⟨a, b, c⟩; rfl

/-- Swap the first and third tensor factors. -/
def swap13 : ProductIndex ≃ ProductIndex where
  toFun p := (p.2.2, p.2.1, p.1)
  invFun p := (p.2.2, p.2.1, p.1)
  left_inv := by rintro ⟨a, b, c⟩; rfl
  right_inv := by rintro ⟨a, b, c⟩; rfl

/-- Swap the last two tensor factors. -/
def swap23 : ProductIndex ≃ ProductIndex where
  toFun p := (p.1, p.2.2, p.2.1)
  invFun p := (p.1, p.2.2, p.2.1)
  left_inv := by rintro ⟨a, b, c⟩; rfl
  right_inv := by rintro ⟨a, b, c⟩; rfl

/-- Cyclic relabeling of the three tensor factors: `(a,b,c) ↦ (b,c,a)`. -/
def cycle : ProductIndex ≃ ProductIndex where
  toFun p := (p.2.1, p.2.2, p.1)
  invFun p := (p.2.2, p.1, p.2.1)
  left_inv := by rintro ⟨a, b, c⟩; rfl
  right_inv := by rintro ⟨a, b, c⟩; rfl

/-- Relabel a witness by a permutation of the tensor factors. -/
def relabel (e : ProductIndex ≃ ProductIndex) (W : Witness) : Witness :=
  W.submatrix e e

theorem relabel_hermitian {e : ProductIndex ≃ ProductIndex} {W : Witness}
    (hW : W.IsHermitian) : (relabel e W).IsHermitian :=
  hW.submatrix e

theorem relabel_one (e : ProductIndex ≃ ProductIndex) :
    relabel e (1 : Witness) = 1 := by
  ext p q
  simp [relabel, Matrix.submatrix_apply, Matrix.one_apply, e.injective.eq_iff]

theorem relabel_sub (e : ProductIndex ≃ ProductIndex) (A B : Witness) :
    relabel e (A - B) = relabel e A - relabel e B := by
  ext p q
  simp [relabel, Matrix.submatrix_apply, Matrix.sub_apply]

theorem relabel_trace (e : ProductIndex ≃ ProductIndex) (W : Witness) :
    Matrix.trace (relabel e W) = Matrix.trace W := by
  simp only [Matrix.trace, Matrix.diag, relabel, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun i => W i i)

theorem relabel_matrixEnergy (e : ProductIndex ≃ ProductIndex) (W : Witness) :
    matrixEnergy (relabel e W) = matrixEnergy W := by
  have hme : ∀ X : Witness, matrixEnergy X =
      (∑ p, ∑ q, Complex.normSq ((X - 1) p q)) / 8 := by
    intro X
    unfold matrixEnergy
    simp only [Matrix.sub_apply]
  rw [hme, hme]
  have hsub : ∀ p q, (relabel e W - 1) p q = (W - 1) (e p) (e q) := by
    intro p q
    simp [relabel, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply,
      e.injective.eq_iff]
  simp_rw [hsub]
  congr 1
  have hinner (p) : (∑ q, Complex.normSq ((W - 1) p (e q))) =
      ∑ q, Complex.normSq ((W - 1) p q) :=
    Equiv.sum_comp e (fun q => Complex.normSq ((W - 1) p q))
  simp_rw [hinner]
  exact Equiv.sum_comp e (fun p => ∑ q, Complex.normSq ((W - 1) p q))

/-- Quadratic-form pullback under a tensor-factor relabeling. -/
theorem relabel_complexForm (e : ProductIndex ≃ ProductIndex)
    (W : Witness) (v : ProductIndex → ℂ) :
    complexForm (relabel e W) v = complexForm W (v ∘ e.symm) := by
  unfold complexForm relabel
  rw [Matrix.submatrix_mulVec_equiv]
  exact dotProduct_comp_equiv_symm (star v) (W *ᵥ (v ∘ e.symm)) e.symm

theorem swap12_blockPositive {W : Witness} (hW : BlockPositive W) :
    BlockPositive (relabel swap12 W) := by
  intro x y z
  unfold quadraticForm
  rw [relabel_complexForm]
  have h : productVector x y z ∘ swap12.symm = productVector y x z := by
    funext p
    change x p.2.1 * y p.1 * z p.2.2 = y p.1 * x p.2.1 * z p.2.2
    rw [mul_comm (x p.2.1) (y p.1)]
  rw [h]
  exact hW y x z

theorem swap13_blockPositive {W : Witness} (hW : BlockPositive W) :
    BlockPositive (relabel swap13 W) := by
  intro x y z
  unfold quadraticForm
  rw [relabel_complexForm]
  have h : productVector x y z ∘ swap13.symm = productVector z y x := by
    funext p
    change x p.2.2 * y p.2.1 * z p.1 = z p.1 * y p.2.1 * x p.2.2
    ring
  rw [h]
  exact hW z y x

theorem relabel_mul (e : ProductIndex ≃ ProductIndex) (A B : Witness) :
    relabel e (A * B) = relabel e A * relabel e B := by
  rw [relabel, relabel, relabel]
  exact (Matrix.submatrix_mul_equiv A B e e e).symm

theorem relabel_swap12_pauliTensor (i j k : PauliIndex) :
    relabel swap12 (pauliTensor (i, j, k)) = pauliTensor (j, i, k) := by
  ext p q
  simp only [relabel, Matrix.submatrix_apply, pauliTensor, localTensor, swap12,
    Equiv.coe_fn_mk]
  ring

theorem pauliCoeff_relabel_swap12 (W : Witness) (i j k : PauliIndex) :
    pauliCoeff (relabel swap12 W) (j, i, k) = pauliCoeff W (i, j, k) := by
  unfold pauliCoeff
  rw [← relabel_swap12_pauliTensor i j k, ← relabel_mul, relabel_trace]

theorem relabel_max_swap12 {W : Witness}
    (hmax : ∀ V, admissible V → matrixEnergy V ≤ matrixEnergy W) :
    ∀ V, admissible V → matrixEnergy V ≤ matrixEnergy (relabel swap12 W) := by
  intro V hV
  have hV' : admissible (relabel swap12 V) :=
    ⟨relabel_hermitian hV.1, swap12_blockPositive hV.2.1, by
      change Matrix.trace (relabel swap12 V) = 8
      rw [relabel_trace]
      exact hV.2.2⟩
  have h := hmax (relabel swap12 V) hV'
  simpa [relabel_matrixEnergy] using h

theorem second_site_stationarity (W : Witness) (hW : admissible W)
    (hmax : ∀ V, admissible V → matrixEnergy V ≤ matrixEnergy W)
    (j : PauliIndex) (hj : j ≠ 0) :
    2 * ∑ ν : Fin 4, ∑ l : Fin 4, (if (ν, l) = (0, 0) then 0 else
      (pauliCoeff W (ν, j, l)).re * (pauliCoeff W (ν, 0, l)).re) =
      (matrixEnergy W - 1) * (pauliCoeff W (0, j, 0)).re := by
  have hW' : admissible (relabel swap12 W) :=
    ⟨relabel_hermitian hW.1, swap12_blockPositive hW.2.1, by
      change Matrix.trace (relabel swap12 W) = 8
      rw [relabel_trace]
      exact hW.2.2⟩
  have hmax' := relabel_max_swap12 hmax
  have h := first_site_stationarity (relabel swap12 W) hW' hmax' j hj
  have h00 : pauliCoeff (relabel swap12 W) (j, 0, 0) = pauliCoeff W (0, j, 0) :=
    pauliCoeff_relabel_swap12 W 0 j 0
  simp only [relabel_matrixEnergy, pauliCoeff_relabel_swap12, h00] at h
  exact h

theorem relabel_swap13_pauliTensor (i j k : PauliIndex) :
    relabel swap13 (pauliTensor (i, j, k)) = pauliTensor (k, j, i) := by
  ext p q
  simp only [relabel, Matrix.submatrix_apply, pauliTensor, localTensor, swap13,
    Equiv.coe_fn_mk]
  ring

theorem pauliCoeff_relabel_swap13 (W : Witness) (i j k : PauliIndex) :
    pauliCoeff (relabel swap13 W) (k, j, i) = pauliCoeff W (i, j, k) := by
  unfold pauliCoeff
  rw [← relabel_swap13_pauliTensor i j k, ← relabel_mul, relabel_trace]

theorem relabel_max_swap13 {W : Witness}
    (hmax : ∀ V, admissible V → matrixEnergy V ≤ matrixEnergy W) :
    ∀ V, admissible V → matrixEnergy V ≤ matrixEnergy (relabel swap13 W) := by
  intro V hV
  have hV' : admissible (relabel swap13 V) :=
    ⟨relabel_hermitian hV.1, swap13_blockPositive hV.2.1, by
      change Matrix.trace (relabel swap13 V) = 8
      rw [relabel_trace]
      exact hV.2.2⟩
  have h := hmax (relabel swap13 V) hV'
  simpa [relabel_matrixEnergy] using h

theorem third_site_stationarity (W : Witness) (hW : admissible W)
    (hmax : ∀ V, admissible V → matrixEnergy V ≤ matrixEnergy W)
    (j : PauliIndex) (hj : j ≠ 0) :
    2 * ∑ ν : Fin 4, ∑ l : Fin 4, (if (ν, l) = (0, 0) then 0 else
      (pauliCoeff W (l, ν, j)).re * (pauliCoeff W (l, ν, 0)).re) =
      (matrixEnergy W - 1) * (pauliCoeff W (0, 0, j)).re := by
  have hW' : admissible (relabel swap13 W) :=
    ⟨relabel_hermitian hW.1, swap13_blockPositive hW.2.1, by
      change Matrix.trace (relabel swap13 W) = 8
      rw [relabel_trace]
      exact hW.2.2⟩
  have hmax' := relabel_max_swap13 hmax
  have h := first_site_stationarity (relabel swap13 W) hW' hmax' j hj
  have h00 : pauliCoeff (relabel swap13 W) (j, 0, 0) = pauliCoeff W (0, 0, j) :=
    pauliCoeff_relabel_swap13 W 0 0 j
  simp only [relabel_matrixEnergy, pauliCoeff_relabel_swap13, h00] at h
  exact h

theorem swap23_blockPositive {W : Witness} (hW : BlockPositive W) :
    BlockPositive (relabel swap23 W) := by
  intro x y z
  unfold quadraticForm
  rw [relabel_complexForm]
  have h : productVector x y z ∘ swap23.symm = productVector x z y := by
    funext p
    change x p.1 * y p.2.2 * z p.2.1 = x p.1 * z p.2.1 * y p.2.2
    ring
  rw [h]
  exact hW x z y

theorem cycle_blockPositive {W : Witness} (hW : BlockPositive W) :
    BlockPositive (relabel cycle W) := by
  intro x y z
  unfold quadraticForm
  rw [relabel_complexForm]
  have h : productVector x y z ∘ cycle.symm = productVector y z x := by
    funext p
    change x p.2.2 * y p.1 * z p.2.1 = y p.1 * z p.2.1 * x p.2.2
    ring
  rw [h]
  exact hW y z x

theorem relabel_swap23_pauliTensor (i j k : PauliIndex) :
    relabel swap23 (pauliTensor (i, j, k)) = pauliTensor (i, k, j) := by
  ext p q
  simp only [relabel, Matrix.submatrix_apply, pauliTensor, localTensor, swap23,
    Equiv.coe_fn_mk]
  ring

theorem pauliCoeff_relabel_swap23 (W : Witness) (i j k : PauliIndex) :
    pauliCoeff (relabel swap23 W) (i, k, j) = pauliCoeff W (i, j, k) := by
  unfold pauliCoeff
  rw [← relabel_swap23_pauliTensor i j k, ← relabel_mul, relabel_trace]

theorem relabel_max_swap23 {W : Witness}
    (hmax : ∀ V, admissible V → matrixEnergy V ≤ matrixEnergy W) :
    ∀ V, admissible V → matrixEnergy V ≤ matrixEnergy (relabel swap23 W) := by
  intro V hV
  have hV' : admissible (relabel swap23 V) :=
    ⟨relabel_hermitian hV.1, swap23_blockPositive hV.2.1, by
      change Matrix.trace (relabel swap23 V) = 8
      rw [relabel_trace]
      exact hV.2.2⟩
  have h := hmax (relabel swap23 V) hV'
  simpa [relabel_matrixEnergy] using h

end ThreeQubitPauliCoordinates

#print axioms ThreeQubitPauliCoordinates.relabel_hermitian
#print axioms ThreeQubitPauliCoordinates.relabel_trace
#print axioms ThreeQubitPauliCoordinates.relabel_matrixEnergy
#print axioms ThreeQubitPauliCoordinates.relabel_complexForm
#print axioms ThreeQubitPauliCoordinates.swap12_blockPositive
#print axioms ThreeQubitPauliCoordinates.swap13_blockPositive
#print axioms ThreeQubitPauliCoordinates.swap23_blockPositive
#print axioms ThreeQubitPauliCoordinates.cycle_blockPositive
#print axioms ThreeQubitPauliCoordinates.relabel_swap12_pauliTensor
#print axioms ThreeQubitPauliCoordinates.pauliCoeff_relabel_swap12
#print axioms ThreeQubitPauliCoordinates.relabel_max_swap12
#print axioms ThreeQubitPauliCoordinates.second_site_stationarity
#print axioms ThreeQubitPauliCoordinates.relabel_swap13_pauliTensor
#print axioms ThreeQubitPauliCoordinates.pauliCoeff_relabel_swap13
#print axioms ThreeQubitPauliCoordinates.relabel_max_swap13
#print axioms ThreeQubitPauliCoordinates.third_site_stationarity
#print axioms ThreeQubitPauliCoordinates.relabel_swap23_pauliTensor
#print axioms ThreeQubitPauliCoordinates.pauliCoeff_relabel_swap23
#print axioms ThreeQubitPauliCoordinates.relabel_max_swap23
