import FullSpacePauliCoordinates
import Mathlib.LinearAlgebra.Matrix.PosDef
noncomputable section
namespace Q
open Matrix
abbrev Mat (ι : Type) := Matrix ι ι ℂ
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def tr (W : Mat ι) : ℝ := W.trace.re
def hs (W : Mat ι) : ℝ := (W * W).trace.re
def dimR (ι : Type) [Fintype ι] : ℝ := Fintype.card ι
def proj (v : ι → ℂ) : Mat ι := vecMulVec v (star v)
def qf (W : Mat ι) (v : ι → ℂ) : ℝ := (star v ⬝ᵥ (W *ᵥ v)).re
def BP (P : Set (ι → ℂ)) (W : Mat ι) : Prop :=
  W.IsHermitian ∧ ∀ v ∈ P, 0 ≤ qf W v
def Bound (P : Set (ι → ℂ)) (C : ℝ) : Prop :=
  ∀ W : Mat ι, BP P W → 0 ≤ tr W ∧ dimR ι * hs W ≤ (C+1) * (tr W)^2
def extend (P : Set (ι → ℂ)) : Set (Fin 2 × ι → ℂ) :=
  {v | ∃ x : Fin 2 → ℂ, ∃ y ∈ P, v = fun i => x i.1 * y i.2}
def pureSet (P : Set (ι → ℂ)) : Set (Mat ι) :=
  {A | ∃ v ∈ P, A = proj v ∧ tr A = 1}
def Sep (P : Set (ι → ℂ)) (A : Mat ι) : Prop := A ∈ convexHull ℝ (pureSet P)
end Q
