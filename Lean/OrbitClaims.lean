import QOrbit
open Matrix ThreeQubitMatrixBridge ThreeQubitPauliCoordinates
noncomputable section
namespace Q
set_option linter.unusedSectionVars false

open scoped ComplexOrder

theorem frobenius3 {W : Witness} (h : W.IsHermitian) (b : BlockPositive W) :
    Real.sqrt (∑ i, ∑ j, Complex.normSq (W i j)) ≤ W.trace.re := by
  obtain ⟨hn,he⟩ := three W (oldBP.mpr ⟨h,b⟩)
  rw [dim3,Rec.hs_eq h] at he
  apply (Real.sqrt_le_iff).mpr
  refine ⟨hn,?_⟩
  change Rec.f2 W ≤ (tr W)^2
  linarith

theorem song_chen_orbit : ∀ A ∈ orbit7, A.PosSemidef ∧ tr A = 1 ∧ Absolute P3 A := by
  rw [orbit7_eq]
  rintro X ⟨v,hv,rfl⟩
  obtain ⟨t,_,s,a⟩ := song_chen v hv
  exact ⟨sep_posSemidef s,t,a⟩
end Q
