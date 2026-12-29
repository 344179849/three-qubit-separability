import FullSpacePauliMoments
import FullSpacePauliSiteSectors

namespace ThreeQubitPauliCoordinates

open ThreeQubitMatrixBridge
open scoped BigOperators

private def withIdentity (v : Fin 3 → ℝ) : Fin 4 → ℝ := Fin.cases 1 v

private theorem exists_qubit_withIdentity (v : Fin 3 → ℝ)
    (hv : (∑ i, v i ^ 2) = 1) :
    ∃ q : QubitVector, qubitPauliMoment q = withIdentity v := by
  have h : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    simpa only [Fin.sum_univ_three] using hv
  obtain ⟨q, h0, h1, h2, h3⟩ := exists_bloch_qubit (v 0) (v 1) (v 2) h
  refine ⟨q, ?_⟩
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private theorem double_sign_average (B : Fin 4 → Fin 4 → ℝ) (x y : Fin 3 → ℝ) :
    (∑ j : Fin 4, ∑ k : Fin 4, B j k * (withIdentity x j * withIdentity y k)) +
      (∑ j : Fin 4, ∑ k : Fin 4,
        B j k * (withIdentity (-x) j * withIdentity (-y) k)) =
      2 * (B 0 0 + ∑ j : Fin 3, ∑ k : Fin 3, B j.succ k.succ * (x j * y k)) := by
  rw [← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib]
  rw [Fin.sum_univ_succ]
  have hzero : (∑ k : Fin 4, (B 0 k * (withIdentity x 0 * withIdentity y k) +
      B 0 k * (withIdentity (-x) 0 * withIdentity (-y) k))) = 2 * B 0 0 := by
    rw [Fin.sum_univ_succ]
    simp [withIdentity, mul_neg]
    ring
  rw [hzero]
  have hsucc (j : Fin 3) :
      (∑ k : Fin 4, (B j.succ k * (withIdentity x j.succ * withIdentity y k) +
        B j.succ k * (withIdentity (-x) j.succ * withIdentity (-y) k))) =
        2 * ∑ k : Fin 3, B j.succ k.succ * (x j * y k) := by
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    simp only [withIdentity, Fin.cases_zero, Fin.cases_succ, Pi.neg_apply, mul_one,
      mul_neg, add_neg_cancel, zero_add, neg_mul_neg]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [hsucc, ← Finset.mul_sum]
  ring

/-- Simultaneous reversal of the last two Bloch vectors removes their separate
linear terms while retaining their full bilinear term for the same witness. -/
theorem firstSite_even_pair_nonneg (W : Witness) (hH : W.IsHermitian)
    (hW : BlockPositive W) (z : QubitVector) (x y : Fin 3 → ℝ)
    (hx : (∑ i, x i ^ 2) = 1) (hy : (∑ i, y i ^ 2) = 1) :
    0 ≤ condCoeff W (qubitPauliMoment z) 0 0 +
      ∑ j : Fin 3, ∑ k : Fin 3, condCoeff W (qubitPauliMoment z) j.succ k.succ * (x j * y k) := by
  obtain ⟨qx, hqx⟩ := exists_qubit_withIdentity x hx
  obtain ⟨qy, hqy⟩ := exists_qubit_withIdentity y hy
  obtain ⟨rx, hrx⟩ := exists_qubit_withIdentity (-x) (by simpa only [Pi.neg_apply, neg_sq] using hx)
  obtain ⟨ry, hry⟩ := exists_qubit_withIdentity (-y) (by simpa only [Pi.neg_apply, neg_sq] using hy)
  have hp := hW z qx qy
  have hn := hW z rx ry
  rw [quadraticForm_firstSite_conditional W hH, hqx, hqy] at hp
  rw [quadraticForm_firstSite_conditional W hH, hrx, hry] at hn
  have hs := add_nonneg hp hn
  rw [double_sign_average] at hs
  linarith only [hs]

/-- The normalized affine Pauli slice controls the bilinear form on all unit
real Bloch directions. This is the input to the Hildebrand slice bound. -/
theorem firstSite_affine_slice_bound (W : Witness) (hW : admissible W)
    (x y z : Fin 3 → ℝ)
    (hx : (∑ i, x i ^ 2) = 1) (hy : (∑ i, y i ^ 2) = 1)
    (hz : (∑ i, z i ^ 2) = 1) :
    |∑ j : Fin 3, ∑ k : Fin 3,
      ((pauliCoeff W (0, j.succ, k.succ)).re +
        ∑ i : Fin 3, (pauliCoeff W (i.succ, j.succ, k.succ)).re * z i) * (x j * y k)| ≤
        1 + ∑ i : Fin 3, siteV W i * z i := by
  obtain ⟨q, hq⟩ := exists_qubit_withIdentity z hz
  have hp := firstSite_even_pair_nonneg W hW.1 hW.2.1 q x y hx hy
  have hn := firstSite_even_pair_nonneg W hW.1 hW.2.1 q x (-y) hx
    (by simpa only [Pi.neg_apply, neg_sq] using hy)
  rw [hq] at hp hn
  simp only [condCoeff_zero_zero W hW (withIdentity z) rfl,
    condCoeff_succ_succ W (withIdentity z) rfl,
    withIdentity, Fin.cases_succ] at hp hn
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at hn
  exact abs_le.mpr ⟨by linarith only [hp], by linarith only [hn]⟩

end ThreeQubitPauliCoordinates

#print axioms ThreeQubitPauliCoordinates.firstSite_even_pair_nonneg

#print axioms ThreeQubitPauliCoordinates.firstSite_affine_slice_bound
