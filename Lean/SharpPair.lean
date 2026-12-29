import SharpGeometry
namespace ThreeQubitPauliCoordinates
open scoped RealInnerProductSpace
open ThreeQubitSingularSlice
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℝ
set_option maxHeartbeats 1200000

private theorem sharp_sq (p : ℝ) (w : V)
    (hf : ∀ x : V, ‖x‖ = 1 → 0 ≤ p + ⟪w,x⟫) : ‖w‖^2 ≤ p^2 := by
  by_cases hw : w = 0
  · simp [hw, sq_nonneg]
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hu : ‖-(‖w‖⁻¹ • w)‖ = 1 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn, inv_mul_cancel₀ hn.ne']
  have h := hf _ hu
  rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two,
    ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul] at h
  exact pow_le_pow_left₀ hn.le (by linarith) 2

private theorem sharp_half 
    (p r l : ℝ) (a b q h : V) (X P : Mat) (hP : P.det = 0)
    (hf : ∀ (t : ℝ), t^2 = 1 → ∀ x y : V, ‖x‖ = 1 → ‖y‖ = 1 →
      0 ≤ p + t*l*r + ⟪a,x⟫ + ⟪b,y⟫ + ⟪x, Matrix.toEuclideanLin X y⟫ +
        t*l*(⟪q,x⟫ + ⟪h,y⟫ + ⟪x, Matrix.toEuclideanLin P y⟫)) :
    l^2 * (2 * ‖q‖^2 + ∑ i, ∑ j, (P i j)^2) + ‖a‖^2 ≤ 2*p^2 + (l*r)^2 + ‖b‖^2 := by
  obtain ⟨e, ek, eh⟩ := sharp_adapted P hP h
  let Y := Matrix.toEuclideanLin X
  let T := Matrix.toEuclideanLin P
  have big (t : ℝ) (ht : t^2 = 1) (y : V) (hy : ‖y‖ = 1) (hh : ⟪h,y⟫ = 0) :
      ‖(a + Y y) + (t*l) • (q + T y)‖^2 ≤ (p + t*l*r + ⟪b,y⟫)^2 := by
    apply sharp_sq
    intro x hx
    rw [inner_add_left, inner_add_left, real_inner_smul_left, inner_add_left,
        real_inner_comm x (Y y), real_inner_comm x (T y)]
    have hhx := hf t ht x y hx hy
    rw [hh] at hhx
    change 0 ≤ p + t*l*r + ⟪a,x⟫ + ⟪b,y⟫ + ⟪x,Y y⟫ +
      t*l*(⟪q,x⟫ + 0 + ⟪x,T y⟫) at hhx
    linarith only [hhx]
  have first (y : V) (hy : ‖y‖ = 1) (hh : ⟪h,y⟫ = 0) :
      ‖a + Y y‖^2 + l^2 * ‖q + T y‖^2 ≤ (p + ⟪b,y⟫)^2 + (l*r)^2 := by
    have hp := big 1 (by norm_num) y hy hh
    have hm := big (-1) (by norm_num) y hy hh
    rw [one_mul, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right] at hp
    rw [neg_one_mul, neg_smul, ← sub_eq_add_neg, norm_sub_sq_real, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right] at hm
    linarith only [hp,hm]
  have small (y : V) (hy : ‖y‖ = 1) :
      l^2 * ‖q + T y‖^2 ≤ (p + ⟪b,y⟫)^2 := by
    rw [← sq_abs l, ← mul_pow, ← Real.norm_eq_abs, ← norm_smul]
    apply sharp_sq
    intro x hx
    rw [real_inner_smul_left, inner_add_left, real_inner_comm x (T y)]
    have hp := hf 1 (by norm_num) x y hx hy
    have hm := hf (-1) (by norm_num) (-x) y (by rwa [norm_neg]) hy
    simp only [inner_neg_left, inner_neg_right] at hm
    unfold T
    linarith only [hp,hm]
  have h0 := first (e 0) (e.orthonormal.norm_eq_one 0) eh
  have h0' := first (-(e 0)) (by rw [norm_neg, e.orthonormal.norm_eq_one])
    (by rw [inner_neg_right, eh, neg_zero])
  have h1 := small (e 1) (e.orthonormal.norm_eq_one 1)
  have h1' := small (-(e 1)) (by rw [norm_neg, e.orthonormal.norm_eq_one])
  simp only [map_neg, inner_neg_right, ← sub_eq_add_neg, norm_sub_sq_real] at h0' h1'
  simp only [norm_add_sq_real] at h0 h1
  have hb : (∑ i, ⟪b,e i⟫ ^ 2) = ‖b‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs, real_inner_comm b] using e.sum_sq_norm_inner b
  have hsum : (∑ i, ‖T (e i)‖ ^ 2) = ∑ i, ∑ j, (P i j) ^ 2 :=
    (sum_sq_norm_map_basis_eq T e (EuclideanSpace.basisFun (Fin 3) ℝ)).trans
      (sum_sq_norm_matrix_eq P)
  rw [← hsum, ← hb, Fin.sum_univ_three, Fin.sum_univ_three]
  change T (e 2) = 0 at ek
  rw [ek,norm_zero]
  linarith only [h0,h0',h1,h1',sq_nonneg ‖Y (e 0)‖,sq_nonneg ⟪b,e 2⟫]

private theorem sharp_flip (X : Mat) (x y : V) :
    ⟪x, Matrix.toEuclideanLin X.transpose y⟫ = ⟪y, Matrix.toEuclideanLin X x⟫ := by
  have h := bilinear_eq_inner X.transpose (fun i => x i) (fun i => y i)
  have h' := bilinear_eq_inner X (fun i => y i) (fun i => x i)
  refine h.symm.trans (Eq.trans ?_ h')
  simp only [Matrix.transpose_apply]
  rw [Finset.sum_comm]
  simp only [mul_comm (x _) (y _)]

/-- Two block-positive conditional forms whose matrix half-difference is singular. -/
theorem sharp_pair 
    (p r l : ℝ) (a b q h : V) (X P : Mat) (hP : P.det = 0)
    (hf : ∀ (t : ℝ), t^2 = 1 → ∀ x y : V, ‖x‖ = 1 → ‖y‖ = 1 →
      0 ≤ p + t*l*r + ⟪a,x⟫ + ⟪b,y⟫ + ⟪x, Matrix.toEuclideanLin X y⟫ +
        t*l*(⟪q,x⟫ + ⟪h,y⟫ + ⟪x, Matrix.toEuclideanLin P y⟫)) :
    l^2 * (‖q‖^2 + ‖h‖^2 + ∑ i, ∑ j, (P i j)^2) ≤ 2*p^2 + (l*r)^2 := by
  have A := sharp_half p r l a b q h X P hP hf
  have B : l^2 * (2 * ‖h‖^2 + ∑ i, ∑ j, (P.transpose i j)^2) + ‖b‖^2 ≤
      2*p^2 + (l*r)^2 + ‖a‖^2 := by
    apply sharp_half p r l b a h q X.transpose P.transpose (by rwa [Matrix.det_transpose])
    intro t ht x y hx hy
    rw [sharp_flip, sharp_flip]
    linarith only [hf t ht y x hy hx]
  have hs : (∑ i, ∑ j, (P.transpose i j)^2) = ∑ i, ∑ j, (P i j)^2 := by
    simp only [Matrix.transpose_apply]
    exact Finset.sum_comm
  rw [hs] at B
  linarith only [A,B]

end ThreeQubitPauliCoordinates
#print axioms ThreeQubitPauliCoordinates.sharp_pair

