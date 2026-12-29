import FullSpaceAffineSliceEnergy

namespace ThreeQubitPauliCoordinates

open scoped RealInnerProductSpace

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℝ

/-- Choose one kernel vector and a unit vector normal to it and to h. -/
theorem sharp_adapted (P : Mat) (hP : P.det = 0) (h : V) :
    ∃ e : OrthonormalBasis (Fin 3) ℝ V,
      Matrix.toEuclideanLin P (e 2) = 0 ∧ ⟪h,e 0⟫ = 0 := by
  obtain ⟨q, hq, hker⟩ := exists_euclidean_unit_kernel P hP
  -- On the plane normal to h, a scalar matrix is singular exactly when
  -- its scalar (here, the component parallel to q) vanishes.
  let A : V →ₗ[ℝ] Mat :=
    { toFun := fun y => ⟪q, y⟫ • (1 : Mat)
      map_add' := by intro x y; simp [inner_add_right, add_smul]
      map_smul' := by intro c y; simp only [real_inner_smul_right, mul_smul, RingHom.id_apply] }
  obtain ⟨z, _, hz, _, hhz, _, hdet, _⟩ :=
    ThreeQubitSingularSlice.exists_two_orthogonal_singular_euclidean A h
  change (⟪q, z⟫ • (1 : Mat)).det = 0 at hdet
  have hqz : ⟪q,z⟫ = 0 := by simpa [Matrix.det_smul] using hdet
  obtain ⟨b,hb0,hb1⟩ := exists_basis_extending_singular_pair z q hz hq
    (by rw [real_inner_comm, hqz])
  refine ⟨b.reindex (Equiv.swap 1 2), ?_, ?_⟩
  · simpa [OrthonormalBasis.reindex_apply, hb1] using hker
  · simpa [OrthonormalBasis.reindex_apply, Equiv.swap_apply_def, hb0] using hhz

/-- Evaluate the two conditional blocks on a chord of the unit sphere.
The boundary case uses a shorter displacement of the midpoint. -/
theorem sharp_chord (v z : V) (hz : ‖z‖ = 1) (hv : ‖v‖ ≤ 1) (D : ℝ)
    (h : ∀ (u : V) (l : ℝ), ‖u + l • z‖ = 1 → ‖u - l • z‖ = 1 →
      l^2 * D ≤ 2 * (1 + ⟪v,u⟫)^2 + (l * ⟪v,z⟫)^2) :
    D ≤ 2 - 2 * ‖v‖^2 + 3 * ⟪v,z⟫^2 := by
  let t := ⟪v,z⟫ • z - v
  have htz : ⟪t,z⟫ = 0 := by
    simp only [t, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hz]
    ring
  have ht : ‖t‖ ^ 2 = ‖v‖^2 - ⟪v,z⟫^2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rhs; unfold t
    rw [inner_sub_right, real_inner_smul_right, htz]
    simp only [t, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm z v]
    ring
  have hvt : ⟪v,t⟫ = -(‖t‖ ^ 2) := by
    rw [ht]
    simp only [t, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  let M := D - ⟪v,z⟫^2
  have step (c : ℝ) (hc : c^2 * ‖t‖^2 ≤ 1) :
      (1 - c^2 * ‖t‖^2) * M ≤ 2 * (1 - c * ‖t‖^2)^2 := by
    let l := Real.sqrt (1 - c^2 * ‖t‖^2)
    have hl : l^2 = 1 - c^2 * ‖t‖^2 := Real.sq_sqrt (sub_nonneg.mpr hc)
    have plus : ‖c • t + l • z‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
        real_inner_smul_right, htz, hz, mul_pow, mul_pow]
      simp only [Real.norm_eq_abs, sq_abs, hl]
      ring
    have minus : ‖c • t - l • z‖ ^ 2 = 1 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
        real_inner_smul_right, htz, hz, mul_pow, mul_pow]
      simp only [Real.norm_eq_abs, sq_abs, hl]
      ring
    have aux := h (c • t) l
      (by nlinarith only [plus, norm_nonneg (c • t + l • z)])
      (by nlinarith only [minus, norm_nonneg (c • t - l • z)])
    rw [real_inner_smul_right, hvt, mul_pow, hl] at aux
    unfold M
    linarith only [aux]
  have ht1 : ‖t‖^2 ≤ 1 := by nlinarith only [ht, hv, norm_nonneg v, sq_nonneg ⟪v,z⟫]
  suffices M ≤ 2 * (1 - ‖t‖^2) by
    unfold M at this
    linarith only [this, ht]
  rcases lt_or_eq_of_le ht1 with hlt | heq
  · have h1 := step 1 (by simpa using ht1)
    simp only [one_pow, one_mul] at h1
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
    linarith only [h1]
  · rw [heq, sub_self, mul_zero]
    apply le_of_not_gt
    intro hm
    let c := 1 / (1 + M)
    have hd : 0 < 1 + M := by linarith
    have hc : c < 1 := (div_lt_one hd).mpr (by linarith)
    have hc0 : 0 < c := div_pos zero_lt_one hd
    have hs := step c (by rw [heq, mul_one]; nlinarith only [hc0,hc])
    rw [heq, mul_one, mul_one] at hs
    have hm' : (1 + c) * M ≤ 2 * (1 - c) := by
      apply le_of_mul_le_mul_left _ (sub_pos.mpr hc)
      linarith only [hs]
    have hcM : c * (1 + M) = 1 := div_mul_cancel₀ _ (ne_of_gt hd)
    nlinarith only [hm', hcM, mul_pos hm (sub_pos.mpr hc)]

end ThreeQubitPauliCoordinates

#print axioms ThreeQubitPauliCoordinates.sharp_adapted
#print axioms ThreeQubitPauliCoordinates.sharp_chord

