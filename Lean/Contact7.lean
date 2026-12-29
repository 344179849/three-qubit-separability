import QOrbit

/-! A bridge between the fixed spectrum question and the full ball.
The vector witnessing singularity is normalized explicitly. -/
open Matrix ThreeQubitMatrixBridge
noncomputable section
namespace Q

theorem distance_complement7 {A : Witness} (ht : tr A = 1)
    (v : ProductIndex → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1) :
    hs (A - complement7 v) = hs A - 1/7 + (2/7) * qf A v := by
  have he := (song_chen v hv).2.1
  have hc : tr (A * complement7 v) = (1/7) * (1 - qf A v) := by
    rw [complement7, Matrix.mul_smul, tsmul, Matrix.mul_sub, mul_one, tsub, ht, qproj]
  rw [sub_eq_add_neg, ← neg_one_smul ℝ (complement7 v), expandHs, he, hc]
  ring

private theorem zero_of_hs_le {A : Witness} (ha : A.IsHermitian)
    (hp : hs A ≤ 0) : A = 0 := by
  by_contra hn
  apply (not_lt_of_ge hp)
  rw [Rec.hs_eq ha, Rec.f2]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
  apply Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
  refine ⟨i, Finset.mem_univ _, ?_⟩
  exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
    ⟨j, Finset.mem_univ _, lt_of_le_of_ne (Complex.normSq_nonneg _)
      (Ne.symm (mt Complex.normSq_eq_zero.mp hj))⟩

theorem kernel_contact7 {A : Witness} (ha : A ∈ ballSet7)
    (v : ProductIndex → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1)
    (hk : A *ᵥ v = 0) : A = complement7 v := by
  obtain ⟨hh, ht, hp⟩ := ha
  have eq : qf A v = 0 := by simp [qf, hk]
  apply sub_eq_zero.mp
  apply zero_of_hs_le (hh.sub (hreal _ (isHermitian_one.sub (proj_herm v))))
  change hs (A - complement7 v) ≤ 0
  rw [distance_complement7 ht v hv, eq]
  linarith

theorem orbit7_is_singular_ball : orbit7 =
    {A ∈ ballSet7 | ∃ v : ProductIndex → ℂ, (∑ i, Complex.normSq (v i)) = 1 ∧
      A *ᵥ v = 0} := by
  ext A
  rw [orbit7_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have he := song_chen v hv
    refine ⟨⟨hreal _ (isHermitian_one.sub (proj_herm v)), he.1, he.2.1.le⟩, v, hv, ?_⟩
    have pv : proj v *ᵥ v = v := by
      have aux : star v ⬝ᵥ v = (1 : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
        norm_cast
        simpa only [Complex.normSq_eq_norm_sq] using hv
      have e : proj v *ᵥ v = (star v ⬝ᵥ v) • v := by
        funext i
        simp only [proj, mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply,
          smul_eq_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e, aux, one_smul]
    rw [complement7, Matrix.smul_mulVec_assoc, Matrix.sub_mulVec, one_mulVec, pv, sub_self, smul_zero]
  · rintro ⟨ha, v, hv, hk⟩
    exact ⟨v, hv, kernel_contact7 ha v hv hk⟩

#print axioms distance_complement7
#print axioms kernel_contact7
#print axioms orbit7_is_singular_ball
end Q
