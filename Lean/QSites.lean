import QThree
open Matrix ThreeQubitMatrixBridge ThreeQubitPauliCoordinates
noncomputable section
namespace Q
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Regular (P : Set (ι → ℂ)) : Prop where
  closed : IsClosed P
  nontriv : ∃ v ∈ P, v ≠ 0
  scale : ∀ (a : ℂ) (v : ι → ℂ), v ∈ P → a • v ∈ P

theorem regular0 : Regular (Set.univ : Set (Fin 2 → ℂ)) :=
  ⟨isClosed_univ, ⟨1, Set.mem_univ _, one_ne_zero⟩, fun _ _ _ => Set.mem_univ _⟩

theorem Regular.add {P : Set (ι → ℂ)} (h : Regular P) : Regular (extend P) := by
  obtain ⟨u, hu, hn⟩ := h.nontriv
  constructor
  · have he : extend P = {v : Fin 2 × ι → ℂ |
        (∀ i : Fin 2, (fun j => v (i,j)) ∈ P) ∧
        ∀ a b : Fin 2, ∀ j k : ι, v (a,j)*v (b,k) = v (a,k)*v (b,j)} := by
      ext v
      constructor
      · rintro ⟨x,y,hy,rfl⟩
        exact ⟨fun i => h.scale (x i) y hy, fun a b j k => by ring⟩
      · rintro ⟨hr,hd⟩
        by_cases hv : v = 0
        · exact ⟨0,u,hu,by rw [hv]; funext i; simp⟩
        obtain ⟨⟨b,k⟩,hk⟩ := Function.ne_iff.mp hv
        change v (b,k) ≠ 0 at hk
        refine ⟨fun i => v (i,k)/v (b,k), _, hr b, ?_⟩
        funext ⟨a,j⟩
        change v (a,j) = v (a,k)/v (b,k)*v (b,j)
        rw [div_mul_eq_mul_div,eq_div_iff hk]
        exact hd a b j k
    rw [he,Set.setOf_and]
    apply IsClosed.inter
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun i => h.closed.preimage (show Continuous
        (fun v : Fin 2 × ι → ℂ => fun j => v (i,j)) by fun_prop)
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun j =>
        isClosed_iInter fun k => isClosed_eq (by fun_prop) (by fun_prop)
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact ⟨fun p => 1 * u p.2, ⟨fun _ => 1, u, hu, rfl⟩, fun eq => hi
      (by simpa using congrFun eq (0,i))⟩
  · rintro a v ⟨x,y,hy,rfl⟩
    exact ⟨a • x,y,hy,by funext i; simp [mul_assoc]⟩

theorem Regular.comp {P : Set (ι → ℂ)} (h : Regular P) :
    IsCompact {v ∈ P | tr (proj v) = 1} := by
  have id (v : ι → ℂ) : tr (proj v) = ∑ i, ‖v i‖ ^2 := by
    rw [tr,proj_trace,Complex.ofReal_re];simp [Complex.normSq_eq_norm_sq]
  simp_rw [id]
  apply (isCompact_closedBall (0 : ι → ℂ) 1).of_isClosed_subset
  · exact h.closed.inter (isClosed_eq (by fun_prop) continuous_const)
  · rintro v ⟨_,hv⟩
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)]
    intro i
    have hx := Finset.single_le_sum (f:=fun j => ‖v j‖^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hv] at hx
    change ‖v i‖^2 ≤ 1 at hx
    nlinarith [sq_nonneg (‖v i‖-1)]

theorem reg3 : Regular P3 := regular0.add.add
theorem reg4 : Regular P4 := reg3.add
