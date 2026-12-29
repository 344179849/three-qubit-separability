import QGeometry
import QBip
import Main

/-! Normalized hyperplane projectors. All sizes use Q.Sep, the convex hull
of trace-one projectors onto pure products. For 4+k qubits the first
four bit indices are encoded in Fin 16, as in Rank15. -/
noncomputable section
open Matrix ThreeQubitMatrixBridge
open scoped ComplexConjugate
namespace OrbitThreshold
open Q
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def flat (v : ι → ℂ) : Mat ι :=
  (1 / (dimR ι - 1) : ℝ) • ((1 : Mat ι) - proj v)
def Universal (T : Set (ι → ℂ)) : Prop :=
  ∀ v : ι → ℂ, (∑ i, Complex.normSq (v i)) = 1 → Sep T (flat v)

theorem two : Universal (bip (Fin 2) (Fin 2)) := by
  intro v hv
  have hp : tr (proj v) = 1 := by rw [tr, proj_trace, Complex.ofReal_re, hv]
  have hd : dimR (Fin 2 × Fin 2) = 4 := by norm_num [dimR]
  apply bip_sep (hreal _ (isHermitian_one.sub (proj_herm v)))
  · rw [tsmul, tsub, hp, traceId, hd]
    norm_num
  · rw [hsm, sub_eq_add_neg (1 : Q.Mat _) (proj v), ← neg_one_smul ℝ (proj v), expandHs,
      squareId, one_mul, Q.rank_one, hp, hd]
    norm_num

theorem three : Universal P3 := by
  intro v hv
  unfold flat
  rw [dim3, show (8:ℝ)-1 = 7 by norm_num]
  exact (song_chen v hv).2.2.1

abbrev J (k : ℕ) := Rank15.Ix × Rank15.Tail k
def products (k : ℕ) : Set (J k → ℂ) :=
  {v | ∃ u : Rank15.V, Rank15.Atom u ∧ ∃ f : Fin k → Rank15.Site,
    ∀ i, v i = u i.1 * ∏ t, f t (i.2 t)}
def padded (k : ℕ) (x : J k) : ℂ := if x.2 = 0 then Rank15.psi x.1 else 0

theorem padded_unit (k : ℕ) : ∑ i, Complex.normSq (padded k i) = 1 := by
  rw [Fintype.sum_prod_type]
  simp [padded, apply_ite Complex.normSq, Complex.normSq_eq_norm_sq, Rank15.unitPsi]

def slice {k : ℕ} (A : Mat (J k)) : Rank15.Mat := fun i j => A (i,0) (j,0)

theorem slice_sep {k : ℕ} {A : Mat (J k)} (ha : Sep (products k) A) :
    Rank15.FullySeparable (slice A) := by
  suffices h : convexHull ℝ (pureSet (products k)) ⊆
      {X | Rank15.FullySeparable (slice X)} from h ha
  apply convexHull_min
  · rintro X ⟨v, ⟨u, hu, f, hf⟩, rfl, _⟩
    let c : ℂ := ∏ t, f t 0
    have e : slice (proj v) = Rank15.op (fun i => c * u i) := by
      funext i j
      simp only [slice, proj, vecMulVec_apply, Pi.star_apply, Complex.star_def,
        hf, Rank15.op, c, Pi.zero_apply]
      simp only [mul_comm]
    change Rank15.FullySeparable (slice (proj v))
    rw [e]
    exact Rank15.single (Rank15.ascale hu c)
  · intro X hx Y hy b c hb hc _
    change Rank15.FullySeparable (slice (b • X + c • Y))
    convert Rank15.plus (Rank15.scale hx b hb) (Rank15.scale hy c hc) using 1


theorem fails (k : ℕ) : ¬ Sep (products k) (flat (padded k)) := by
  intro h
  have hd : 0 < dimR (J k) - 1 := by
    have ht : 0 < Fintype.card (Rank15.Tail k) := Fintype.card_pos
    simp only [dimR, J, Fintype.card_prod, Rank15.Ix, Fintype.card_fin, Nat.cast_mul]
    have hh : (1:ℝ) ≤ Fintype.card (Rank15.Tail k) := by exact_mod_cast ht
    norm_num at hh ⊢
    linarith
  apply Rank15.full_failure
  convert Rank15.scale (slice_sep h) _ hd.le using 1
  funext i j
  rw [Rank15.projector]
  simp only [slice, flat, Matrix.smul_apply, Complex.real_smul, Matrix.sub_apply,
    Matrix.one_apply, proj, vecMulVec_apply, Pi.star_apply, Complex.star_def,
    padded, if_true, Prod.mk.injEq, and_true, Rank15.id16, Rank15.op,
    Complex.ofReal_div, Complex.ofReal_one]
  rw [← mul_assoc, mul_one_div_cancel (Complex.ofReal_ne_zero.mpr hd.ne'), one_mul]


/-- Failure persists at positive eigenvalue epsilon in the missing
direction. The normalization factor can be any positive scalar.
The numerical interval in this lemma is a sufficient one only. -/
def softened (k : ℕ) (ε c : ℝ) : Mat (J k) :=
  c • ((1 : Mat (J k)) - (1-ε : ℝ) • proj (padded k))

theorem robust (k : ℕ) (ε c : ℝ) (hc : 0 < c)
    (he' : ε ≤ 1 / 100000000) :
    ¬ Sep (products k) (softened k ε c) := by
  intro h
  have hs := Rank15.scale (slice_sep h) c⁻¹ (by positivity)
  have eq : (fun i j => (↑(c⁻¹):ℂ) * slice (softened k ε c) i j) =
      (fun i j => (↑(1-ε : ℝ):ℂ) * Rank15.P i j + (ε:ℂ) * Rank15.id16 i j) := by
    funext i j
    simp only [slice, softened, Matrix.smul_apply, Complex.real_smul, Matrix.sub_apply,
      Matrix.one_apply, proj, vecMulVec_apply, Pi.star_apply, Complex.star_def,
      padded, if_true, Prod.mk.injEq, and_true, Rank15.projector, Rank15.id16, Rank15.op,
      Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one]
    rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'), one_mul]
    ring
  rw [eq] at hs
  have hn := Rank15.cost_nonneg hs
  rw [Rank15.cost_linear, Rank15.costP, Rank15.exact_values.2] at hn
  linarith

#print axioms robust

/-- The argument is the number of qubits in excess of two. -/
def onRegister : ℕ → Prop
  | 0 => Universal (bip (Fin 2) (Fin 2))
  | 1 => Universal P3
  | k+2 => Universal (products k)

theorem cutoff (n : ℕ) (hn : 2 ≤ n) : onRegister (n-2) ↔ n ≤ 3 := by
  match n with
  | 0 | 1 => omega
  | 2 => exact iff_of_true two (by decide)
  | 3 => exact iff_of_true three (by decide)
  | k+4 =>
    change Universal (products k) ↔ k+4 ≤ 3
    exact iff_of_false (fun h => fails k (h _ (padded_unit k))) (by omega)

#print axioms two
#print axioms three
#print axioms padded_unit
#print axioms slice_sep
#print axioms fails
#print axioms cutoff
end OrbitThreshold
