import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Scalar certificate for the sharpened three-qubit witness bound.
The matrix estimates giving its hypotheses are proved in the research note.
-/

namespace ThreeQubitFullSpace

theorem preconditioned_slice_bound {L m S C : ℝ} (hL : 0 ≤ L)
    (hS : S ≤ 7) (hplain : C ≤ L * S)
    (hweighted : C ≤ L * S - m * (S - 5)) :
    C ≤ max (5 * L) (7 * L - 2 * m) := by
  by_cases hs : S ≤ 5
  · have hn := mul_le_mul_of_nonneg_left hs hL
    exact (show C ≤ 5 * L by linarith only [hplain, hn]).trans (le_max_left _ _)
  · by_cases hml : m ≤ L
    · have hn := mul_nonneg (sub_nonneg.mpr hml) (sub_nonneg.mpr hS)
      exact (show C ≤ 7 * L - 2 * m by nlinarith only [hweighted, hn]).trans
        (le_max_right _ _)
    · have hn := mul_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hml)))
        (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hs)))
      exact (show C ≤ 5 * L by nlinarith only [hweighted, hn]).trans (le_max_left _ _)

private theorem slice_cases {a m C : ℝ}
    (hpre : C ≤ max (5 * (1 + a)) (7 * (1 + a) - 2 * m))
    (hold : a + m + C ≤ 7) :
    C ≤ 7 * (1 + a) - 2 * m ∨ 7 * C ≤ 40 := by
  by_cases hm : m ≤ 1 + a
  · exact Or.inl (by rwa [max_eq_right (by linarith only [hm])] at hpre)
  · have hm' := lt_of_not_ge hm
    rw [max_eq_left (by linarith only [hm'])] at hpre
    exact Or.inr (by linarith only [hold, hpre, hm'])

theorem witness_energy_le {A B C a₁ a₂ a₃ m₁ m₂ m₃ : ℝ}
    (ha : 0 ≤ A) (hA : A = a₁ + a₂ + a₃) (hB : B = m₁ + m₂ + m₃)
    (hEllipsoid : 13 * A + 11 * B + 9 * C ≤ 81)
    (hSector : A + B + 3 * C ≤ 21)
    (h₁ : a₁ + m₁ + C ≤ 7) (h₂ : a₂ + m₂ + C ≤ 7)
    (h₃ : a₃ + m₃ + C ≤ 7)
    (s₁ : C ≤ max (5 * (1 + a₁)) (7 * (1 + a₁) - 2 * m₁))
    (s₂ : C ≤ max (5 * (1 + a₂)) (7 * (1 + a₂) - 2 * m₂))
    (s₃ : C ≤ max (5 * (1 + a₃)) (7 * (1 + a₃) - 2 * m₃)) :
    A + B + C ≤ 313 / 37 := by
  rcases slice_cases s₁ h₁ with hc₁ | hc
  · rcases slice_cases s₂ h₂ with hc₂ | hc
    · rcases slice_cases s₃ h₃ with hc₃ | hc
      · have hnew : -7 * A + 2 * B + 3 * C ≤ 21 := by
          linarith only [hA, hB, hc₁, hc₂, hc₃]
        linarith only [hEllipsoid, hSector, hnew]
      · linarith only [ha, hEllipsoid, hc]
    · linarith only [ha, hEllipsoid, hc]
  · linarith only [ha, hEllipsoid, hc]

theorem purity_arithmetic :
    (1 : ℚ)/8 + 1 / (8 * (313/37)) = 175/1252 ∧
    (19 : ℚ)/136 < 175/1252 ∧ (175 : ℚ)/1252 < 1/7 := by
  norm_num

#print axioms preconditioned_slice_bound
#print axioms witness_energy_le
#print axioms purity_arithmetic

-- a,b,c,d follow binary order on a square face.  E counts the two
-- unordered off-diagonal pairs which differ in both coordinates.
noncomputable def faceCap (a b c d : ℝ) : ℝ :=
  a*d + b*c + (a*b + a*c + b*d + c*d)/2

theorem face_energy_le {a b c d E : ℝ}
    (hrow : E ≤ (a+b)*(c+d)) (hcol : E ≤ (a+c)*(b+d)) :
    E ≤ faceCap a b c d := by
  unfold faceCap
  nlinarith only [hrow, hcol]

-- The eight diagonal entries follow binary order 000,...,111.
-- The six energies are the squared moduli on opposite corners of each face.
theorem three_site_parity_bound
    {a b c d e f g h A₀ A₁ B₀ B₁ C₀ C₁ : ℝ}
    (ha₀ : A₀ ≤ faceCap a b c d) (ha₁ : A₁ ≤ faceCap e f g h)
    (hb₀ : B₀ ≤ faceCap a b e f) (hb₁ : B₁ ≤ faceCap c d g h)
    (hc₀ : C₀ ≤ faceCap a c e g) (hc₁ : C₁ ≤ faceCap b d f h) :
    a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2 + 2*(A₀+A₁+B₀+B₁+C₀+C₁)
      ≤ (a+b+c+d+e+f+g+h)^2 - 2*(a*h+b*g+c*f+d*e) := by
  unfold faceCap at *
  nlinarith only [ha₀, ha₁, hb₀, hb₁, hc₀, hc₁]

#print axioms face_energy_le
#print axioms three_site_parity_bound

end ThreeQubitFullSpace

namespace ThreeQubitFullSpace

/-- Antipodal two-qubit conditional bounds in squared Pauli coordinates.
The signed inner product g cancels. The normalization t is the local Bloch
coordinate in the chosen direction. -/
theorem conditional_axis {c d g t : ℝ}
    (hp : c+d+2*g ≤ 3*(1+t)^2) (hm : c+d-2*g ≤ 3*(1-t)^2) :
    c+d ≤ 3+3*t^2 := by nlinarith only [hp, hm]

theorem conditional_sector {A B C a₁ a₂ a₃ m₁ m₂ m₃ : ℝ}
    (hA : A=a₁+a₂+a₃) (hB : B=m₁+m₂+m₃)
    (h₁ : 3*(A-a₁+m₁)+(B-m₁+C) ≤ 9+3*a₁)
    (h₂ : 3*(A-a₂+m₂)+(B-m₂+C) ≤ 9+3*a₂)
    (h₃ : 3*(A-a₃+m₃)+(B-m₃+C) ≤ 9+3*a₃) :
    3*A+5*B+3*C ≤ 27 := by linarith

/-- The nonnegative linear combination of the three sector deficits. -/
theorem conditional_energy {A B C : ℝ} (he : 13*A+11*B+9*C ≤ 81)
    (hs : A+B+3*C ≤ 21) (hc : 3*A+5*B+3*C ≤ 27) :
    A+B+C ≤ 25/3 := by linarith

theorem conditional_equality {A B C : ℝ} (he : 13*A+11*B+9*C ≤ 81)
    (hs : A+B+3*C ≤ 21) (hc : 3*A+5*B+3*C ≤ 27) (h : A+B+C=25/3) :
    A=1 ∧ B=1 ∧ C=19/3 ∧ 3*A+5*B+3*C=27 := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem conditional_purity :
    (1:ℚ)/8+1/(8*(25/3))=7/50 ∧
    (7:ℚ)/50-175/1252=7/31300 ∧ (1:ℚ)/7-7/50=1/350 := by norm_num

#print axioms conditional_axis
#print axioms conditional_sector
#print axioms conditional_energy
#print axioms conditional_equality
#print axioms conditional_purity

/-- At a maximum under the one-site filters I+sH, H²=I, the odd
coefficient of the cleared Frobenius-ratio inequality must vanish. -/
theorem filter_odd_vanish {d k : ℝ}
    (h : ∀ s : ℝ, 0 ≤ s*(1+s^2)*d+s^2*k) : d=0 := by
  have hk : 0≤k := by nlinarith only [h 1, h (-1)]
  by_contra hd
  have hd0 : d ≠ 0 := hd
  let s := -(k+1)/d
  have he : d^2*(s*(1+s^2)*d+s^2*k) = -(k+1)*(d^2+k+1) := by
    dsimp [s]
    field_simp [hd0]
    ring
  have hl := mul_nonneg (sq_nonneg d) (h s)
  rw [he] at hl
  have hp := mul_pos (show 0<k+1 by linarith) (show 0<d^2+k+1 by nlinarith [sq_nonneg d])
  nlinarith only [hl,hp]

theorem filter_stationary_trace {T U P Q R : ℝ} (ht : 0<T)
    (h : ∀ s : ℝ, T^2*((1+s^2)^2*P+4*s*(1+s^2)*Q+4*s^2*R)
        ≤ P*((1+s^2)*T+2*s*U)^2) : T*Q=P*U := by
  have he : P*T*U-T^2*Q=0 := by
    apply filter_odd_vanish (k := P*U^2-T^2*R)
    intro s
    nlinarith only [h s]
  have hz : T*(P*U-T*Q)=0 := by nlinarith only [he]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left ht.ne')).symm

/-- For an axis with nonnegative local Bloch component the positive
conditional slice already records the loss at a stationary witness. -/
theorem stationary_axis {c d g t E : ℝ} (hp : c+d+2*g ≤ 3*(1+t)^2)
    (hs : 2*g=(E-1)*t) : c+d+(E-7)*t ≤ 3+3*t^2 := by
  nlinarith only [hp, hs]

private theorem loose_root {r a : ℝ} (hr : 0 ≤ r) (ha : a ≤ 1)
    (ha0 : 0 ≤ a) (hs : r^2=3*a) : 19*a ≤ 11*r := by
  by_contra! bad
  have hp := mul_pos (sub_pos.mpr bad) (show 0 < 19*a+11*r by linarith)
  nlinarith only [hp, hs, mul_nonneg ha0 (sub_nonneg.mpr ha), ha0]

private theorem tight_root {r a C : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hs : r^2=3*a) (hC : 25/4 < C) (hc : a+C ≤ 7) :
    2*a ≤ r ∧ (r=2*a → a=0) := by
  have h : 0 < 3-4*a := by linarith
  constructor
  · by_contra! bad
    have hp := mul_pos (sub_pos.mpr bad) (show 0 < 2*a+r by linarith)
    nlinarith only [hp, hs, mul_nonneg ha h.le]
  · intro he
    by_contra hn
    have hp := mul_pos (lt_of_le_of_ne ha (Ne.symm hn)) h
    rw [he] at hs
    nlinarith only [hp, hs]

theorem stationary_energy_strict {A B C a₁ a₂ a₃ m₁ m₂ m₃ r₁ r₂ r₃ : ℝ}
    (hA : A=a₁+a₂+a₃) (hB : B=m₁+m₂+m₃)
    (ha : 0≤a₁ ∧ 0≤a₂ ∧ 0≤a₃) (hu : a₁≤1 ∧ a₂≤1 ∧ a₃≤1)
    (hm : 0≤m₁ ∧ 0≤m₂ ∧ 0≤m₃) (hr : 0≤r₁ ∧ 0≤r₂ ∧ 0≤r₃)
    (hs : r₁^2=3*a₁ ∧ r₂^2=3*a₂ ∧ r₃^2=3*a₃)
    (h₁ : a₁+m₁+C≤7) (h₂ : a₂+m₂+C≤7) (h₃ : a₃+m₃+C≤7)
    (hpre : C ≤ max (5*(1+a₁)) (7*(1+a₁)-2*m₁))
    (hstation : 3*A+5*B+3*C+(A+B+C-7)*(r₁+r₂+r₃)≤27) :
    A+B+C < 8 := by
  rcases ha with ⟨ha₁,ha₂,ha₃⟩
  rcases hu with ⟨hu₁,hu₂,hu₃⟩
  rcases hm with ⟨hm₁,hm₂,hm₃⟩
  rcases hr with ⟨hr₁,hr₂,hr₃⟩
  rcases hs with ⟨hs₁,hs₂,hs₃⟩
  by_contra! bad
  have st : 3*A+5*B+3*C+(r₁+r₂+r₃) ≤27 := by
    have hx := mul_nonneg (show 0 ≤ A+B+C-8 by linarith) (show 0≤r₁+r₂+r₃ by linarith)
    nlinarith only [hx,hstation]
  by_cases hc : C≤25/4
  · have b₁ := loose_root hr₁ hu₁ ha₁ hs₁
    have b₂ := loose_root hr₂ hu₂ ha₂ hs₂
    have b₃ := loose_root hr₃ hu₃ ha₃ hs₃
    linarith
  · have hgt := lt_of_not_ge hc
    obtain ⟨b₁,e₁⟩ := tight_root hr₁ ha₁ hs₁ hgt (show a₁+C≤7 by linarith)
    obtain ⟨b₂,e₂⟩ := tight_root hr₂ ha₂ hs₂ hgt (show a₂+C≤7 by linarith)
    obtain ⟨b₃,e₃⟩ := tight_root hr₃ ha₃ hs₃ hgt (show a₃+C≤7 by linarith)
    have z₁ := e₁ (by linarith)
    have z₂ := e₂ (by linarith)
    have z₃ := e₃ (by linarith)
    have hmval : m₁=1/2 := by linarith
    rw [z₁,hmval] at hpre
    norm_num at hpre
    linarith

theorem purity_from_energy_strict {E : ℝ} (hE : 0 < E) (h8 : E < 8) :
    (9/64 : ℝ) < 1/8 + 1/(8*E) := by
  have hnum : 0 < 8-E := by linarith
  have hden : 0 < 64*E := by positivity
  have hfrac : 0 < (8-E)/(64*E) := div_pos hnum hden
  calc
    (9 : ℝ)/64 < (9 : ℝ)/64 + (8-E)/(64*E) := by linarith
    _ = 1/8 + 1/(8*E) := by field_simp [ne_of_gt hE]; ring

theorem stationary_purity :
    (1:ℚ)/8+1/(8*8)=9/64 ∧ (1:ℚ)/7-9/64=1/448 ∧
    ((9:ℚ)/64-175/1252)/(1/7-175/1252)=119/432 := by norm_num

#print axioms stationary_axis
#print axioms filter_stationary_trace
#print axioms stationary_energy_strict
#print axioms purity_from_energy_strict
#print axioms stationary_purity

/-- A rational lower bound for a square root, with no approximation oracle. -/
private theorem root_ratio {r a k : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hk : 0 ≤ k) (hs : r^2 = 3*a) (hka : k^2*a ≤ 3) : k*a ≤ r := by
  have hp := mul_nonneg ha (sub_nonneg.mpr hka)
  have hsq : (k*a)^2 ≤ r^2 := by nlinarith only [hp, hs]
  exact (sq_le_sq₀ (mul_nonneg hk ha) hr).mp hsq

/-- Quantitative strengthening of stationary_energy_strict under the same hypotheses.
The bound is a rational certificate, not the result of numerical optimization. -/
theorem stationary_energy_quantitative {A B C a₁ a₂ a₃ m₁ m₂ m₃ r₁ r₂ r₃ : ℝ}
    (hA : A=a₁+a₂+a₃) (hB : B=m₁+m₂+m₃)
    (ha : 0≤a₁ ∧ 0≤a₂ ∧ 0≤a₃) (hu : a₁≤1 ∧ a₂≤1 ∧ a₃≤1)
    (hm : 0≤m₁ ∧ 0≤m₂ ∧ 0≤m₃) (hr : 0≤r₁ ∧ 0≤r₂ ∧ 0≤r₃)
    (hs : r₁^2=3*a₁ ∧ r₂^2=3*a₂ ∧ r₃^2=3*a₃)
    (h₁ : a₁+m₁+C≤7) (h₂ : a₂+m₂+C≤7) (h₃ : a₃+m₃+C≤7)
    (hpre : C ≤ max (5*(1+a₁)) (7*(1+a₁)-2*m₁))
    (hstation : 3*A+5*B+3*C+(A+B+C-7)*(r₁+r₂+r₃)≤27) :
    A+B+C < 799/100 := by
  rcases ha with ⟨ha₁, ha₂, ha₃⟩
  rcases hu with ⟨hu₁, hu₂, hu₃⟩
  rcases hm with ⟨hm₁, hm₂, hm₃⟩
  rcases hr with ⟨hr₁, hr₂, hr₃⟩
  rcases hs with ⟨hs₁, hs₂, hs₃⟩
  by_contra! bad
  have st : 3*A+5*B+3*C+(99/100)*(r₁+r₂+r₃) ≤ 27 := by
    have hp := mul_nonneg (show 0 ≤ A+B+C-799/100 by linarith)
      (show 0 ≤ r₁+r₂+r₃ by linarith)
    nlinarith only [hp, hstation]
  have sector : A+B+3*C ≤ 21 := by linarith only [hA, hB, h₁, h₂, h₃]
  by_cases hc₁ : C ≤ 31/5
  · have b₁ := loose_root hr₁ hu₁ ha₁ hs₁
    have b₂ := loose_root hr₂ hu₂ ha₂ hs₂
    have b₃ := loose_root hr₃ hu₃ ha₃ hs₃
    linarith only [st, bad, hc₁, hA, hB, b₁, b₂, b₃, hm₁, hm₂, hm₃]
  have hc₁' : 31/5 < C := lt_of_not_ge hc₁
  by_cases hc₂ : C ≤ 32/5
  · have b₁ := root_ratio hr₁ ha₁ (show (0:ℝ) ≤ 193/100 by norm_num) hs₁
      (show (193/100:ℝ)^2*a₁ ≤ 3 by nlinarith only [h₁, hm₁, hc₁'])
    have b₂ := root_ratio hr₂ ha₂ (show (0:ℝ) ≤ 193/100 by norm_num) hs₂
      (show (193/100:ℝ)^2*a₂ ≤ 3 by nlinarith only [h₂, hm₂, hc₁'])
    have b₃ := root_ratio hr₃ ha₃ (show (0:ℝ) ≤ 193/100 by norm_num) hs₃
      (show (193/100:ℝ)^2*a₃ ≤ 3 by nlinarith only [h₃, hm₃, hc₁'])
    linarith only [st, bad, hc₂, hA, hB, b₁, b₂, b₃, hm₁, hm₂, hm₃]
  have hc₂' : 32/5 < C := lt_of_not_ge hc₂
  have b₁ := root_ratio hr₁ ha₁ (show (0:ℝ) ≤ 11/5 by norm_num) hs₁
    (show (11/5:ℝ)^2*a₁ ≤ 3 by nlinarith only [h₁, hm₁, hc₂'])
  have b₂ := root_ratio hr₂ ha₂ (show (0:ℝ) ≤ 11/5 by norm_num) hs₂
    (show (11/5:ℝ)^2*a₂ ≤ 3 by nlinarith only [h₂, hm₂, hc₂'])
  have b₃ := root_ratio hr₃ ha₃ (show (0:ℝ) ≤ 11/5 by norm_num) hs₃
    (show (11/5:ℝ)^2*a₃ ≤ 3 by nlinarith only [h₃, hm₃, hc₂'])
  have haBig : A ≤ 30/89 := by linarith only [st, sector, bad, hA, b₁, b₂, b₃]
  have c₁ := root_ratio hr₁ ha₁ (show (0:ℝ) ≤ 29/10 by norm_num) hs₁
    (show (29/10:ℝ)^2*a₁ ≤ 3 by nlinarith only [haBig, hA, ha₂, ha₃])
  have c₂ := root_ratio hr₂ ha₂ (show (0:ℝ) ≤ 29/10 by norm_num) hs₂
    (show (29/10:ℝ)^2*a₂ ≤ 3 by nlinarith only [haBig, hA, ha₁, ha₃])
  have c₃ := root_ratio hr₃ ha₃ (show (0:ℝ) ≤ 29/10 by norm_num) hs₃
    (show (29/10:ℝ)^2*a₃ ≤ 3 by nlinarith only [haBig, hA, ha₁, ha₂])
  have haMid : A ≤ 60/871 := by linarith only [st, sector, bad, hA, c₁, c₂, c₃]
  have d₁ := root_ratio hr₁ ha₁ (show (0:ℝ) ≤ 6 by norm_num) hs₁
    (show (6:ℝ)^2*a₁ ≤ 3 by nlinarith only [haMid, hA, ha₂, ha₃])
  have d₂ := root_ratio hr₂ ha₂ (show (0:ℝ) ≤ 6 by norm_num) hs₂
    (show (6:ℝ)^2*a₂ ≤ 3 by nlinarith only [haMid, hA, ha₁, ha₃])
  have d₃ := root_ratio hr₃ ha₃ (show (0:ℝ) ≤ 6 by norm_num) hs₃
    (show (6:ℝ)^2*a₃ ≤ 3 by nlinarith only [haMid, hA, ha₁, ha₂])
  have haSmall : A ≤ 3/197 := by linarith only [st, sector, bad, hA, d₁, d₂, d₃]
  rcases le_max_iff.mp hpre with hleft | hright
  · linarith only [hleft, haSmall, hA, ha₂, ha₃, hc₂']
  · linarith only [hright, haSmall, hA, hB, h₂, h₃, ha₂, ha₃, hc₂', bad]

theorem purity_from_energy_quantitative {E : ℝ} (hE : 0 < E) (hbound : E < 799/100) :
    (899/6392 : ℝ) < 1/8 + 1/(8*E) := by
  have hp : 0 < (799-100*E)/(6392*E) := div_pos (by linarith) (by positivity)
  calc
    (899:ℝ)/6392 < 899/6392 + (799-100*E)/(6392*E) := by linarith
    _ = 1/8 + 1/(8*E) := by field_simp [hE.ne']; ring

theorem quantitative_purity_arithmetic :
    (1:ℚ)/8+1/(8*(799/100))=899/6392 ∧
    (899:ℚ)/6392-9/64=1/51136 ∧
    (1:ℚ)/7-899/6392=99/44744 ∧
    1-((1:ℚ)/7-899/6392)/(1/7-9/64)=7/799 := by norm_num

#print axioms stationary_energy_quantitative
#print axioms purity_from_energy_quantitative
#print axioms quantitative_purity_arithmetic

end ThreeQubitFullSpace

