import QGeometry
open Matrix ThreeQubitMatrixBridge ThreeQubitPauliCoordinates
noncomputable section
namespace Q
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped ComplexOrder

def swap0 : Witness := fun i j =>
  if i.2.2 = 0 ∧ j = (i.2.1,i.1,0) then 1 else 0

theorem swap_h : swap0.IsHermitian := by
  apply Matrix.IsHermitian.ext
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩
  simp [swap0,Prod.ext_iff,eq_comm,and_comm,and_left_comm,and_assoc]

theorem swap_t : tr swap0 = 2 := by
  simp only [tr,trace,diag_apply,Fintype.sum_prod_type,Fin.sum_univ_two];norm_num [swap0]
theorem swap_s : hs swap0 = 4 := by
  rw [Rec.hs_eq swap_h]
  simp only [Rec.f2,Fintype.sum_prod_type,Fin.sum_univ_two];norm_num [swap0,Prod.ext_iff]

theorem swap_form (v : ProductIndex → ℂ) :
    qf swap0 v = (∑ i : Fin 2, ∑ j : Fin 2, star (v (i,j,0))*v (j,i,0) : ℂ).re := by
  simp [qf,dotProduct,mulVec,swap0,ite_mul,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem swap_bp : BP P3 swap0 := by
  refine oldBP.mpr ⟨swap_h,fun x y z => ?_⟩
  change 0 ≤ qf swap0 (productVector x y z)
  rw [swap_form]
  let a := star (x 0) * y 0 + star (x 1) * y 1
  have e : (∑ i : Fin 2, ∑ j : Fin 2, star (productVector x y z (i,j,0)) *
      productVector x y z (j,i,0)) = (a*z 0) * star (a*z 0) := by
    simp only [Fin.sum_univ_two,productVector,a,star_add,StarMul.star_mul,star_star]
    ring
  rw [e,Complex.star_def, Complex.mul_conj,Complex.ofReal_re]
  exact Complex.normSq_nonneg _

theorem swap_le (v : ProductIndex → ℂ) : qf swap0 v ≤ tr (proj v) := by
  rw [swap_form,tr,proj_trace,Complex.ofReal_re]
  have diag (a : ℂ) : (star a * a).re = Complex.normSq a := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
  have pair (a b : ℂ) : (star a * b).re + (star b * a).re ≤
      Complex.normSq a + Complex.normSq b := by
    simp [Complex.normSq_apply]
    nlinarith [sq_nonneg (a.re-b.re),sq_nonneg (a.im-b.im)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two,Complex.add_re,diag]
  linarith only [pair (v (0,1,0)) (v (1,0,0)), Complex.normSq_nonneg (v (0,0,1)),
    Complex.normSq_nonneg (v (0,1,1)), Complex.normSq_nonneg (v (1,0,1)),
    Complex.normSq_nonneg (v (1,1,1))]

def K3 : Witness := 1 + (-4:ℝ) • swap0
theorem K3_herm : K3.IsHermitian := isHermitian_one.add (hreal _ swap_h)
theorem K3_tr : tr K3 = 0 := by rw [K3,tadd,tsmul,traceId,dim3,swap_t];norm_num
theorem K3_hs : hs K3 = 56 := by
  rw [K3,expandHs,squareId,dim3,one_mul,swap_t,swap_s];norm_num
theorem K3_bp : BP P3 (1-K3) := by
  refine ⟨isHermitian_one.sub K3_herm,fun v hv => ?_⟩
  rw [← qproj,K3,Matrix.sub_mul,tsub,Matrix.add_mul,tadd,Matrix.smul_mul,tsmul,qproj swap0]
  linarith [swap_bp.2 v hv]
theorem K3_lower (v : ProductIndex → ℂ) : -3 * tr (proj v) ≤ tr (K3 * proj v) := by
  rw [K3,Matrix.add_mul,tadd,one_mul,Matrix.smul_mul,tsmul,qproj]
  linarith only [swap_le v]
