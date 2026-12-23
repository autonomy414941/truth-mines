module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GenuineConvergence
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
/-! # The Gaussian Fourier step in real Godement propagation

This computes the original Gaussian of an actual scaled upper unipotent
matrix, against its actual standard generic character. Dropping the final
constant diagonal row gives the rectangular integral in Ishii--Miyazaki,
Appendix (A.1). -/
@[expose] public section
noncomputable section
open MeasureTheory Matrix
open TruthMines.Core.LinearAlgebra TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open scoped BigOperators Matrix
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

def rootFrequency (p:Unitriangular.UpperIndex n):ℝ:=if IsSimpleRoot p.val.1 p.val.2 then 1 else 0
def scaledUnipotent (l r:Fin n→ℝ)(x:UpperCoordinates n):Matrix (Fin n) (Fin n) ℝ:=
  Matrix.diagonal l*(rootChart n x).val.val*Matrix.diagonal r
def matrixGaussian {ι κ:Type*}[Fintype ι][Fintype κ](M:Matrix ι κ ℝ):ℂ:=
  (Real.exp (-Real.pi*(∑i,∑j,(M i j)^2)):ℂ)

private theorem sum_upper (F:Fin n×Fin n→ℝ):
    (∑p:Unitriangular.UpperIndex n,F p.val)=
    ∑i:Fin n,∑j:Fin n,if i<j then F (i,j) else 0:=by
  classical
  let s:Finset (Fin n×Fin n):=Finset.univ.filter (fun p=>p.1<p.2)
  have h:∀p:Fin n×Fin n,p∈s ↔ p.1<p.2:=by simp [s]
  rw [←Finset.sum_subtype s h F]
  simp only [s,Finset.sum_filter,Fintype.sum_prod_type]

theorem simpleRootSum_coordinates (x:UpperCoordinates n):
    StandardCharacter.simpleRootSum (rootChart n x)=∑p:Unitriangular.UpperIndex n,rootFrequency p*x p:=by
  let U:=(rootChart n x).val.val
  let F:Fin n×Fin n→ℝ:=fun p=>if IsSimpleRoot p.1 p.2 then U p.1 p.2 else 0
  have e:(∑p:Unitriangular.UpperIndex n,rootFrequency p*x p)=∑p:Unitriangular.UpperIndex n,F p.val:=by
    apply Finset.sum_congr rfl;intro p _
    by_cases h:IsSimpleRoot p.val.1 p.val.2 <;> simp [rootFrequency,F,U,h,rootChart_apply_entry]
  rw [e,sum_upper]
  unfold StandardCharacter.simpleRootSum StandardCharacter.simpleRootPairs
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  by_cases h:IsSimpleRoot i j
  · simp [F,U,h,h.lt]
  · simp [F,h]

theorem scaledUnipotent_energy (l r:Fin n→ℝ)(x:UpperCoordinates n):
    (∑i,∑j,(scaledUnipotent l r x i j)^2)=
    (∑i,(l i*r i)^2)+∑p:Unitriangular.UpperIndex n,((l p.val.1*r p.val.2)*x p)^2:=by
  let U:=(rootChart n x).val.val
  let F:Fin n×Fin n→ℝ:=fun p=>(l p.1*r p.2*U p.1 p.2)^2
  have er:(∑p:Unitriangular.UpperIndex n,((l p.val.1*r p.val.2)*x p)^2)=∑p:Unitriangular.UpperIndex n,F p.val:=by
    apply Finset.sum_congr rfl;intro p _
    simp [F,U,rootChart_apply_entry]
  rw [er,sum_upper,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _
  calc
    _=∑j:Fin n,((if i=j then (l i*r i)^2 else 0)+(if i<j then F (i,j) else 0)):=by
      apply Finset.sum_congr rfl;intro j _
      rw [scaledUnipotent,Matrix.mul_diagonal,Matrix.diagonal_mul]
      change (l i*U i j*r j)^2=_
      rcases lt_trichotomy i j with h|h|h
      · simp [F,h,h.ne];ring
      · subst j
        have d:U i i=1:=(Unitriangular.ofUpper x).diag_one i
        simp [d]
      · have v:U i j=0:=(Unitriangular.ofUpper x).below_diag_zero h
        simp [v,h.not_gt,h.ne']
    _=_:=by simp [Finset.sum_add_distrib]

def rootGaussianKernel (w ξ x:UpperCoordinates n):ℂ:=
  Complex.exp (-(∑p:Unitriangular.UpperIndex n,(Real.pi:ℂ)*(w p:ℂ)^2*(x p:ℂ)^2)+
    (∑p:Unitriangular.UpperIndex n,(-2*(Real.pi:ℂ)*Complex.I*(ξ p:ℂ))*(x p:ℂ)))

private theorem gaussianRoot_factor {w:ℝ}(hw:0<w)(ξ:ℝ):
    ((Real.pi:ℂ)/((Real.pi:ℂ)*(w:ℂ)^2))^(1/2:ℂ)*
      Complex.exp ((-2*(Real.pi:ℂ)*Complex.I*(ξ:ℂ))^2/(4*((Real.pi:ℂ)*(w:ℂ)^2)))=
    (w:ℂ)⁻¹*(Real.exp (-Real.pi*(ξ/w)^2):ℂ):=by
  have np:(Real.pi:ℂ)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have nw:(w:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hw.ne'
  have poweq: (((Real.pi:ℂ)/((Real.pi:ℂ)*(w:ℂ)^2))^(1/2:ℂ))=(w:ℂ)⁻¹:=by
    rw [show (Real.pi:ℂ)/((Real.pi:ℂ)*(w:ℂ)^2)=((w⁻¹^2:ℝ):ℂ) by
      push_cast;field_simp [np,nw]]
    rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,←Complex.ofReal_cpow (sq_nonneg _) _,
      ←Real.sqrt_eq_rpow,Real.sqrt_sq_eq_abs,abs_of_pos (inv_pos.mpr hw),Complex.ofReal_inv]
  rw [poweq,Complex.ofReal_exp]
  congr 2
  push_cast
  field_simp [np,nw]
  ring_nf
  rw [Complex.I_sq];ring

theorem rootGaussianKernel_integral (w ξ:UpperCoordinates n)(hw:∀p,0<w p):
    Integrable (rootGaussianKernel w ξ) ∧
    (∫x:UpperCoordinates n,rootGaussianKernel w ξ x)=
      ∏p,(w p:ℂ)⁻¹*(Real.exp (-Real.pi*(ξ p/w p)^2):ℂ):=by
  let b:=fun p:Unitriangular.UpperIndex n=>(Real.pi:ℂ)*(w p:ℂ)^2
  let c:=fun p:Unitriangular.UpperIndex n=>-2*(Real.pi:ℂ)*Complex.I*(ξ p:ℂ)
  have hp (p):0<(b p).re:=by
    change 0<((Real.pi:ℂ)*(w p:ℂ)^2).re
    rw [←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re];exact mul_pos Real.pi_pos (sq_pos_of_pos (hw p))
  constructor
  · exact GaussianFourier.integrable_cexp_neg_sum_mul_add hp c
  · change (∫v:UpperCoordinates n,Complex.exp (-(∑p,b p*(v p:ℂ)^2)+∑p,c p*(v p:ℂ)))=_
    rw [GaussianFourier.integral_cexp_neg_sum_mul_add hp c]
    apply Finset.prod_congr rfl;intro p _
    exact gaussianRoot_factor (hw p) _

private theorem gaussian_character_split (l r:Fin n→ℝ)(x:UpperCoordinates n):
    matrixGaussian (scaledUnipotent l r x)*((realGenericCharacter n (rootChart n x))⁻¹:Circle)=
    (Real.exp (-Real.pi*∑i,(l i*r i)^2):ℂ)*
      rootGaussianKernel (fun p=>l p.val.1*r p.val.2) rootFrequency x:=by
  unfold matrixGaussian rootGaussianKernel
  rw [scaledUnipotent_energy]
  change (Real.exp _:ℂ)*((Real.fourierChar (StandardCharacter.simpleRootSum (rootChart n x)))⁻¹:Circle)=_
  simp only [←AddChar.map_neg_eq_inv,Real.fourierChar_apply,simpleRootSum_coordinates,
    Complex.ofReal_exp,←Complex.exp_add]
  congr 1
  push_cast
  simp only [mul_add,neg_mul,Finset.mul_sum,Finset.sum_mul,←Finset.sum_neg_distrib]
  ring_nf
  try simp only [Finset.sum_mul]
  try ring

/-- All positive diagonal scales and all ranks. This is the actual Gaussian
integral against the spherical Whittaker character, with its full Jacobian
and the Gaussian decay in adjacent diagonal quotients. -/
theorem godement_scaled_unipotent (l r:Fin n→ℝ)(hl:∀i,0<l i)(hr:∀i,0<r i):
    let f:=fun x:UpperCoordinates n=>
      matrixGaussian (scaledUnipotent l r x)*((realGenericCharacter n (rootChart n x))⁻¹:Circle)
    Integrable f ∧ (∫x:UpperCoordinates n,f x)=
      (Real.exp (-Real.pi*∑i,(l i*r i)^2):ℂ)*
      ∏p:Unitriangular.UpperIndex n,((l p.val.1*r p.val.2:ℝ):ℂ)⁻¹*
        (Real.exp (-Real.pi*(rootFrequency p/(l p.val.1*r p.val.2))^2):ℂ):=by
  dsimp only
  let w:UpperCoordinates n:=fun p=>l p.val.1*r p.val.2
  have H:=rootGaussianKernel_integral w rootFrequency (fun p=>mul_pos (hl _) (hr _))
  simp_rw [gaussian_character_split]
  exact ⟨H.1.const_mul _,by rw [integral_const_mul,H.2]⟩

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.godement_scaled_unipotent
