module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.Specification
public import TruthMines.Core.NumberTheory.Transcendence.Shared.Wave
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
/-! # The genuine rank-one initial value for the real Stade recursion -/
@[expose] public section
noncomputable section
open Set Matrix MeasureTheory
open TruthMines.Core.LinearAlgebra TruthMines.Core.LinearAlgebra.GeneralLinear
open scoped BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false

private instance oneNoPositiveRoot : IsEmpty (Unitriangular.UpperIndex 1) :=
  ⟨fun p=>p.2.ne (Subsingleton.elim _ _)⟩

theorem sphericalWhittaker_rankOne (a:Fin 1→ℂ)(g:Gn 1 ℝ):
    sphericalWhittaker a g=sphericalVector a g:=by
  have w:Gn.w0 1 ℝ=1:=by
    rw [Gn.w0,show (Fin.revPerm (n:=1))=1 from Subsingleton.elim _ _,map_one]
  have u (x:UpperCoordinates 1): rootChart 1 x=1:=
    (rootChart 1).symm.injective (Subsingleton.elim _ _)
  unfold sphericalWhittaker sphericalJacquet
  rw [Fintype.prod_empty,one_mul]
  simp only [jacquetIntegrand,u,w,Subgroup.coe_one,one_mul,map_one,inv_one,Circle.coe_one,mul_one]
  rw [Measure.volume_pi_eq_dirac (0:UpperCoordinates 1)]
  simp

private theorem exp_cpow_real (t:ℝ)(s:ℂ):
    ((Real.exp t:ℝ):ℂ)^s=Complex.exp ((t:ℂ)*s):=by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)),
    ←Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp]

theorem sphericalWhittaker_rankOne_logTorus (a:Fin 1→ℂ)(t:Fin 1→ℝ):
    sphericalWhittaker a (logTorus t)=Complex.exp ((t 0:ℂ)*a 0):=by
  rw [sphericalWhittaker_rankOne]
  have ht:((logTorus t).val).IsUpperTriangular:=by
    intro i j h;exact False.elim (h.ne (Subsingleton.elim _ _))
  have e:=sphericalVector_left_upper a (logTorus t) 1 ht
  rw [mul_one,sphericalVector_one,mul_one,Fin.prod_univ_one] at e
  rw [e]
  have ev:(logTorus t).val 0 0=Real.exp (t 0):=by
    change (Gn.diag _).val 0 0=_
    rw [Gn.val_diag,Matrix.diagonal_apply_eq]
    change Real.exp (∑j∈Finset.Ici (0:Fin 1),t j)=_
    simp
  have d:rootShift (0:Fin 1)=0:=by norm_num [rootShift]
  rw [ev,abs_of_pos (Real.exp_pos _),d,add_zero,exp_cpow_real]

/-- The logarithmic Mellin density. There is no total-integral convention
in the convergence assertion below. -/
def logGaussianDensity (s:ℂ)(t:ℝ):ℂ :=
  Complex.exp ((t:ℂ)*s)*(Real.exp (-Real.pi*(Real.exp t)^2):ℂ)

private theorem exp_substitution (s:ℂ)(t:ℝ):
    |Real.exp t| • (((Real.exp t:ℝ):ℂ)^(s-1)*(Real.exp (-Real.pi*(Real.exp t)^2):ℂ))=
    logGaussianDensity s t:=by
  rw [abs_of_pos (Real.exp_pos t),Complex.real_smul,←mul_assoc]
  have nz:((Real.exp t:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have H: ((Real.exp t:ℝ):ℂ)*((Real.exp t:ℝ):ℂ)^(s-1)=((Real.exp t:ℝ):ℂ)^s:=by
    nth_rw 1 [← Complex.cpow_one ((Real.exp t:ℝ):ℂ)]
    rw [←Complex.cpow_add _ _ nz];congr 1;ring
  rw [H,exp_cpow_real];rfl

private theorem positiveGaussian_integrable {s:ℂ}(hs:0<s.re):
    IntegrableOn (fun x:ℝ=>(x:ℂ)^(s-1)*(Real.exp (-Real.pi*x^2):ℂ)) (Ioi 0):=by
  have h:=integrableOn_rpow_mul_exp_neg_mul_sq Real.pi_pos (s:=s.re-1) (by linarith)
  have hm:AEStronglyMeasurable (fun x:ℝ=>(x:ℂ)^(s-1)*(Real.exp (-Real.pi*x^2):ℂ))
      (volume.restrict (Ioi 0)):=by fun_prop
  refine (integrable_norm_iff hm).mp (h.congr ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  simp

theorem integrable_logGaussian {s:ℂ}(hs:0<s.re):Integrable (logGaussianDensity s):=by
  have ee:=positiveGaussian_integrable hs
  have im:Real.exp '' (univ:Set ℝ)=Ioi 0:=by simp [Real.range_exp]
  rw [←im] at ee
  have h:=(integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun x _=>(Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn _).mp ee
  simpa only [exp_substitution, integrableOn_univ] using h

theorem twice_logGaussian {s:ℂ}(hs:0<s.re):
    2*(∫t:ℝ,logGaussianDensity s t)=Complex.Gammaℝ s:=by
  have h:=integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _=>(Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
    (fun x:ℝ=>(x:ℂ)^(s-1)*(Real.exp (-Real.pi*x^2):ℂ))
  simp only [image_univ,Real.range_exp,exp_substitution,setIntegral_univ] at h
  rw [←h,TruthMines.Core.NumberTheory.Transcendence.Wave.radial_gaussian_mellin Real.pi_pos hs,
    Complex.Gammaℝ_def,neg_div]

private theorem rankOne_kernel (a b:Fin 1→ℂ)(s:ℂ)(t:Fin 1→ℝ):
    equalRankKernel (fun _=>sphericalWhittaker) a b s t=logGaussianDensity (s+a 0+b 0) (t 0):=by
  unfold equalRankKernel rootHaarWeight logGaussianDensity
  dsimp only
  rw [sphericalWhittaker_rankOne_logTorus,sphericalWhittaker_rankOne_logTorus,Fin.sum_univ_one]
  simp only [Nat.cast_one,Fin.val_zero,Nat.cast_zero,zero_add,sub_self,sub_zero,one_mul,
    show Fin.last 0=(0:Fin 1) from rfl]
  rw [show (s:ℂ)*(t 0:ℂ)=(t 0:ℂ)*s by ring]
  rw [mul_right_comm _ (Real.exp _:ℂ),←Complex.exp_add,←Complex.exp_add]
  congr 2;ring

theorem stade_rankOne (a b:Fin 1→ℂ)(s:ℂ)(hs:0<(s+a 0+b 0).re):
    Integrable (equalRankKernel (fun _=>sphericalWhittaker) a b s) ∧
    2*(∫t:Fin 1→ℝ,equalRankKernel (fun _=>sphericalWhittaker) a b s t)=
      realRankinFactor a b s:=by
  have H:=volume_preserving_funUnique (Fin 1) ℝ
  let e:=MeasurableEquiv.funUnique (Fin 1) ℝ
  have hk:equalRankKernel (fun _=>sphericalWhittaker) a b s=
    logGaussianDensity (s+a 0+b 0) ∘ e:=by
      funext t
      exact rankOne_kernel a b s t
  rw [hk]
  constructor
  · exact (H.integrable_comp_emb e.measurableEmbedding).mpr (integrable_logGaussian hs)
  · change 2*(∫t:Fin 1→ℝ,logGaussianDensity (s+a 0+b 0) (e t))=_
    have ih : (∫t:Fin 1→ℝ,logGaussianDensity (s+a 0+b 0) (e t))=∫v:ℝ,logGaussianDensity (s+a 0+b 0) v :=
      H.integral_comp e.measurableEmbedding (logGaussianDensity (s+a 0+b 0))
    rw [ih,twice_logGaussian hs]
    simp [realRankinFactor]

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.stade_rankOne
