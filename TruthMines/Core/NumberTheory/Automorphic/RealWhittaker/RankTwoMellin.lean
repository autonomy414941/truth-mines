module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.JacquetGaussian
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.RankOne
/-! # Adjacent real rank two: Mellin evaluation of the actual Jacquet integral -/
@[expose] public section
noncomputable section
open Set MeasureTheory Matrix
open TruthMines.Core.LinearAlgebra TruthMines.Core.LinearAlgebra.GeneralLinear
open scoped BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false

/-- The two additive Gaussians after the determinant-two logarithmic shear. -/
def shearGaussian (z w:ℂ)(p:ℝ×ℝ):ℂ :=
  logGaussianDensity z (p.1+p.2/2)*logGaussianDensity w ((-1/2:ℝ)*p.2)

theorem shearGaussian_integrable {z w:ℂ}(hz:0<z.re)(hw:0<w.re):
    Integrable (shearGaussian z w) ((volume:Measure ℝ).prod volume):=by
  have hm:Continuous (shearGaussian z w):=by unfold shearGaussian logGaussianDensity;fun_prop
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  constructor
  · apply Filter.Eventually.of_forall;intro h
    change Integrable (fun y:ℝ=>logGaussianDensity z (y+h/2)*logGaussianDensity w ((-1/2:ℝ)*h))
    exact ((integrable_logGaussian hz).comp_add_right (h/2)).mul_const (logGaussianDensity w ((-1/2:ℝ)*h))
  · have h:=((integrable_logGaussian hw).comp_mul_left' (R:=(-1/2:ℝ)) (by norm_num)).norm
    refine (h.const_mul (∫y:ℝ,‖logGaussianDensity z y‖)).congr ?_
    apply Filter.Eventually.of_forall;intro u
    simp only [shearGaussian,norm_mul,integral_mul_const]
    rw [integral_add_right_eq_self (fun y:ℝ=>‖logGaussianDensity z y‖)]

theorem shearGaussian_integral {z w:ℂ}(hz:0<z.re)(hw:0<w.re):
    2*(∫y:ℝ,∫h:ℝ,shearGaussian z w (y,h))=Complex.Gammaℝ z*Complex.Gammaℝ w:=by
  have hu:=shearGaussian_integrable hz hw
  rw [integral_integral_swap (f:=fun y h=>shearGaussian z w (y,h)) hu]
  simp only [shearGaussian,integral_mul_const,integral_add_right_eq_self]
  rw [integral_const_mul,Measure.integral_comp_mul_left,Complex.real_smul,
    show |(-1/2:ℝ)⁻¹|=2 by norm_num,Complex.ofReal_ofNat]
  rw [←twice_logGaussian hz,←twice_logGaussian hw]
  ring

private theorem exp_square_add_half (y h:ℝ):
    (Real.exp (y+h/2))^2=(Real.exp y)^2*Real.exp h:=by
  rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add]
  congr 1;push_cast;ring

private theorem exp_square_neg_half (h:ℝ):
    (Real.exp ((-1/2:ℝ)*h))^2=(Real.exp h)⁻¹:=by
  rw [←Real.exp_nat_mul,←Real.exp_neg]
  congr 1;push_cast;ring

private theorem weightedLogJacquet (a:Fin 2→ℂ)(c:ℂ)(y h:ℝ):
    ((Real.exp y:ℝ):ℂ)^(a 0+1/2)*
      (|Real.exp h| • ((((Real.exp h:ℝ):ℂ)^(rankTwoExponent a-1))*
        (Real.exp (-(Real.pi*(Real.exp y)^2)*Real.exp h):ℂ)*
        (((((Real.exp h:ℝ):ℂ)^(1/2:ℂ))⁻¹)*Complex.exp (-(Real.pi:ℂ)/Real.exp h))))*
      Complex.exp ((y:ℂ)*c)=
      shearGaussian (c+1/2+a 0) (c+1/2+a 1) (y,h):=by
  simp only [exp_cpow_real]
  simp only [shearGaussian,logGaussianDensity,exp_square_add_half,exp_square_neg_half,
    abs_of_pos (Real.exp_pos _),Complex.real_smul,Complex.ofReal_exp,
    ←Complex.exp_neg,←Complex.exp_add]
  congr 1
  simp only [rankTwoExponent,Complex.ofReal_mul,Complex.ofReal_add,
    Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_inv,
    Complex.ofReal_pow,Complex.ofReal_exp,div_eq_mul_inv]
  ring

/-- The Mellin-weighted genuine Gaussian kernel is an iterated product of
two one-dimensional log-Gaussians. This change of variables requires no
convergence convention for intermediate parameters. -/
theorem weightedGaussian_shear (a:Fin 2→ℂ)(c:ℂ)(y:ℝ):
    rankTwoGaussian a (Real.exp y)*Complex.exp ((y:ℂ)*c)=
      ∫h:ℝ,shearGaussian (c+1/2+a 0) (c+1/2+a 1) (y,h):=by
  let f:ℝ→ℂ:=fun q=>(q:ℂ)^(rankTwoExponent a-1)*
    (Real.exp (-(Real.pi*(Real.exp y)^2)*q):ℂ)*
    (((q:ℂ)^(1/2:ℂ))⁻¹*Complex.exp (-(Real.pi:ℂ)/q))
  have H:=integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _=>(Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn f
  simp only [image_univ,Real.range_exp,setIntegral_univ] at H
  change ((((Real.exp y:ℝ):ℂ)^(a 0+1/2))*(∫q:ℝ in Ioi 0,f q))*Complex.exp ((y:ℂ)*c)=_
  rw [H,←integral_const_mul,←integral_mul_const]
  exact integral_congr_ae (Filter.Eventually.of_forall (weightedLogJacquet a c y))

theorem logTorus_snoc_one (t:Fin 1→ℝ):
    logTorus (Fin.snoc t 0)=diagTwo (Real.exp (t 0)) (Real.exp_pos _):=by
  unfold logTorus diagTwo
  congr 1
  funext i
  apply Units.ext
  fin_cases i <;> simp [Fin.snoc]

private theorem adjacent_two_kernel (a:Fin 2→ℂ)(b:Fin 1→ℂ)(s:ℂ)(ha:(a 1).re<(a 0).re)
    (t:Fin 1→ℝ):
    adjacentRankKernel (fun _=>sphericalWhittaker) a b s t=
      ∫h:ℝ,shearGaussian (s+a 0+b 0) (s+a 1+b 0) (t 0,h):=by
  unfold adjacentRankKernel rootHaarWeight
  dsimp only
  rw [logTorus_snoc_one,(rankTwo_Jacquet_eq_Gaussian a (Real.exp_pos (t 0)) ha).2,
      sphericalWhittaker_rankOne_logTorus,Fin.sum_univ_one]
  simp only [Fin.val_zero,Nat.cast_zero,zero_add,Nat.cast_one,sub_self,sub_zero,one_mul]
  rw [mul_assoc,←Complex.exp_add,show (t 0:ℂ)*b 0+(s-1/2)*(t 0:ℂ)=
    (t 0:ℂ)*(s+b 0-1/2) by ring,weightedGaussian_shear]
  congr 2;ring

/-- Genuine GL₂ × GL₁ integral: both absolute integrability and the two
real gamma factors, in the sharp Mellin domain and initial Jacquet chamber. -/
theorem stade_two_one (a:Fin 2→ℂ)(b:Fin 1→ℂ)(s:ℂ)
    (ha:(a 1).re<(a 0).re)(hs:pairPositive a b s):
    Integrable (adjacentRankKernel (fun _=>sphericalWhittaker) a b s) ∧
    2*(∫t:Fin 1→ℝ,adjacentRankKernel (fun _=>sphericalWhittaker) a b s t)=
      realRankinFactor a b s:=by
  let e:=MeasurableEquiv.funUnique (Fin 1) ℝ
  have he:=volume_preserving_funUnique (Fin 1) ℝ
  let f:ℝ→ℂ:=fun y=>∫h:ℝ,shearGaussian (s+a 0+b 0) (s+a 1+b 0) (y,h)
  have hk:adjacentRankKernel (fun _=>sphericalWhittaker) a b s=f ∘ e:=
    funext (adjacent_two_kernel a b s ha)
  rw [hk]
  constructor
  · apply (he.integrable_comp_emb e.measurableEmbedding).mpr
    exact (shearGaussian_integrable (hs 0 0) (hs 1 0)).integral_prod_left
  · change 2*(∫t:Fin 1→ℝ,f (e t))=_
    have ie:(∫t:Fin 1→ℝ,f (e t))=∫v:ℝ,f v:=he.integral_comp e.measurableEmbedding f
    rw [ie]
    change 2*(∫y:ℝ,∫h:ℝ,shearGaussian _ _ (y,h))=_
    rw [shearGaussian_integral (hs 0 0) (hs 1 0)]
    simp [realRankinFactor,Fin.prod_univ_two]

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.stade_two_one
