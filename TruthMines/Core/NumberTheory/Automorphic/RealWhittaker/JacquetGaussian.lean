module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.RankTwoJacquet
/-! # From the actual rank-two Jacquet integral to the positive Gaussian kernel -/
@[expose] public section
noncomputable section
open Set Matrix MeasureTheory
open TruthMines.Core.LinearAlgebra
open scoped BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false

private theorem gammaEulerDensity {t:ℝ}(ht:0<t)(z:ℂ)(x:ℝ):
    ((1:ℂ)/((Real.pi*(t^2+x^2):ℝ):ℂ))^z*Complex.Gamma z =
    Complex.Gammaℝ (2*z)*((t^2+x^2:ℝ):ℂ)^(-z):=by
  have hb:0<t^2+x^2:=by positivity
  rw [one_div,Complex.inv_cpow_ofReal_nonneg (mul_nonneg Real.pi_pos.le hb.le),
    ←Complex.cpow_neg,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le hb.le,
    Complex.Gammaℝ_def,show -(2*z)/2=-z by ring,show 2*z/2=z by ring]
  ring

/-- The normalized Gaussian (Bessel) integral on a positive rank-two
diagonal, defined independently of the initial convergence chamber. -/
def rankTwoGaussian (a:Fin 2→ℂ)(t:ℝ):ℂ :=
  (t:ℂ)^(a 0+1/2)*(∫q:ℝ in Ioi 0,(q:ℂ)^(rankTwoExponent a-1)*
    (Real.exp (-(Real.pi*t^2)*q):ℂ)*
    (((q:ℂ)^(1/2:ℂ))⁻¹*Complex.exp (-(Real.pi:ℂ)/q)))

private theorem gammaPrefactor_two (a:Fin 2→ℂ):
    (∏p:Unitriangular.UpperIndex 2,Complex.Gammaℝ (1+a p.val.1-a p.val.2))=
    Complex.Gammaℝ (2*rankTwoExponent a):=by
  rw [Fintype.prod_unique]
  change Complex.Gammaℝ (1+a 0-a 1)=_
  congr 1;unfold rankTwoExponent;ring

/-- Convergence of the genuine group integral and its identification with
the Gaussian integral, not an equality between independently postulated
Whittaker models. -/
theorem rankTwo_Jacquet_eq_Gaussian (a:Fin 2→ℂ){t:ℝ}(ht:0<t)(ha:(a 1).re<(a 0).re):
    Integrable (jacquetIntegrand a (diagTwo t ht)) ∧
    sphericalWhittaker a (diagTwo t ht)=rankTwoGaussian a t:=by
  let z:=rankTwoExponent a
  let T:ℂ:=(t:ℂ)^(a 0+1/2)
  let G:=Complex.Gammaℝ (2*z)
  let F:ℝ→ℂ:=fun x=>((1:ℂ)/((Real.pi*(t^2+x^2):ℝ):ℂ))^z*Complex.Gamma z*
    (Real.fourierChar (-x):ℂ)
  have hz:1/2<z.re:=by
    dsimp [z,rankTwoExponent]
    simp only [Complex.div_ofNat_re,Complex.sub_re,Complex.add_re,Complex.one_re]
    linarith
  have H:=rankTwo_heat_exchange hz ht
  have HF:Integrable F:=H.1
  have nz:G≠0:=by
    apply Complex.Gammaℝ_ne_zero_of_re_pos
    simp;linarith
  let e:=MeasurableEquiv.funUnique (Unitriangular.UpperIndex 2) ℝ
  have hm:MeasurePreserving e volume volume:=volume_preserving_funUnique _ _
  have hE:jacquetIntegrand a (diagTwo t ht)=(fun x:ℝ=>(T/G)*F x) ∘ e:=by
    funext x
    rw [jacquetIntegrand_rankTwo]
    change T*((t^2+(x twoRoot)^2:ℝ):ℂ)^(-z)*(Real.fourierChar (-(x twoRoot)):ℂ)=
      (T/G)*(((1:ℂ)/((Real.pi*(t^2+(x twoRoot)^2):ℝ):ℂ))^z*Complex.Gamma z*
        (Real.fourierChar (-(x twoRoot)):ℂ))
    rw [gammaEulerDensity ht]
    change _ = (T/G)*(G*_*_)
    field_simp [nz]
  constructor
  · rw [hE]
    exact (hm.integrable_comp_emb e.measurableEmbedding).mpr (HF.const_mul (T/G))
  · unfold sphericalWhittaker sphericalJacquet
    rw [hE,gammaPrefactor_two]
    have ie:(∫x:UpperCoordinates 2,((fun v:ℝ=>(T/G)*F v)∘e) x)=∫v:ℝ,(T/G)*F v:=
      hm.integral_comp e.measurableEmbedding (fun v:ℝ=>(T/G)*F v)
    rw [ie,integral_const_mul]
    change G*((T/G)*∫v:ℝ,F v)=rankTwoGaussian a t
    rw [←mul_assoc,show G*(T/G)=T by field_simp [nz]]
    unfold rankTwoGaussian
    change T*(∫v:ℝ,F v)=T*_
    rw [show (∫v:ℝ,F v)=_ from H.2]

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.rankTwo_Jacquet_eq_Gaussian
