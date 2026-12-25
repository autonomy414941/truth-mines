module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.LongCellConvergence
/-! # Absolute convergence of the genuine spherical Jacquet integral -/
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

def reverseSpectralExponent (a:Fin n→ℂ)(i:Fin n):ℝ:=(a i.rev+rootShift i.rev).re

private theorem exponent_formula (a:Fin n→ℂ)(i:Fin n):
    reverseSpectralExponent a i-(i.val:ℝ)=(a i.rev).re-((n:ℝ)-1)/2:=by
  have eq: ((i.rev.val:ℕ):ℝ)=(n:ℝ)-1-i.val:=by
    have h:i.rev.val+i.val+1=n:=by change n-(i.val+1)+i.val+1=n;omega
    have h':((i.rev.val:ℕ):ℝ)+i.val+1=n:=by exact_mod_cast h
    linarith
  simp only [reverseSpectralExponent,rootShift,Complex.add_re,Complex.sub_re,Complex.div_ofNat_re,
    Complex.natCast_re,Complex.one_re,eq]
  ring

theorem root_inverse_character_continuous (n:ℕ):
    Continuous fun x:UpperCoordinates n=>(((realGenericCharacter n (rootChart n x))⁻¹:Circle):ℂ):=by
  have hv:Continuous (fun x:UpperCoordinates n=>(rootChart n x).val):=
    (generalLinearGroup_val_isEmbedding (F:=ℝ) n).isInducing.continuous_iff.mpr (continuous_rootMatrix n)
  have hchart:Continuous (fun x:UpperCoordinates n=>rootChart n x):=
    hv.subtype_mk (fun x=>(rootChart n x).property)
  exact continuous_subtype_val.comp ((Real.continuous_fourierChar.comp
    (StandardCharacter.continuous_simpleRootSum.comp hchart)).inv)

theorem jacquetIntegrand_measurable (a:Fin n→ℂ)(g:Gn n ℝ):Measurable (jacquetIntegrand a g):=by
  let B:=fun x:UpperCoordinates n=>Gn.w0 n ℝ*(rootChart n x).val*g
  have hb:Continuous (fun x=>(B x).val):=
    (continuous_const.matrix_mul (continuous_rootMatrix n)).matrix_mul continuous_const
  have hv:Measurable (fun x=>sphericalVector a (B x)):=by
    exact ((sphericalVector_continuous a).comp
      ((generalLinearGroup_val_isEmbedding (F:=ℝ) n).isInducing.continuous_iff.mpr hb)).measurable
  exact hv.mul (root_inverse_character_continuous n).measurable

theorem norm_jacquetIntegrand_one (a:Fin n→ℂ)(x:UpperCoordinates n):
    ‖jacquetIntegrand a 1 x‖=rowDensity (reverseSpectralExponent a) x:=by
  simp only [jacquetIntegrand,mul_one,norm_mul,Circle.norm_coe,sphericalVector,norm_prod]
  unfold rowDensity rowEnvelope
  let g:=Gn.w0 n ℝ*(rootChart n x).val
  change (∏i,‖(diagonalCoordinate g i:ℂ)^(a i+rootShift i)‖)=_
  rw [←Equiv.prod_comp (Fin.revPerm (n:=n))
    (fun i=>‖(diagonalCoordinate g i:ℂ)^(a i+rootShift i)‖)]
  apply Finset.prod_congr rfl
  intro i _
  exact Complex.norm_cpow_eq_rpow_re_of_pos (diagonalCoordinate_pos g i.rev) _

/-- Both convergence and the actual absolute mass of the oscillatory integral
on the real GL long cell, with no minimum size of positive chamber gaps. -/
theorem realJacquet_converges_at_one (a:Fin n→ℂ)(ha:StrictAnti (fun i=>(a i).re)):
    Integrable (jacquetIntegrand a 1) ∧
    (∫x:UpperCoordinates n,‖jacquetIntegrand a 1 x‖)=rowMass n (reverseSpectralExponent a):=by
  have mono:StrictMono (fun i=>reverseSpectralExponent a i-(i.val:ℝ)):=by
    intro i j hij
    dsimp only
    rw [exponent_formula,exponent_formula]
    exact sub_lt_sub_right (ha (Fin.rev_lt_rev.mpr hij)) _
  have H:=rowDensity_integrable_mass n (reverseSpectralExponent a) mono
  constructor
  · apply (integrable_norm_iff (jacquetIntegrand_measurable a 1).aestronglyMeasurable).mp
    exact H.1.congr (Filter.Eventually.of_forall (fun x=>(norm_jacquetIntegrand_one a x).symm))
  · simp_rw [norm_jacquetIntegrand_one]
    exact H.2

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
