module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.StadeGroupFields
/-! # The equal-rank real spherical zeta integral on the actual group quotient -/
@[expose] public noncomputable section
open MeasureTheory Matrix
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}
local notation "U" => inversionUnipotent ℝ (Fin.revPerm (n:=n+1))

def equalZetaField (a b:Fin (n+1)→ℂ)(s:ℂ)(g:Gn (n+1) ℝ):ℂ:=
  giventalWhittaker (n+1) a g*oppositeWhittaker (n+1) b g*lastRowGaussian g*modulusPower s g

theorem equalZetaField_measurable (a b:Fin (n+1)→ℂ)(s:ℂ):Measurable (equalZetaField a b s):=
  ((((continuous_giventalWhittaker _ a).measurable.mul (continuous_oppositeWhittaker _ b).measurable).mul
    lastRowGaussian_measurable).mul (modulusPower_measurable s))

theorem equalZetaField_unipotent (a b:Fin (n+1)→ℂ)(s:ℂ)(v:Gn.N (n+1) ℝ)(g:Gn (n+1) ℝ):
    equalZetaField a b s (v.val*g)=equalZetaField a b s g:=by
  let u:U:=(Subgroup.inclusion Exhaustion.longestInversion_eq_upperUnipotent.ge) v
  change equalZetaField a b s (u.val*g)=equalZetaField a b s g
  simp only [equalZetaField,giventalWhittaker_unipotent,oppositeWhittaker_unipotent,
    lastRowGaussian_unipotent,modulusPower_unipotent]
  linear_combination (giventalWhittaker _ a g*oppositeWhittaker _ b g*lastRowGaussian g*modulusPower s g)*
    (character_times_opposite u)

theorem equalZetaField_compact (a b:Fin (n+1)→ℂ)(s:ℂ)(g:Gn (n+1) ℝ)(k:orthInGL (n+1)):
    equalZetaField a b s (g*k.val)=equalZetaField a b s g:=by
  have hk:=(orthInGL_iff _ k.val).mp k.property
  simp only [equalZetaField,giventalWhittaker_compact _ _ _ hk,oppositeWhittaker_compact _ _ _ hk,
    lastRowGaussian_compact,modulusPower_compact]

/-- The Schwartz factor is evaluated at the genuine last row `eₙ g`. -/
def equalZetaQuotient (a b:Fin (n+1)→ℂ)(s:ℂ):RealUnipotentQuotient (n+1)→ℂ:=
  descend (Gn.N (n+1) ℝ) (equalZetaField a b s) (equalZetaField_unipotent a b s)

theorem equalRankGroupStade (a b:Fin (n+1)→ℂ)(s:ℂ)(hs:pairPositive a b s):
    Integrable (equalZetaQuotient a b s) (realUnipotentQuotientHaar (n+1)) ∧
      Integrable (equalRankKernel giventalWhittaker a b s) ∧
      (∫q,equalZetaQuotient a b s q ∂realUnipotentQuotientHaar (n+1))=
        2^(n+1)*(∫t,equalRankKernel giventalWhittaker a b s t) ∧
      (∫q,equalZetaQuotient a b s q ∂realUnipotentQuotientHaar (n+1))=realRankinFactor a b s:=by
  let R:=fun t:positiveDiagonal (n+1)=>equalZetaField a b s (positiveDiagonalGL t)
  have hR:Measurable R:=(equalZetaField_measurable a b s).comp (continuous_positiveDiagonalMatrix _).measurable
  have he (t:positiveDiagonal (n+1))(k:orthInGL (n+1)):
      equalZetaQuotient a b s (inverseCoset (Gn.N _ ℝ) (positiveDiagonalGL t*k.val))=R t:=by
    rw [equalZetaQuotient,descend_inverseCoset];exact equalZetaField_compact a b s _ k
  have eq (h:Fin (n+1)→ℝ):((logUpperModulus h:ℝ):ℂ)*R (expPositive h)=radialEqualIntegrand a b s h:=by
    simp only [R,equalZetaField,oppositeWhittaker_diagonal,giventalWhittaker_diagonal,lastRowGaussian_diagonal,
      modulusPower_diagonal,radialEqualIntegrand,equalTodaWeight,adjacentTodaWeight]
    linear_combination (Complex.exp (((∑i,h i:ℝ):ℂ)*s)*(terminalGaussian h:ℂ)*
      radialGivental _ a h*radialGivental _ b h)*(quotient_modulus_pair h)
  obtain ⟨hi,ev⟩:=(givental_stade_evaluations n).1 a b s hs
  have H:=quotient_radial_integral (equalZetaQuotient a b s)
    (measurable_descend _ (equalZetaField_measurable a b s) _) R hR he
    (hi.congr (Filter.Eventually.of_forall (fun h=>(eq h).symm)))
  have HC:=equalStadeRootCoordinates a b s hi
  have equality:=H.2.trans (integral_congr_ae (Filter.Eventually.of_forall eq))
  exact ⟨H.1,HC.1,equality.trans HC.2.symm,equality.trans ev⟩

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
