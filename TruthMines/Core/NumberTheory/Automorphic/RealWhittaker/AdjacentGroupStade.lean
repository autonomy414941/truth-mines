module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.StadeGroupFields
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicTopology
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicUnipotent

/-! # The adjacent-rank real spherical zeta integral on the actual group quotient

The larger Whittaker function is restricted by the ordinary mirabolic
Levi embedding `diag(g,1)`. Its character cancels the inverse character
of the smaller Whittaker function. -/
@[expose] public noncomputable section
open MeasureTheory Matrix
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open scoped BigOperators Matrix
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}
local notation "U" => inversionUnipotent ℝ (Fin.revPerm (n:=n))
local notation "U'" => inversionUnipotent ℝ (Fin.revPerm (n:=n+1))

private def leviUnipotent (v:U):U':=
  (Subgroup.inclusion Exhaustion.longestInversion_eq_upperUnipotent.ge)
    (mirabolicLeviUnipotent n ℝ ((Subgroup.inclusion Exhaustion.longestInversion_eq_upperUnipotent.le) v))

private theorem levi_character (v:U):realGenericCharacter (n+1) (leviUnipotent v)=realGenericCharacter n v:=by
  change Real.fourierChar (StandardCharacter.simpleRootSum _)=Real.fourierChar (StandardCharacter.simpleRootSum _)
  rw [←globalSimpleRootSum_eq_simpleRootSum,←globalSimpleRootSum_eq_simpleRootSum]
  exact congrArg Real.fourierChar (globalSimpleRootSum_mirabolicLevi
    ((Subgroup.inclusion Exhaustion.longestInversion_eq_upperUnipotent.le) v))

private theorem levi_orthogonal (k:orthInGL n):
    (mirabolicLevi n ℝ k.val).val.val∈Matrix.orthogonalGroup (Fin (n+1)) ℝ:=by
  have hk:=(Matrix.mem_orthogonalGroup_iff _ _).1 ((orthInGL_iff _ k.val).mp k.property)
  let B:=Matrix.fromBlocks k.val.val (0:Matrix (Fin n) (Fin 1) ℝ) 0 (1:Matrix (Fin 1) (Fin 1) ℝ)
  have hT:(lastBlockRingEquiv n ℝ B)ᵀ=lastBlockRingEquiv n ℝ Bᵀ:=rfl
  have hb:B*Bᵀ=1:=by
    unfold B;rw [Matrix.fromBlocks_transpose,Matrix.fromBlocks_multiply];simp [hk]
  apply (Matrix.mem_orthogonalGroup_iff _ _).2
  change lastBlockRingEquiv n ℝ B*(lastBlockRingEquiv n ℝ B)ᵀ=1
  rw [hT,←map_mul,hb,map_one]

private theorem levi_positive (h:Fin n→ℝ):
    (mirabolicLevi n ℝ (positiveDiagonalGL (expPositive h))).val=positiveDiagonalGL (expPositive (padZero h)):=by
  apply Units.ext
  ext i j
  change (mirabolicBlock (positiveDiagonalGL (expPositive h)) 0).val i j=
    Matrix.diagonal (fun t=>Real.exp (padZero h t)) i j
  have hl (j:Fin n):Fin.last n≠j.castSucc:=(Fin.castSucc_lt_last j).ne'
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [hl,Matrix.diagonal_apply,positiveDiagonalGL,Gn.val_diag,expPositive]

def adjacentZetaField (a:Fin (n+1)→ℂ)(b:Fin n→ℂ)(s:ℂ)(g:Gn n ℝ):ℂ:=
  giventalWhittaker (n+1) a (mirabolicLevi n ℝ g).val*oppositeWhittaker n b g*modulusPower (s-1/2) g

theorem adjacentZetaField_measurable (a:Fin (n+1)→ℂ)(b:Fin n→ℂ)(s:ℂ):Measurable (adjacentZetaField a b s):=
  ((((continuous_giventalWhittaker _ a).comp (continuous_subtype_val.comp continuous_mirabolicLevi)).measurable.mul
      (continuous_oppositeWhittaker _ b).measurable).mul (modulusPower_measurable _))

theorem adjacentZetaField_unipotent (a:Fin (n+1)→ℂ)(b:Fin n→ℂ)(s:ℂ)(v:Gn.N n ℝ)(g:Gn n ℝ):
    adjacentZetaField a b s (v.val*g)=adjacentZetaField a b s g:=by
  let u:U:=(Subgroup.inclusion Exhaustion.longestInversion_eq_upperUnipotent.ge) v
  change adjacentZetaField a b s (u.val*g)=adjacentZetaField a b s g
  have h:(mirabolicLevi n ℝ u.val).val=(leviUnipotent u).val:=rfl
  simp only [adjacentZetaField,map_mul,Subgroup.coe_mul,h,giventalWhittaker_unipotent,levi_character,
    oppositeWhittaker_unipotent,modulusPower_unipotent]
  linear_combination (giventalWhittaker _ a (mirabolicLevi n ℝ g).val*oppositeWhittaker _ b g*modulusPower (s-1/2) g)*
    (character_times_opposite u)

theorem adjacentZetaField_compact (a:Fin (n+1)→ℂ)(b:Fin n→ℂ)(s:ℂ)(g:Gn n ℝ)(k:orthInGL n):
    adjacentZetaField a b s (g*k.val)=adjacentZetaField a b s g:=by
  have hk:=(orthInGL_iff _ k.val).mp k.property
  simp only [adjacentZetaField,map_mul,Subgroup.coe_mul,giventalWhittaker_compact _ _ _ (levi_orthogonal k),
    oppositeWhittaker_compact _ _ _ hk,modulusPower_compact]

private theorem adjacent_modulus (s:ℂ)(h:Fin n→ℝ):
    ((logUpperModulus h:ℝ):ℂ)*radialDelta (padZero h)*radialDelta h*
      Complex.exp (((∑i,h i:ℝ):ℂ)*(s-1/2))=adjacentTodaWeight s h:=by
  have E:radialDelta (padZero h)=radialDelta h*Complex.exp (((∑i,h i:ℝ):ℂ)/2):=by
    rw [radialDelta,padZero,rho_snoc,Complex.exp_add,radialDelta]
  have D:Complex.exp (((∑i,h i:ℝ):ℂ)/2)*Complex.exp (((∑i,h i:ℝ):ℂ)*(s-1/2))=
      Complex.exp (((∑i,h i:ℝ):ℂ)*s):=by rw [←Complex.exp_add];congr 1;ring
  rw [E,adjacentTodaWeight,←D]
  linear_combination (Complex.exp (((∑i,h i:ℝ):ℂ)/2)*Complex.exp (((∑i,h i:ℝ):ℂ)*(s-1/2)))*(quotient_modulus_pair h)

/-- The original adjacent-rank group field descends to the genuine coset
space; the large group is evaluated on the standard block embedding. -/
def adjacentZetaQuotient (a:Fin (n+1)→ℂ)(b:Fin n→ℂ)(s:ℂ):RealUnipotentQuotient n→ℂ:=
  descend (Gn.N n ℝ) (adjacentZetaField a b s) (adjacentZetaField_unipotent a b s)

theorem adjacentRankGroupStade (a:Fin (n+1)→ℂ)(b:Fin n→ℂ)(s:ℂ)(hs:pairPositive a b s):
    Integrable (adjacentZetaQuotient a b s) (realUnipotentQuotientHaar (n)) ∧
      Integrable (adjacentRankKernel giventalWhittaker a b s) ∧
      (∫q,adjacentZetaQuotient a b s q ∂realUnipotentQuotientHaar (n))=
        2^(n)*(∫t,adjacentRankKernel giventalWhittaker a b s t) ∧
      (∫q,adjacentZetaQuotient a b s q ∂realUnipotentQuotientHaar (n))=realRankinFactor a b s:=by
  let R:=fun t:positiveDiagonal n=>adjacentZetaField a b s (positiveDiagonalGL t)
  have hR:Measurable R:=(adjacentZetaField_measurable a b s).comp (continuous_positiveDiagonalMatrix _).measurable
  have he (t:positiveDiagonal n)(k:orthInGL n):
      adjacentZetaQuotient a b s (inverseCoset (Gn.N _ ℝ) (positiveDiagonalGL t*k.val))=R t:=by
    rw [adjacentZetaQuotient,descend_inverseCoset];exact adjacentZetaField_compact a b s _ k
  have eq (h:Fin n→ℝ):((logUpperModulus h:ℝ):ℂ)*R (expPositive h)=radialAdjacentIntegrand a b s h:=by
    simp only [R,adjacentZetaField,levi_positive,oppositeWhittaker_diagonal,giventalWhittaker_diagonal,modulusPower_diagonal,
      radialAdjacentIntegrand]
    linear_combination (radialGivental _ a (padZero h)*radialGivental _ b h)*(adjacent_modulus s h)
  obtain ⟨hi,ev⟩:=(givental_stade_evaluations n).2 a b s hs
  have H:=quotient_radial_integral (adjacentZetaQuotient a b s)
    (measurable_descend _ (adjacentZetaField_measurable a b s) _) R hR he
    (hi.congr (Filter.Eventually.of_forall (fun h=>(eq h).symm)))
  have HC:=adjacentStadeRootCoordinates a b s hi
  have equality:=H.2.trans (integral_congr_ae (Filter.Eventually.of_forall eq))
  exact ⟨H.1,HC.1,equality.trans HC.2.symm,equality.trans ev⟩

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
