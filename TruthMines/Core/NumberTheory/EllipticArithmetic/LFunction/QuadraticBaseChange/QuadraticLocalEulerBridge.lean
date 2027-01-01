module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.AffinePointBaseChange
public import TruthMines.Core.NumberTheory.Arith.Prime.QuadraticSplitting
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.QuadraticBaseChange.QuadraticFiniteFieldEuler
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.RationalEuler
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.HasseWeilLSeries

/-! # Good local polynomials and quadratic Euler factor identities at finite places -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction

open NumberField Ideal IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.RationalEuler
open TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
open TruthMines.Core.NumberTheory.EllipticArithmetic.QuadraticTwist
open scoped Classical

/-- The good polynomial is unchanged by transport through an isomorphism of finite fields. -/
theorem goodFiniteFieldEuler_map_equiv
    {k l : Type} [Field k] [Finite k] [Field l] [Finite l]
    (e : k ≃+* l) (W : WeierstrassCurve k) :
    goodFiniteFieldEuler (W.map e.toRingHom) = goodFiniteFieldEuler W := by
  unfold goodFiniteFieldEuler
  rw [Nat.card_congr e.symm.toEquiv,
    Nat.card_congr (TruthMines.Core.NumberTheory.EllipticArithmetic.weierstrassPointEquivOfRingEquiv e W).symm]

section NumberFieldPlace

variable {K : Type} [Field K] [NumberField K]

attribute [local instance] Ideal.Quotient.field
local instance finitePlaceIdealMaximal (v : HeightOneSpectrum (𝓞 K)) : v.asIdeal.IsMaximal :=
  Ideal.IsPrime.isMaximal inferInstance v.ne_bot
local instance finitePlaceResidueFinite (v : HeightOneSpectrum (𝓞 K)) :
    Finite ((𝓞 K) ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

/-- For an integral global model with nonzero residue discriminant,
the actual Mathlib local polynomial at the corresponding completion
equals the polynomial calculated in the genuine prime residue quotient. -/
theorem numberField_localPolynomial_of_good_integral
    (I : WeierstrassCurve (𝓞 K)) (v : HeightOneSpectrum (𝓞 K))
    (hΔ : Ideal.Quotient.mk v.asIdeal I.Δ ≠ 0) :
    ((I.baseChange K).baseChange (v.adicCompletion K)).localPolynomial
      (v.adicCompletionIntegers K) =
      goodFiniteFieldEuler (I.map (Ideal.Quotient.mk v.asIdeal)) := by
  let R := v.adicCompletionIntegers K
  let V := v.adicCompletion K
  let J := I.map (algebraMap (𝓞 K) R)
  let E := adicCompletionResidueFieldEquiv (𝓞 K) K v
  have hJ : IsLocalRing.residue R J.Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    change IsLocalRing.residue R (algebraMap (𝓞 K) R I.Δ) ≠ 0
    rw [← adicCompletionResidueFieldEquiv_mk]
    exact (map_ne_zero E).mpr hΔ
  have hW : (I.baseChange K).baseChange V = J.baseChange V := by
    simp only [J,WeierstrassCurve.baseChange,WeierstrassCurve.map_map]
    rw [← IsScalarTower.algebraMap_eq (𝓞 K) K V]
    congr 1
  have hred : J.map (IsLocalRing.residue R) = (I.map (Ideal.Quotient.mk v.asIdeal)).map E.toRingHom := by
    simp only [J,WeierstrassCurve.map_map]
    congr 1
  rw [hW,localPolynomial_of_integral_residue_delta_ne_zero R J hJ]
  change goodFiniteFieldEuler (J.map (IsLocalRing.residue R)) = _
  rw [hred,goodFiniteFieldEuler_map_equiv]

end NumberFieldPlace

section FiniteField

variable {k : Type} [Field k] [Fintype k]

/-- The actual good factor of a split quadratic twist is unchanged. -/
theorem goodFiniteFieldEuler_square_twist (A B e : k)
    [(shortWeierstrassCurve A B).IsElliptic]
    (he : e ≠ 0) (hsq : IsSquare e) :
    goodFiniteFieldEuler (shortWeierstrassCurve (e^2*A) (e^3*B)) =
      goodFiniteFieldEuler (shortWeierstrassCurve A B) := by
  obtain ⟨s,hs⟩ := hsq
  have hs0 : s ≠ 0 := by
    intro h
    apply he
    simpa [h] using hs
  have hs' : s^2 = algebraMap k k e := by simpa [pow_two] using hs.symm
  let E := short_twist_transport (K := k) (L := k) A B e s hs0 hs'
  have h : Nat.card (shortWeierstrassCurve (e^2*A) (e^3*B)).toAffine.Point =
      Nat.card (shortWeierstrassCurve A B).toAffine.Point := by
    have hE := Nat.card_congr E.symm.toEquiv
    simpa [WeierstrassCurve.baseChange,WeierstrassCurve.map_id] using hE
  unfold goodFiniteFieldEuler
  rw [h]

end FiniteField
end TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
