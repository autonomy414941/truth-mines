/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrincipalSupportBalance

/-! # The common height-one branches in two successive principal cuts
We keep the tame rational function on each common branch, rather than discard
its divisor after pushing forward to a larger support. -/
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian X]
variable (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]

private theorem surfaceSymbol_skew' (A K : Type u) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.EssFiniteType k A]
    [Field K] [Algebra A K] [IsFractionRing A K] (p : PrimeSpectrum A) (hp : p.asIdeal.height = 1) (a b : Kˣ) :
    surfaceSymbol k A p hp a b * surfaceSymbol k A p hp b a = 1 := by
  let B := integralClosure A K
  letI : Module.Finite A B := TruthMines.Core.RingTheory.FiniteNormalization.finite_normalization_essentiallyFiniteType k A K K
  letI : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing k A
  letI : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  letI : IsIntegrallyClosed B := integralClosure.isIntegrallyClosedOfFiniteExtension K
  letI : IsFractionRing B K := integralClosure.isFractionRing_of_finite_extension K K
  unfold surfaceSymbol
  exact symbol_skew p hp a b

private theorem surfaceSymbol_mul_left' (A K : Type u) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.EssFiniteType k A]
    [Field K] [Algebra A K] [IsFractionRing A K] (p : PrimeSpectrum A) (hp : p.asIdeal.height = 1) (a b c : Kˣ) :
    surfaceSymbol k A p hp (a*b) c = surfaceSymbol k A p hp a c * surfaceSymbol k A p hp b c := by
  let B := integralClosure A K
  letI : Module.Finite A B := TruthMines.Core.RingTheory.FiniteNormalization.finite_normalization_essentiallyFiniteType k A K K
  letI : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing k A
  letI : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  letI : IsIntegrallyClosed B := integralClosure.isIntegrallyClosedOfFiniteExtension K
  letI : IsFractionRing B K := integralClosure.isFractionRing_of_finite_extension K K
  unfold surfaceSymbol
  exact symbol_mul_left p hp a b c

private theorem pairMapOne {A B : Type*} [Monoid A] [Monoid B] (g : A →* B) {x y : A} (h : x*y=1) : g x*g y=1 := by rw [←map_mul,h,map_one]

theorem primeCurveTameFunction_skew (W : IntegralSubscheme X) (h : coheight (W.inclusion (genericPoint W.carrier)) = 1)
    (a b : X.functionFieldˣ) : primeCurveTameFunction s W h a b * primeCurveTameFunction s W h b a = 1 := by
  unfold primeCurveTameFunction schemeTameFunction closedTameFunction
  apply pairMapOne
  apply pairMapOne
  apply pairMapOne
  let z := W.inclusion (genericPoint W.carrier)
  letI : Algebra k (X.presheaf.stalk z) := (ChowPush.stalkScalar s z).hom.toAlgebra
  letI : Algebra.EssFiniteType k (X.presheaf.stalk z) := stalkScalar_essentiallyFiniteType s z
  exact surfaceSymbol_skew' _ _ _ _ _ _

theorem primeCurveTameFunction_mul_left (W : IntegralSubscheme X) (h : coheight (W.inclusion (genericPoint W.carrier)) = 1)
    (a b c : X.functionFieldˣ) :
    primeCurveTameFunction s W h (a*b) c = primeCurveTameFunction s W h a c * primeCurveTameFunction s W h b c := by
  simp only [primeCurveTameFunction,schemeTameFunction,closedTameFunction,surfaceSymbol_mul_left',map_mul]

/-- A scheme-level second-residue identity with arbitrary rational functions,
at every codimension-two point, also on nonnormal algebraic schemes. -/
theorem primeCurveTame_total_at (a b : X.functionFieldˣ) (z : X) (hz : coheight z = 2) :
    (∑ᶠ x : X, verticalCurveCycle s 0 a b x z) = 0 := by
  let R := X.presheaf.stalk z
  letI : Algebra k R := (ChowPush.stalkScalar s z).hom.toAlgebra
  letI : Algebra.EssFiniteType k R := stalkScalar_essentiallyFiniteType s z
  have hd : ringKrullDim R = 2 := by rw [ringKrullDim_stalk_eq_coheight,hz]; rfl
  rw [verticalCurveCycle_sum_at s 0 a b z hz]
  simpa only [map_zero,Ideal.zero_mem,ite_true] using surface_reciprocity k R hd a b

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
