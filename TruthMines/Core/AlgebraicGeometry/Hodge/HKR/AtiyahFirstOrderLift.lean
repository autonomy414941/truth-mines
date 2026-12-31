module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahJetLeftAction

/-! # Universality of the genuine diagonal-square jet, with its left action -/
@[expose] public noncomputable section
open CategoryTheory
open scoped TensorProduct ChangeOfRings
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open DiagonalDegreeOne SignedBar
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)
attribute [local instance] rightJetAlgebra rightJetModule rightJetDistrib rightJetSMul
  envelopeJetAlg envelopeJetComm groundJetComm groundEnvelopeJetTower groundRightJetTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The universal first differential. Scalars on its codomain act on the
left, whereas the displayed tensor is taken through the second endpoint. -/
def universalFirstJet (M : ModuleCat.{u} A) (m : M) : leftJetCoefficient A M :=
  (1 : principalParts k A) ⊗ₜ[A] m

theorem universalFirstJet_add (M : ModuleCat.{u} A) (x y : M) :
    universalFirstJet A M (x+y) = universalFirstJet A M x + universalFirstJet A M y :=
  TensorProduct.tmul_add _ _ _

theorem value_universalFirstJet (M : ModuleCat.{u} A) (m : M) :
    jetValueCoord A M (universalFirstJet A M m) = m := by
  change rightReduction A 1 • m = m
  rw [show rightReduction A 1 = 1 from (Algebra.TensorProduct.lmul' k (S := A)).kerSquareLift.map_one, one_smul]

theorem cotangent_universalFirstJet (M : ModuleCat.{u} A) (m : M) :
    jetCotangentCoord A M (universalFirstJet A M m) = 0 := by
  change (rightJetCotangent A 1) ⊗ₜ[A] m = 0
  rw [rightJetCotangent_one, TensorProduct.zero_tmul]

/-- Endpoint identity including the sign: [d,a] is minus the chosen
left-minus-right conormal evaluated on da⊗m. -/
theorem left_universal_sub (M : ModuleCat.{u} A) (a : A) (m : M) :
    a • universalFirstJet A M m - universalFirstJet A M (a • m) =
      (rightConormal A (KaehlerDifferential.D k A a)) ⊗ₜ[A] m := by
  change ((leftJetEntry A a * 1) ⊗ₜ[A] m) - (1 : principalParts k A) ⊗ₜ[A] (a • m) = _
  have move {T : Type u} [AddCommGroup T] [Module A T] (z : T) :
      z ⊗ₜ[A] (a • m) = (a • z) ⊗ₜ[A] m := (TensorProduct.smul_tmul a z m).symm
  rw [mul_one, move, ← TensorProduct.sub_tmul]
  congr 1
  change leftJetEntry A a - rightJetEntry A a * 1 = conormalInclusion k A (KaehlerDifferential.D k A a)
  rw [mul_one, conormalInclusion_D, map_sub]
  rfl

variable {M N : Type u} [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
  [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N]

/-- The honest left-linear lift of a first-order operator off the principal
parts. Its construction uses the symbol on Kähler differentials with the
minus sign dictated by the endpoint identity. -/
def liftFirstOrder (D : M →ₗ[k] N) (hD : FirstOrder (A := A) D) :
    leftJetCoefficient A (ModuleCat.of A M) →ₗ[A] N where
  toFun t := D (jetValueCoord A (ModuleCat.of A M) t) -
    principalSymbol D hD (jetCotangentCoord A (ModuleCat.of A M) t)
  map_add' x y := by simp only [map_add]; abel
  map_smul' a t := by
    rw [left_action_value A (ModuleCat.of A M) a t, left_action_cotangent A (ModuleCat.of A M) a t,
      (principalSymbol D hD).map_add, (principalSymbol D hD).map_smul, principalSymbol_D]
    simp only [RingHom.id_apply, smul_sub]
    abel

@[simp] theorem liftFirstOrder_universal (D : M →ₗ[k] N) (hD : FirstOrder (A := A) D) (m : M) :
    liftFirstOrder A D hD (universalFirstJet A (ModuleCat.of A M) m) = D m := by
  change D (jetValueCoord A (ModuleCat.of A M) _) -
    principalSymbol D hD (jetCotangentCoord A (ModuleCat.of A M) _) = _
  rw [value_universalFirstJet, cotangent_universalFirstJet, map_zero, sub_zero]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
