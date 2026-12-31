module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahFirstOrderLift

/-! # The first principal-parts module represents differential operators
For arbitrary coefficient modules, the universal jet gives the bijection
from ordinary left-linear maps to independently defined differential
operators of order at most one. There is no flatness hypothesis.
-/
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

theorem left_conormal_balance (M : ModuleCat.{u} A) (a : A) (v : Ω[A⁄k]) (m : M) :
    a • (show leftJetCoefficient A M from (rightConormal A v) ⊗ₜ[A] m) =
      (rightConormal A v) ⊗ₜ[A] (a • m) := by
  change ((leftJetEntry A a * rightConormal A v) ⊗ₜ[A] m) = _
  rw [mul_rightConormal]
  have h : rightReduction A (leftJetEntry A a) = a := by
    change (Algebra.TensorProduct.lmul' k (S := A)).kerSquareLift
      (Ideal.Quotient.mk _ (a ⊗ₜ[k] (1:A))) = a
    rw [AlgHom.kerSquareLift_mk, Algebra.TensorProduct.lmul'_apply_tmul, mul_one]
  rw [h, map_smul]
  have move {T : Type u} [AddCommGroup T] [Module A T] (z : T) :
      (a • z) ⊗ₜ[A] m = z ⊗ₜ[A] (a • m) := TensorProduct.smul_tmul a z m
  exact move _

variable {M N : Type u} [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
  [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N]

/-- Applying a left-linear map to the universal jet is genuinely base-linear. -/
def evaluateFirstJet (G : leftJetCoefficient A (ModuleCat.of A M) →ₗ[A] N) : M →ₗ[k] N where
  toFun m := G (universalFirstJet A (ModuleCat.of A M) m)
  map_add' x y := by rw [universalFirstJet_add, map_add]
  map_smul' r m := by
    have h := left_universal_sub A (ModuleCat.of A M) (algebraMap k A r) m
    rw [Derivation.map_algebraMap, map_zero, TensorProduct.zero_tmul, sub_eq_zero] at h
    change G (universalFirstJet A (ModuleCat.of A M) (r • m)) = r • G (universalFirstJet A (ModuleCat.of A M) m)
    rw [← IsScalarTower.algebraMap_smul A r m, ← h, map_smul, IsScalarTower.algebraMap_smul]

theorem evaluateFirstJet_order (G : leftJetCoefficient A (ModuleCat.of A M) →ₗ[A] N) :
    FirstOrder (A := A) (evaluateFirstJet A G) := by
  let C := ModuleCat.of A M
  have comp (a : A) (m : M) : evaluateFirstJet A G (a • m) - a • evaluateFirstJet A G m =
      -G ((rightConormal A (KaehlerDifferential.D k A a)) ⊗ₜ[A] m) := by
    have h := congrArg G (left_universal_sub A C a m)
    rw [map_sub, map_smul] at h
    change G (universalFirstJet A C (a • m)) - a • G (universalFirstJet A C m) = _
    rw [← h, neg_sub]
  intro a b m
  rw [comp, comp, smul_neg, ← map_smul]
  exact congrArg (fun z : leftJetCoefficient A C => -G z) (left_conormal_balance A C b (KaehlerDifferential.D k A a) m).symm

/-- The universal jet elements generate the module over the left endpoint:
a chart tensor (a⊗b)⊗m already equals a·d(bm). -/
theorem firstJet_linear_ext (G H : leftJetCoefficient A (ModuleCat.of A M) →ₗ[A] N)
    (h : ∀ m : M, G (universalFirstJet A _ m) = H (universalFirstJet A _ m)) : G = H := by
  let C := ModuleCat.of A M
  apply LinearMap.ext
  intro t
  induction (show principalParts k A ⊗[A] M from t) using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul j m =>
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective j
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
    | tmul a b =>
      have move {T : Type u} [AddCommGroup T] [Module A T] (p : T) :
          p ⊗ₜ[A] (b • m) = (b • p) ⊗ₜ[A] m := (TensorProduct.smul_tmul b p m).symm
      have p : (Ideal.Quotient.mk ((KaehlerDifferential.ideal k A)^2) (a ⊗ₜ[k] b)) ⊗ₜ[A] m =
          (a • universalFirstJet A C (b • m) : leftJetCoefficient A C) := by
        change _ = (leftJetEntry A a * 1) ⊗ₜ[A] (b • m)
        rw [mul_one, move]
        congr 1
        change _ = Ideal.Quotient.mk _ ((1:A) ⊗ₜ[k] b) * Ideal.Quotient.mk _ (a ⊗ₜ[k] (1:A))
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      rw [p, map_smul, map_smul, h]

/-- Stacks 0G3S, for arbitrary modules over a commutative base algebra. -/
def firstJetHomEquiv :
    (leftJetCoefficient A (ModuleCat.of A M) →ₗ[A] N) ≃ {D : M →ₗ[k] N // FirstOrder (A := A) D} where
  toFun G := ⟨evaluateFirstJet A G, evaluateFirstJet_order A G⟩
  invFun D := liftFirstOrder A D.val D.property
  left_inv G := firstJet_linear_ext A _ _ (fun m => liftFirstOrder_universal A _ _ m)
  right_inv D := Subtype.ext (LinearMap.ext (liftFirstOrder_universal A D.val D.property))

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
