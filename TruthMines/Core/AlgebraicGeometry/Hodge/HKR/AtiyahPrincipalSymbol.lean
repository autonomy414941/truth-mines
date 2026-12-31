module

public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! # Principal symbol of a first-order differential operator
The definition is the independent iterated-commutator definition (Stacks,
0G3S). Neither a representing principal-parts module nor a splitting is
built into the operator. All base rings are allowed.
-/
@[expose] public noncomputable section
open scoped TensorProduct
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah

universe u
variable {k A M N : Type u} [CommRing k] [CommRing A] [Algebra k A]
  [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
  [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N]

/-- A relative linear map is first-order iff every commutator with
multiplication by a section is linear over the source ring. -/
def FirstOrder (D : M →ₗ[k] N) : Prop :=
  ∀ (a b : A) (m : M), D (a • (b • m)) - a • D (b • m) = b • (D (a • m) - a • D m)

variable (D : M →ₗ[k] N) (hD : FirstOrder (A := A) D)

/-- The commutator acts linearly on its argument, precisely by order one. -/
def commutatorSymbol (a : A) : M →ₗ[A] N where
  toFun m := D (a • m) - a • D m
  map_add' x y := by simp only [smul_add, map_add]; abel
  map_smul' b m := hD a b m

/-- The first-order commutator is a derivation with values in linear maps. -/
def symbolDerivation : Derivation k A (M →ₗ[A] N) where
  toFun a := commutatorSymbol D hD a
  map_add' a b := by
    ext m
    change D ((a+b) • m) - (a+b) • D m = (D (a • m) - a • D m) + (D (b • m) - b • D m)
    simp only [add_smul, map_add]; abel
  map_smul' r a := by
    ext m
    change D ((r • a) • m) - (r • a) • D m = r • (D (a • m) - a • D m)
    simp only [smul_assoc, map_smul, smul_sub]
  map_one_eq_zero' := by ext m; change D ((1:A) • m) - (1:A) • D m = 0; simp
  leibniz' a b := by
    ext m
    change D ((a*b) • m) - (a*b) • D m =
      a • (D (b • m) - b • D m) + b • (D (a • m) - a • D m)
    rw [mul_smul, mul_smul, ← hD a b m, smul_sub]
    abel

/-- The intrinsic symbol, linear on the ordinary Kähler differentials
tensored with the coefficient module. -/
def principalSymbol : Ω[A⁄k] ⊗[A] M →ₗ[A] N :=
  TensorProduct.lift (symbolDerivation D hD).liftKaehlerDifferential

@[simp] theorem principalSymbol_D (a : A) (m : M) :
    principalSymbol D hD (KaehlerDifferential.D k A a ⊗ₜ[A] m) = D (a • m) - a • D m := by
  change ((symbolDerivation D hD).liftKaehlerDifferential (KaehlerDifferential.D k A a)) m = _
  rw [Derivation.liftKaehlerDifferential_comp_D]
  rfl

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
