/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.RationalFunction.Divisor
public import TruthMines.Core.Algebra.BrauerGroup.GaloisCohomology
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Equivariance of the rational function divisor decomposition
-/

@[expose] public noncomputable section

open Polynomial CategoryTheory Rep
open scoped RatFunc
open TruthMines.Core.Algebra.CentralSimple.CrossedProduct

namespace TruthMines.Core.FieldTheory.RationalFunction

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
attribute [local instance] Polynomial.algebra

/-- Apply a constant Galois automorphism to a rational function unit. -/
def mapConstantUnit (g : Gal(L/K)) (x : (RatFunc L)ˣ) : (RatFunc L)ˣ :=
  Units.map (extendConstantAut g).toRingEquiv.toRingHom x

private theorem cross_map (g : Gal(L/K)) (x : (RatFunc L)ˣ) :
    (mapConstantUnit g x).val.num * x.val.denom.map g.toRingEquiv.toRingHom =
      x.val.num.map g.toRingEquiv.toRingHom * (mapConstantUnit g x).val.denom := by
  apply (RatFunc.num_mul_eq_mul_denom_iff
    (Polynomial.map_ne_zero_iff (f := g.toRingEquiv.toRingHom) g.injective |>.2 (RatFunc.denom_ne_zero _))).2
  change extendConstantAut g x.val = _
  conv_lhs => rw [← RatFunc.num_div_denom x.val]
  simp only [map_div₀, extendConstantAut_polynomial]

/-- Finite orders are transported by the genuine action on points. -/
theorem orderAt_map (g : Gal(L/K)) (x : (RatFunc L)ˣ) (a : L) :
    orderAt (g a) (mapConstantUnit g x) = orderAt a x := by
  have h := congrArg (rootMultiplicity (g a)) (cross_map g x)
  have dx := RatFunc.denom_ne_zero x.val
  have nx := RatFunc.num_ne_zero x.ne_zero
  have dy := RatFunc.denom_ne_zero (mapConstantUnit g x).val
  have ny := RatFunc.num_ne_zero (mapConstantUnit g x).ne_zero
  have hdm := (Polynomial.map_ne_zero_iff (f := g.toRingEquiv.toRingHom) g.injective).2 dx
  have hnm := (Polynomial.map_ne_zero_iff (f := g.toRingEquiv.toRingHom) g.injective).2 nx
  rw [rootMultiplicity_mul (mul_ne_zero ny hdm), rootMultiplicity_mul (mul_ne_zero hnm dy)] at h
  have h₁ := eq_rootMultiplicity_map (p := x.val.num) (f := g.toRingEquiv.toRingHom) g.injective a
  have h₂ := eq_rootMultiplicity_map (p := x.val.denom) (f := g.toRingEquiv.toRingHom) g.injective a
  change rootMultiplicity a x.val.num = rootMultiplicity (g a) _ at h₁
  change rootMultiplicity a x.val.denom = rootMultiplicity (g a) _ at h₂
  rw [← h₁, ← h₂] at h
  simp only [orderAt]
  omega

/-- The leading coefficient is transported by the actual field automorphism. -/
theorem leadingUnit_map (g : Gal(L/K)) (x : (RatFunc L)ˣ) :
    leadingUnit (mapConstantUnit g x) = Units.map g.toRingEquiv.toRingHom (leadingUnit x) := by
  apply Units.ext
  have h := congrArg leadingCoeff (cross_map g x)
  simp only [leadingCoeff_mul, leadingCoeff_map_of_injective (f := g.toRingEquiv.toRingHom) g.injective,
    (RatFunc.monic_denom _).leadingCoeff, map_one,mul_one] at h
  exact h

/-- The native permutation representation on integer-valued finite
support functions, with the scalar ring lifted into the ambient universe. -/
def integralPermutationRep (G X : Type u) [Group G] [MulAction G X] :
    Rep (ULift.{u} ℤ) G := by
  let e := MonoidAlgebra.coeffLinearEquiv (M := X) (S := ℤ) ℤ
  let ρ := Representation.ofMulAction ℤ G X
  exact Rep.of (X := X →₀ ℤ) {
    toFun := fun g => {
      toFun := fun d => e (ρ g (e.symm d))
      map_add' := fun f h => by simp
      map_smul' r a := by
        change e (ρ g (e.symm (r.down • a))) = r.down • e (ρ g (e.symm a))
        simp }
    map_one' := by ext a; simp [ρ]
    map_mul' g h := by ext a; simp [ρ, Module.End.mul_apply] }

theorem integralPermutationRep_apply {G X : Type u} [Group G] [MulAction G X]
    (g : G) (d : X →₀ ℤ) (a : X) :
    (show X →₀ ℤ from (integralPermutationRep G X).ρ g d) (g • a) = d a := by
  change (MonoidAlgebra.coeffLinearEquiv ℤ
    (Representation.ofMulAction ℤ G X g ((MonoidAlgebra.coeffLinearEquiv ℤ).symm d))) (g • a) = _
  rw [Representation.ofMulAction_def]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) d a

/-- The divisor module is the actual permutation module of the affine
geometric points, with integer coefficients and finite support. -/
abbrev divisorRep (K L : Type u) [Field K] [Field L] [Algebra K L] :=
  integralPermutationRep (Gal(L/K)) L

@[simp] theorem divisorRep_apply (g : Gal(L/K)) (d : L →₀ ℤ) (a : L) :
    (show L →₀ ℤ from (divisorRep K L).ρ g d) (g a) = d a :=
  integralPermutationRep_apply g d a

theorem divisorRep_map (g : Gal(L/K)) (x : (RatFunc L)ˣ) :
    finiteDivisor (mapConstantUnit g x) =
      (divisorRep K L).ρ g (finiteDivisor x) := by
  ext a
  obtain ⟨b,rfl⟩ := g.surjective a
  rw [divisorRep_apply, finiteDivisor_apply, finiteDivisor_apply, orderAt_map]

end TruthMines.Core.FieldTheory.RationalFunction
