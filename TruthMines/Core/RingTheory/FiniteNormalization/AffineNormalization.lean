/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.RingTheory.FiniteNormalization.PolynomialNormalization
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.NoetherNormalization
/-! # Finiteness of normalization for affine algebras over a field
Noether normalization extends the polynomial result to all affine domains,
including finite extensions of the field of fractions in any characteristic. -/
@[expose] public noncomputable section
open Algebra Function Module
namespace TruthMines.Core.RingTheory.FiniteNormalization

private theorem finite_over_finite_integral_base {R A L : Type*}
    [CommRing R] [CommRing A] [CommRing L]
    [Algebra R A] [Module.Finite R A] [Algebra A L] [Algebra R L] [IsScalarTower R A L]
    [Module.Finite R (integralClosure R L)] : Module.Finite A (integralClosure A L) := by
  have h : (integralClosure A L).restrictScalars R = integralClosure R L :=
    SetLike.ext fun x ↦ ⟨fun hx ↦ isIntegral_trans (R := R) (A := A) x hx,
      fun hx ↦ IsIntegral.tower_top (R := R) hx⟩
  have hfg : ((integralClosure A L).toSubmodule.restrictScalars R).FG := by
    change ((integralClosure A L).restrictScalars R).toSubmodule.FG
    rw [h]
    exact Module.Finite.iff_fg.mp (inferInstance : Module.Finite R (integralClosure R L))
  exact Module.Finite.iff_fg.mpr (Submodule.FG.of_restrictScalars R hfg)

/-- **Finiteness of normalization for affine domains over a field.**
For any finite (possibly inseparable) extension of the function field of an
integral affine scheme of finite type over an arbitrary field, its integral
closure is a finite algebra. -/
theorem finite_normalization_affine (k A L : Type*) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] [Field L]
    [Algebra (FractionRing A) L] [Algebra A L] [IsScalarTower A (FractionRing A) L]
    [FiniteDimensional (FractionRing A) L] :
    Module.Finite A (integralClosure A L) := by
  obtain ⟨n, g, hg, fg⟩ := exists_finite_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin n) k
  let K := FractionRing R
  let K' := FractionRing A
  let : Algebra R A := g.toRingHom.toAlgebra
  have : Module.Finite R A := fg
  have : IsTorsionFree R A := Module.isTorsionFree_iff_algebraMap_injective.mpr hg
  let : Algebra K K' := FractionRing.liftAlgebra R K'
  have : IsScalarTower R K K' := FractionRing.isScalarTower_liftAlgebra R K'
  let : Algebra R L := ((algebraMap A L).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A L := IsScalarTower.of_algebraMap_eq (R := R) (S := A) (A := L) (fun _ ↦ rfl)
  let : Algebra K L := ((algebraMap K' L).comp (algebraMap K K')).toAlgebra
  have : IsScalarTower K K' L := IsScalarTower.of_algebraMap_eq (R := K) (S := K') (A := L) (fun _ ↦ rfl)
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq (R := R) (S := K) (A := L) (fun r ↦ by
    change algebraMap A L (algebraMap R A r) = algebraMap K' L (algebraMap K K' (algebraMap R K r))
    rw [← IsScalarTower.algebraMap_apply R K K', IsScalarTower.algebraMap_apply R A K',
      ← IsScalarTower.algebraMap_apply A K' L])
  have : FiniteDimensional K K' := inferInstance
  have : FiniteDimensional K L := Module.Finite.trans K' L
  have : Module.Finite R (integralClosure R L) := finite_normalization_polynomial k (Fin n) L
  exact finite_over_finite_integral_base (R := R)

/-- Independent of the choice of fraction field, in particular for the stalk
at the generic point of a nonempty affine chart of an integral scheme. -/
theorem finite_normalization_fraction_field (k A K L : Type*) [Field k] [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Algebra k A] [Algebra.FiniteType k A]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L] :
    Module.Finite A (integralClosure A L) := by
  let F := FractionRing A
  let e := IsLocalization.algEquiv (nonZeroDivisors A) F K
  let : Algebra F K := e.toRingEquiv.toRingHom.toAlgebra
  let : Algebra F L := ((algebraMap K L).comp e.toRingEquiv.toRingHom).toAlgebra
  have : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq (R := F) (S := K) (A := L) (fun _ ↦ rfl)
  have : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq (R := A) (S := F) (A := L) (fun a ↦ by
    rw [IsScalarTower.algebraMap_apply A K L]
    exact congrArg (algebraMap K L) (e.commutes a).symm)
  have : FiniteDimensional F K := RingHom.Finite.of_surjective _ e.surjective
  have : FiniteDimensional F L := Module.Finite.trans K L
  exact finite_normalization_affine k A L

/-- Any model of the integral closure is finite; the result does not require
choosing a specific model for the function field or the integral closure. -/
theorem finite_isIntegralClosure (k A K L C : Type*) [Field k] [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Algebra k A] [Algebra.FiniteType k A]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L]
    [CommRing C] [Algebra A C] [Algebra C L] [IsScalarTower A C L] [IsIntegralClosure C A L] :
    Module.Finite A C := by
  have := finite_normalization_fraction_field k A K L
  exact Module.Finite.of_surjective (IsIntegralClosure.equiv A (integralClosure A L) L C).toLinearMap
    (IsIntegralClosure.equiv A (integralClosure A L) L C).surjective

/-- In particular the normalization in the function field itself is finite. -/
theorem finite_normalization_in_fraction_ring (k A : Type*) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] :
    Module.Finite A (integralClosure A (FractionRing A)) :=
  finite_normalization_affine k A (FractionRing A)

end TruthMines.Core.RingTheory.FiniteNormalization
