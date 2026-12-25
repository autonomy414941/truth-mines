/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Algebra.FiniteNormalization.PolynomialNormalization
public import Mathlib.RingTheory.Algebraic.Integral
/-! # Finiteness of normalization for affine algebras over a field
Noether normalization extends the polynomial result to all affine domains,
including finite extensions of the field of fractions in any characteristic. -/
@[expose] public noncomputable section
open Algebra Function Module
namespace TruthMines.Core.Algebra.FiniteNormalization

private theorem finite_over_finite_integral_base {R A L : Type*}
    [CommRing R] [CommRing A] [IsNoetherianRing R] [Field L]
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
  letI : Algebra R A := g.toRingHom.toAlgebra
  haveI : Module.Finite R A := fg
  haveI : IsTorsionFree R A := Module.isTorsionFree_iff_algebraMap_injective.mpr hg
  letI : Algebra K K' := FractionRing.liftAlgebra R K'
  haveI : IsScalarTower R K K' := FractionRing.isScalarTower_liftAlgebra R K'
  letI : Algebra R L := ((algebraMap A L).comp (algebraMap R A)).toAlgebra
  haveI : IsScalarTower R A L := IsScalarTower.of_algebraMap_eq (R := R) (S := A) (A := L) (fun _ ↦ rfl)
  letI : Algebra K L := ((algebraMap K' L).comp (algebraMap K K')).toAlgebra
  haveI : IsScalarTower K K' L := IsScalarTower.of_algebraMap_eq (R := K) (S := K') (A := L) (fun _ ↦ rfl)
  haveI : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq (R := R) (S := K) (A := L) (fun r ↦ by
    change algebraMap A L (algebraMap R A r) = algebraMap K' L (algebraMap K K' (algebraMap R K r))
    rw [← IsScalarTower.algebraMap_apply R K K', IsScalarTower.algebraMap_apply R A K',
      ← IsScalarTower.algebraMap_apply A K' L])
  haveI : FiniteDimensional K K' := inferInstance
  haveI : FiniteDimensional K L := Module.Finite.trans K' L
  haveI : Module.Finite R (integralClosure R L) := finite_normalization_polynomial k (Fin n) L
  exact finite_over_finite_integral_base (R := R)

/-- In particular the normalization in the function field itself is finite. -/
theorem finite_normalization_in_fraction_ring (k A : Type*) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] :
    Module.Finite A (integralClosure A (FractionRing A)) :=
  finite_normalization_affine k A (FractionRing A)

end TruthMines.Core.Algebra.FiniteNormalization
