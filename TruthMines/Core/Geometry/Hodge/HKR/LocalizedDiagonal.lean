module

public import TruthMines.Core.Geometry.Hodge.HKR.EtaleBaseChange
public import TruthMines.Core.Geometry.Hodge.HKR.DiagonalResolution
public import Mathlib.RingTheory.Localization.BaseChange

/-!
# Localizing along the diagonal

A coefficient algebra on which the chosen element acts by a unit
is unchanged after scalar extension to the principal localization.
This comparison retains the module action of the localized ring.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct ChangeOfRings

namespace TruthMines.Core.Geometry.Hodge.Hochschild

universe u

variable {T U B : Type u} [CommRing T] [CommRing U] [CommRing B]
  [Algebra T U] [Algebra T B] [Algebra U B] [IsScalarTower T U B]

/-- Extending a coefficient algebra to a localization already acting on it
gives its original module over that localization. -/
def localizedSelfTensor (t : T) [IsLocalization.Away t U]
    (ht : IsUnit (algebraMap T B t)) :
    U ⊗[T] B ≃ₗ[U] B := by
  let S := Submonoid.powers t
  letI : IsLocalizedModule S (LinearMap.id : B →ₗ[T] B) :=
    { map_units := fun x => by
        have hx : IsUnit (algebraMap T B (x : T)) := by
          obtain ⟨n, hn⟩ := x.2
          rw [← hn, map_pow]
          exact ht.pow n
        rw [← (Algebra.lsmul T (A := B) T B).commutes]
        exact hx.map (Algebra.lsmul T (A := B) T B)
      surj := fun y => ⟨⟨y, 1⟩, by simp⟩
      exists_of_eq := fun h => ⟨1, by simpa using h⟩ }
  exact (IsLocalizedModule.isBaseChange S U (LinearMap.id : B →ₗ[T] B)).equiv

@[simp] theorem localizedSelfTensor_tmul (t : T) [IsLocalization.Away t U]
    (ht : IsUnit (algebraMap T B t)) (x : U) (y : B) :
    localizedSelfTensor t ht (x ⊗ₜ[T] y) = x • y := by
  simp [localizedSelfTensor, IsBaseChange.equiv_tmul]

/-- The same comparison for the native scalar-extension functor. -/
def extendLocalizedSelf (t : T) [IsLocalization.Away t U]
    (ht : IsUnit (algebraMap T B t)) :
    (ModuleCat.extendScalars (algebraMap T U)).obj
      ((ModuleCat.restrictScalars (algebraMap T B)).obj (ModuleCat.of B B)) ≅
        (ModuleCat.restrictScalars (algebraMap U B)).obj (ModuleCat.of B B) := by
  let V := (ModuleCat.restrictScalars (algebraMap T U)).obj (ModuleCat.of U U)
  let W := (ModuleCat.restrictScalars (algebraMap T B)).obj (ModuleCat.of B B)
  let BU := (ModuleCat.restrictScalars (algebraMap U B)).obj (ModuleCat.of B B)
  letI : Module U V := inferInstanceAs (Module U U)
  letI : IsScalarTower T U V :=
    ⟨fun t u v => by
      change (t • u) * (show U from v) = algebraMap T U t * (u * (show U from v))
      rw [Algebra.smul_def, mul_assoc]⟩
  let eV : V ≃ₗ[U] U := LinearEquiv.refl U U
  let eW : W ≃ₗ[T] B :=
    { AddEquiv.refl B with
      map_smul' := by
        intro r x
        change algebraMap T B r * (show B from x) = r • (show B from x)
        exact (Algebra.smul_def r (show B from x)).symm }
  let eB : B ≃ₗ[U] BU :=
    { AddEquiv.refl B with
      map_smul' := by
        intro r x
        change r • x = algebraMap U B r * x
        exact Algebra.smul_def r x }
  exact ((TensorProduct.AlgebraTensorModule.congr eV eW).trans
    ((localizedSelfTensor t ht : U ⊗[T] B ≃ₗ[U] B).trans eB)).toModuleIso

section EtaleChart

variable (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

/-- The map from the localized enveloping ring to the diagonal algebra. -/
abbrev localizedMultiplication (t : Envelope R B)
    (h : letI : Algebra (Envelope A B) B := diagonalAlgebra A B
         IsLocalization.Away (balance R A B t) B) :
    Localization.Away t →+* B :=
  IsLocalization.Away.lift t (liftedEtaleDiagonalUnit R A B t h)

@[simp] theorem localizedMultiplication_comp (t : Envelope R B)
    (h : letI : Algebra (Envelope A B) B := diagonalAlgebra A B
         IsLocalization.Away (balance R A B t) B) :
    (localizedMultiplication R A B t h).comp (algebraMap (Envelope R B) (Localization.Away t)) =
      multiplication R B :=
  IsLocalization.Away.lift_comp t (liftedEtaleDiagonalUnit R A B t h)

/-- The actual map from the old envelope to the localized new envelope. -/
abbrev localizedEnvelopeMap (t : Envelope R B) : Envelope R A →+* Localization.Away t :=
  (algebraMap (Envelope R B) (Localization.Away t)).comp (envelopeMap R A B).toRingHom

/-- The scalar extension of the old diagonal to the localized chart
is the new diagonal, with the action of the localized envelope. -/
def localizedDiagonalIso (t : Envelope R B)
    (h : letI : Algebra (Envelope A B) B := diagonalAlgebra A B
         IsLocalization.Away (balance R A B t) B) :
    (ModuleCat.extendScalars (localizedEnvelopeMap R A B t)).obj (diagonal R A) ≅
      (ModuleCat.restrictScalars (localizedMultiplication R A B t h)).obj (ModuleCat.of B B) := by
  let T := Envelope R B
  let U := Localization.Away t
  let f := (envelopeMap R A B).toRingHom
  let ρ := algebraMap T U
  let g := localizedMultiplication R A B t h
  letI : Algebra T B := diagonalAlgebra R B
  letI : Algebra U B := g.toAlgebra
  letI : IsScalarTower T U B :=
    IsScalarTower.of_algebraMap_eq' (localizedMultiplication_comp R A B t h).symm
  letI := isIso_localizedBalancedMultiplication R A B t h
  exact (ModuleCat.extendScalarsComp f ρ).app (diagonal R A) ≪≫
    (ModuleCat.extendScalars ρ).mapIso (extendDiagonalIso R A B) ≪≫
    asIso ((ModuleCat.extendScalars ρ).map (balancedMultiplication R A B)) ≪≫
    extendLocalizedSelf (U := U) t (liftedEtaleDiagonalUnit R A B t h)

/-- The old polynomial diagonal resolution, after flat scalar extension
and relabeling of the augmentation. It is a genuine projective resolution
of the new diagonal over the localized envelope. -/
def localizedChartResolution (R : Type u) [CommRing R] (m : ℕ)
    (B : Type u) [CommRing B] [Algebra R B]
    [Algebra (PolynomialHKR.Poly R m) B]
    [IsScalarTower R (PolynomialHKR.Poly R m) B]
    [Algebra.Etale (PolynomialHKR.Poly R m) B]
    (t : Envelope R B)
    (h : letI : Algebra (Envelope (PolynomialHKR.Poly R m) B) B :=
          diagonalAlgebra (PolynomialHKR.Poly R m) B
         IsLocalization.Away (balance R (PolynomialHKR.Poly R m) B t) B) :
    ProjectiveResolution
      ((ModuleCat.restrictScalars (localizedMultiplication R (PolynomialHKR.Poly R m) B t h)).obj
        (ModuleCat.of B B)) := by
  let A := PolynomialHKR.Poly R m
  let T := Envelope R B
  let U := Localization.Away t
  let F := ModuleCat.extendScalars (localizedEnvelopeMap R A B t)
  have hρ : (algebraMap T U).Flat :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat U (Submonoid.powers t))
  have hF : (localizedEnvelopeMap R A B t).Flat := (envelopeMap_flat R A B).comp hρ
  letI : Limits.PreservesFiniteLimits F := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hF
  letI : F.PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (ModuleCat.extendRestrictScalarsAdj (localizedEnvelopeMap R A B t))
  let P := F.mapProjectiveResolution (PolynomialHKR.diagonalResolution R m)
  exact
    { complex := P.complex
      projective := P.projective
      π := P.π ≫ (ChainComplex.single₀ _).map (localizedDiagonalIso R A B t h).hom
      quasiIso := inferInstance }

end EtaleChart

end TruthMines.Core.Geometry.Hodge.Hochschild
