module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.SmoothDiagonalResolution
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.CovectorComplexBaseChange
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ZeroDifferentialHomology

/-!
# Smooth affine Hochschild–Kostant–Rosenberg

For a smooth commutative algebra over an arbitrary commutative ring,
the ordinary relative enveloping-algebra Tor is the exterior power of
the actual Kähler differentials in every degree. The comparison is
computed with the projective Koszul resolution of the smooth diagonal
on one principal open containing the whole diagonal. On multiplying
the two factors, the differential becomes zero.

The result is the affine homological statement of Loday, *Cyclic
Homology*, §§3.4.4–3.4.9. It asserts neither a bar-chain multiplicative
comparison nor a scheme-level HKR decomposition.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ChangeOfRings
open TensorProduct

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

universe u

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] [Algebra.Smooth R A]

/-- The actual complex computing Hochschild homology from the smooth
diagonal resolution, before taking homology. -/
abbrev smoothReducedComplex : ChainComplex (ModuleCat.{u} A) ℕ :=
  ((ModuleCat.extendScalars (smoothDiagonalMultiplication R A)).mapHomologicalComplex _).obj
    (smoothDiagonalResolution R A).complex

/-- Flat localization away from the chosen denominator extends the actual
diagonal to the quotient module of the localized multiplication. -/
def smoothDiagonalExtensionIso :
    (ModuleCat.extendScalars
      (algebraMap (Envelope R A) (smoothDiagonalEnvelope R A))).obj (diagonal R A) ≅
      quotientModule (smoothDiagonalMultiplication R A) := by
  let D := Envelope R A
  let d := smoothDiagonalDenominator R A
  let U := smoothDiagonalEnvelope R A
  let β := smoothDiagonalMultiplication R A
  letI : Algebra D A := diagonalAlgebra R A
  letI : Algebra U A := β.toAlgebra
  letI : IsScalarTower D U A := IsScalarTower.of_algebraMap_eq'
    (liftedMultiplication_comp R A d (smoothDiagonalDenominator_mem R A)).symm
  have hβ : IsUnit (multiplication R A d) := by
    rw [diagonalDenominator_maps_one R A (smoothDiagonalDenominator_mem R A)]
    exact isUnit_one
  exact extendLocalizedSelf (U := U) d hβ

/-- The localization of the enveloping algebra used for the smooth diagonal is flat. -/
theorem smoothDiagonalLocalization_flat :
    (algebraMap (Envelope R A) (smoothDiagonalEnvelope R A)).Flat :=
  RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat (smoothDiagonalEnvelope R A) (Submonoid.powers (smoothDiagonalDenominator R A)))

/-- Compare derived scalar extension on the original diagonal to the
same scalar extension over the localized diagonal. -/
def relativeToSmoothLocalDerived (n : ℕ) :
    relative R A n ≅ ((ModuleCat.extendScalars (smoothDiagonalMultiplication R A)).leftDerived n).obj
      (quotientModule (smoothDiagonalMultiplication R A)) :=
  let α := algebraMap (Envelope R A) (smoothDiagonalEnvelope R A)
  let β := smoothDiagonalMultiplication R A
  let hαβ := liftedMultiplication_comp R A (smoothDiagonalDenominator R A)
    (smoothDiagonalDenominator_mem R A)
  flatExtensionCompositionOfCompEq α β (smoothDiagonalLocalization_flat R A)
    (diagonal R A) hαβ n ≪≫
      ((ModuleCat.extendScalars β).leftDerived n).mapIso (smoothDiagonalExtensionIso R A)

/-- Derived scalar extension over the original envelope computed with
the actual resolution on the open that contains the diagonal. -/
def relativeToSmoothDiagonalHomology (n : ℕ) :
    relative R A n ≅ (smoothReducedComplex R A).homology n :=
  relativeToSmoothLocalDerived R A n ≪≫
    (smoothDiagonalResolution R A).isoLeftDerivedObj
      (ModuleCat.extendScalars (smoothDiagonalMultiplication R A)) n

set_option backward.isDefEq.respectTransparency false in
/-- After multiplication of the two factors, the Koszul differentials vanish. -/
theorem smoothReducedComplex_d_zero (i j : ℕ) : (smoothReducedComplex R A).d i j = 0 := by
  let U := smoothDiagonalEnvelope R A
  let V := smoothDiagonalGenerators R A
  let f := smoothDiagonalCovector R A
  let β := smoothDiagonalMultiplication R A
  let : Algebra U A := β.toAlgebra
  have hf (x : V) : algebraMap U A (f x) = 0 := by
    have hx : f x ∈ LinearMap.range f := LinearMap.mem_range_self f x
    rw [smoothDiagonalCovector_range R A] at hx
    exact hx
  have hZero : extendCovector A f = 0 := extendCovector_eq_zero f hf
  let e : smoothReducedComplex R A ≅ covectorComplex (0 : (A ⊗[U] V) →ₗ[A] A) :=
    extendCovectorComplex (B := A) f ≪≫ eqToIso (congrArg covectorComplex hZero)
  have : IsIso (e.hom.f j) := (HomologicalComplex.Hom.isoApp e j).isIso_hom
  apply (cancel_mono (e.hom.f j)).mp
  rw [← e.hom.comm, covectorZero_d, comp_zero, zero_comp]

/-- Homology of the reduced smooth resolution is its term in each degree. -/
def smoothDiagonalHomologyIso (n : ℕ) :
    (smoothReducedComplex R A).homology n ≅ (smoothReducedComplex R A).X n :=
  ResolvedCap.zeroTermIso (smoothReducedComplex R A) (smoothReducedComplex_d_zero R A) n

/-- Reducing the chosen scalar extensions of the degree-one generators
recovers the actual Kähler module. -/
def smoothGeneratorReduction :
    letI : Algebra (smoothDiagonalEnvelope R A) A := (smoothDiagonalMultiplication R A).toAlgebra
    (A ⊗[smoothDiagonalEnvelope R A] smoothDiagonalGenerators R A) ≃ₗ[A] Ω[A⁄R] := by
  let D := Envelope R A
  let d := smoothDiagonalDenominator R A
  let U := smoothDiagonalEnvelope R A
  let β := smoothDiagonalMultiplication R A
  letI : Algebra D A := diagonalAlgebra R A
  letI : Algebra U A := β.toAlgebra
  letI : IsScalarTower D U A :=
    IsScalarTower.of_algebraMap_eq' (liftedMultiplication_comp R A d
      (smoothDiagonalDenominator_mem R A)).symm
  have hAAD : algebraMap A A = (algebraMap D A).comp (algebraMap A D) := by
    apply RingHom.ext
    intro a
    change a = multiplication R A (a ⊗ₜ[R] 1)
    change a = a * 1
    rw [mul_one]
  letI : IsScalarTower A D A := IsScalarTower.of_algebraMap_eq' hAAD
  exact (AlgebraTensorModule.cancelBaseChange D U A A (diagonalGenerators R A)).trans
    ((AlgebraTensorModule.cancelBaseChange A D A A Ω[A⁄R]).trans (TensorProduct.lid A Ω[A⁄R]))

/-- The inclusion of a differential into each scalar extension
reduces to the differential itself. -/
theorem smoothGeneratorReduction_one (w : Ω[A⁄R]) :
    letI : Algebra (smoothDiagonalEnvelope R A) A := (smoothDiagonalMultiplication R A).toAlgebra
    smoothGeneratorReduction R A ((1 : A) ⊗ₜ[smoothDiagonalEnvelope R A]
      ((1 : smoothDiagonalEnvelope R A) ⊗ₜ[Envelope R A] ((1 : Envelope R A) ⊗ₜ[A] w))) = w := by
  simp only [smoothGeneratorReduction, LinearEquiv.trans_apply,
    AlgebraTensorModule.cancelBaseChange_tmul, one_smul, TensorProduct.lid_tmul]

/-- The term of the reduced complex compared with the exterior power
of the actual Kähler module, using the homogeneous scalar extension. -/
def smoothReducedExteriorIso (n : ℕ) :
    (smoothReducedComplex R A).X n ≅ ModuleCat.of A (⋀[A]^n Ω[A⁄R]) := by
  let U := smoothDiagonalEnvelope R A
  let V := smoothDiagonalGenerators R A
  letI : Algebra U A := (smoothDiagonalMultiplication R A).toAlgebra
  exact extendScalarsTensorIso (B := A) (ModuleCat.of U (⋀[U]^n V)) ≪≫
    (exteriorBaseChange U A V n).toModuleIso ≪≫
      (exteriorGeneratorEquiv (smoothGeneratorReduction R A) n).toModuleIso

/-- The all-degree Hochschild–Kostant–Rosenberg comparison for every smooth
commutative algebra over a commutative base. The isomorphism retains the
actual algebra action on the native relative Hochschild module. -/
def smoothAffineHKR (n : ℕ) : relative R A n ≅ ModuleCat.of A (⋀[A]^n Ω[A⁄R]) :=
  relativeToSmoothDiagonalHomology R A n ≪≫ smoothDiagonalHomologyIso R A n ≪≫
    smoothReducedExteriorIso R A n

/-- The native Tor class of the exterior product of the lifted
degree-one generators in the reduced smooth diagonal resolution. -/
def smoothDiagonalExteriorClass (n : ℕ) (w : Fin n → Ω[A⁄R]) : relative R A n :=
  (relativeToSmoothDiagonalHomology R A n ≪≫ smoothDiagonalHomologyIso R A n).inv
    ((1 : A) ⊗ₜ[smoothDiagonalEnvelope R A,smoothDiagonalMultiplication R A]
      exteriorPower.ιMulti (smoothDiagonalEnvelope R A) n
        (fun i => (1 : smoothDiagonalEnvelope R A) ⊗ₜ[Envelope R A] ((1 : Envelope R A) ⊗ₜ[A] w i)))

/-- The comparison sends native Tor classes of the lifted generators
to the actual wedges of the input Kähler differentials. -/
theorem smoothAffineHKR_on_wedge (n : ℕ) (w : Fin n → Ω[A⁄R]) :
    (smoothAffineHKR R A n).hom (smoothDiagonalExteriorClass R A n w) =
      exteriorPower.ιMulti A n w := by
  let U := smoothDiagonalEnvelope R A
  let V := smoothDiagonalGenerators R A
  let : Algebra U A := (smoothDiagonalMultiplication R A).toAlgebra
  let e := relativeToSmoothDiagonalHomology R A n ≪≫ smoothDiagonalHomologyIso R A n
  let z : (smoothReducedComplex R A).X n :=
    ((1 : A) ⊗ₜ[U,smoothDiagonalMultiplication R A] exteriorPower.ιMulti U n
      (fun i => (1 : U) ⊗ₜ[Envelope R A] ((1 : Envelope R A) ⊗ₜ[A] w i)))
  change (e ≪≫ smoothReducedExteriorIso R A n).hom (e.inv z) = _
  rw [Iso.trans_hom, ModuleCat.comp_apply, ModuleCat.hom_inv_apply]
  change (exteriorGeneratorEquiv (smoothGeneratorReduction R A) n)
      (exteriorBaseChange U A V n
        ((extendScalarsTensorIso (B := A) (ModuleCat.of U (⋀[U]^n V))).hom z)) = _
  let wU : Fin n → V := fun i => (1 : U) ⊗ₜ[Envelope R A] ((1 : Envelope R A) ⊗ₜ[A] w i)
  have ht : (extendScalarsTensorIso (B := A) (ModuleCat.of U (⋀[U]^n V))).hom z =
      (1 : A) ⊗ₜ[U] exteriorPower.ιMulti U n wU :=
    extendScalarsTensorIso_tmul (ModuleCat.of U (⋀[U]^n V)) 1 (exteriorPower.ιMulti U n wU)
  rw [ht, exteriorBaseChange_tmul_ιMulti, one_smul]
  change exteriorPower.map n (smoothGeneratorReduction R A).toLinearMap
      (exteriorPower.ιMulti A n _) = _
  rw [exteriorPower.map_apply_ιMulti]
  congr 1
  funext i
  exact smoothGeneratorReduction_one R A (w i)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
