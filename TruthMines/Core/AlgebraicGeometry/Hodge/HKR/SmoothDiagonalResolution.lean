module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.SmoothLocalDiagonal

/-!
# A single projective Koszul resolution on a neighbourhood of the smooth diagonal

The global lifted generators give a complex over one principal open of
the enveloping algebra that contains the entire diagonal. It is exact
at every maximal localization, either by an étale chart at the
diagonal or by the wedge homotopy off the diagonal.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open TensorProduct TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR.Koszul

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

universe u

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] [Algebra.Smooth R A]

/-- A single denominator supplied by the determinant trick. -/
def smoothDiagonalDenominator : Envelope R A :=
  (exists_diagonalLift_denominator R A).choose

theorem smoothDiagonalDenominator_mem :
    smoothDiagonalDenominator R A - 1 ∈ KaehlerDifferential.ideal R A :=
  (exists_diagonalLift_denominator R A).choose_spec.1

theorem smoothDiagonalDenominator_smul (x : Envelope R A)
    (hx : x ∈ KaehlerDifferential.ideal R A) :
    smoothDiagonalDenominator R A * x ∈ LinearMap.range (diagonalLift R A) :=
  (exists_diagonalLift_denominator R A).choose_spec.2 x hx

/-- The genuine envelope localized on a neighbourhood of the whole diagonal. -/
abbrev smoothDiagonalEnvelope := Localization.Away (smoothDiagonalDenominator R A)

/-- The actual multiplication map over the chosen open. -/
abbrev smoothDiagonalMultiplication : smoothDiagonalEnvelope R A →+* A :=
  liftedMultiplication R A _ (smoothDiagonalDenominator_mem R A)

/-- The projective generator module of the diagonal ideal over the chosen open. -/
abbrev smoothDiagonalGenerators :=
  smoothDiagonalEnvelope R A ⊗[Envelope R A] diagonalGenerators R A

/-- The global diagonal covector, after localization on that open. -/
def smoothDiagonalCovector :
    smoothDiagonalGenerators R A →ₗ[smoothDiagonalEnvelope R A] smoothDiagonalEnvelope R A :=
  extendCovector (smoothDiagonalEnvelope R A) (diagonalLift R A)

theorem smoothDiagonalCovector_range :
    LinearMap.range (smoothDiagonalCovector R A) =
      RingHom.ker (smoothDiagonalMultiplication R A) :=
  localizedDiagonalLift_range R A _ (smoothDiagonalDenominator_mem R A)
    (smoothDiagonalDenominator_smul R A)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 450000 in
/-- A flat coefficient algebra on which the lifted diagonal generators
generate the extended ideal has a positively exact Koszul complex. -/
theorem exact_smoothDiagonal_of_generates (U : Type u) [CommRing U] [dU : Algebra (Envelope R A) U]
    [Module.Flat (Envelope R A) U]
    (f : U ⊗[Envelope R A] diagonalGenerators R A →ₗ[U] U)
    (hf : LinearMap.range f = (KaehlerDifferential.ideal R A).map (algebraMap (Envelope R A) U))
    (n : ℕ) : Function.Exact (contract f (n + 1)) (contract f n) := by
  apply exact_contract_of_maximal
  intro q hq
  let D := Envelope R A
  let L := Localization.AtPrime q
  let I := KaehlerDifferential.ideal R A
  let J := I.map (algebraMap D U)
  by_cases hj : J ≤ q
  · let uL : Algebra U L := inferInstance
    let dL : Algebra D L := ((algebraMap U L).comp (algebraMap D U)).toAlgebra
    let : Module D L := dL.toModule
    let : SMul D L := dL.toSMul
    let : @IsScalarTower D U L dU.toSMul uL.toSMul dL.toSMul :=
      @IsScalarTower.of_algebraMap_eq' D U L _ _ _ dU uL dL rfl
    let aD : Algebra A D := inferInstance
    let aL : Algebra A L := ((algebraMap D L).comp (algebraMap A D)).toAlgebra
    let : Module A L := aL.toModule
    let : SMul A L := aL.toSMul
    let : @IsScalarTower A D L aD.toSMul dL.toSMul aL.toSMul :=
      @IsScalarTower.of_algebraMap_eq' A D L _ _ _ aD dL aL rfl
    let : @IsScalarTower D L L dL.toSMul (inferInstance : SMul L L) dL.toSMul :=
      ⟨fun d x y => by
        change (algebraMap D L d * x) * y = algebraMap D L d * (x * y)
        rw [mul_assoc]⟩
    let uFlat : Module.Flat U L := IsLocalization.flat L q.primeCompl
    let dFlat : Module.Flat D L := Module.Flat.trans D U L
    have hJ : I.map (algebraMap D L) = J.map (algebraMap U L) := by
      dsimp only [J]
      rw [Ideal.map_map]
      rfl
    have hmax : I.map (algebraMap D L) ≤ IsLocalRing.maximalIdeal L := by
      rw [hJ]
      exact (Ideal.map_mono hj).trans (IsLocalization.AtPrime.map_eq_maximalIdeal q L).le
    have hrange : LinearMap.range (extendCovector L f) = I.map (algebraMap D L) := by
      rw [range_extendCovector, hf, hJ]
    let eV : L ⊗[U] (U ⊗[D] diagonalGenerators R A) ≃ₗ[L] L ⊗[A] Ω[A⁄R] :=
      (AlgebraTensorModule.cancelBaseChange D U L L (diagonalGenerators R A)).trans
        (AlgebraTensorModule.cancelBaseChange A D L L Ω[A⁄R])
    exact @smoothLocalDiagonal_exact R A _ _ _ L _ _ dL dFlat aL
      (inferInstance) _ hmax _ _ _ _ (extendCovector L f) hrange eV n
  · obtain ⟨x, hx, hxq⟩ := IsConcreteLE.not_le_iff_exists.mp hj
    have hx' : x ∈ LinearMap.range f := hf.symm ▸ hx
    obtain ⟨v, rfl⟩ := hx'
    have hu : IsUnit (algebraMap U L (f v)) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff L q _).mpr hxq
    obtain ⟨u, hu⟩ := hu
    let w : L ⊗[U] (U ⊗[D] diagonalGenerators R A) := (↑u⁻¹ : L) • ((1 : L) ⊗ₜ[U] v)
    have hw : extendCovector L f w = 1 := by
      change extendCovector L f ((↑u⁻¹ : L) • ((1 : L) ⊗ₜ[U] v)) = 1
      rw [map_smul]
      have hv : extendCovector L f ((1 : L) ⊗ₜ[U] v) = algebraMap U L (f v) :=
        (extendCovector_tmul L f 1 v).trans (mul_one _)
      rw [hv, smul_eq_mul, ← hu, Units.inv_mul]
    exact exact_contract_of_hits_one (extendCovector L f) w hw n

/-- The actual smooth projective Koszul complex is exact in every
positive degree. No constancy of the relative dimension is used. -/
theorem exact_smoothDiagonalCovector (n : ℕ) :
    Function.Exact (contract (smoothDiagonalCovector R A) (n + 1))
      (contract (smoothDiagonalCovector R A) n) := by
  have h : LinearMap.range (smoothDiagonalCovector R A) =
      (KaehlerDifferential.ideal R A).map
        (algebraMap (Envelope R A) (smoothDiagonalEnvelope R A)) := by
    rw [smoothDiagonalCovector_range]
    unfold smoothDiagonalMultiplication liftedMultiplication
    rw [ker_away_lift]
    rfl
  exact exact_smoothDiagonal_of_generates R A (smoothDiagonalEnvelope R A)
    (smoothDiagonalCovector R A) h n

/-- The smooth diagonal quotient has an actual projective Koszul resolution
over a neighbourhood of the diagonal inside its original envelope. -/
def smoothDiagonalResolution :
    CategoryTheory.ProjectiveResolution (quotientModule (smoothDiagonalMultiplication R A)) :=
  covectorResolution (smoothDiagonalMultiplication R A) (smoothDiagonalCovector R A)
    (liftedMultiplication_surjective R A _ (smoothDiagonalDenominator_mem R A))
    (smoothDiagonalCovector_range R A) (exact_smoothDiagonalCovector R A)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
