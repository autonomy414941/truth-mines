import CasselsFiniteGoodModelSupportScratch
import CasselsGoodCompletionLineClassVanishingScratch
import CasselsRationalFunctionFiniteCoefficientsScratch
import CasselsActualCompletionLineClassScratch

set_option autoImplicit false
noncomputable section

namespace CasselsGeometricLineFiniteSupportScratch

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.Local
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology MulAction Filter
open CasselsCompletionUnitProjectionScratch CasselsFiniteGoodModelSupportScratch
open CasselsGoodCompletionLineClassVanishingScratch CasselsRationalFunctionFiniteCoefficientsScratch
open CasselsWeierstrassCompletionTwistScratch CasselsWeierstrassFunctionFieldMapScratch
open CasselsWeierstrassRestrictedTwistScratch CasselsGeometricLocalResidualScratch
open CasselsActualCompletionLineClassScratch CasselsCompletionScalarInflationScratch
open CasselsIntegralCompletionModelScratch CasselsIntegralCompletionPointScratch
open CasselsFiniteCompletionTwistVerticalScratch CasselsFiniteCompletionVerticalBaseScratch
open CasselsVerticalModelTransportScratch
open IsLocalRing
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable [Algebra K L] [IsGalois K L]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]

local notation "G" => Gal(L/K)
local notation "C" => WeierstrassCurve.baseChange W L
local notation "LC" => Affine.FunctionField C

section AtPlace

variable (w : FinPlace L)
local notation "P" => Place.fin w
local notation "F" => Place.Completion (Place.fin w)
local notation "V" => WeierstrassCurve.baseChange W F
local notation "LF" => Affine.FunctionField V
local notation "v" => FinPlace.comap (algebraMap K L) w

attribute [local instance] completionAlg

private abbrev over : (P).comap (algebraMap K L) = Place.fin v :=
  FinPlace.over (i := algebraMap K L) (w := w) rfl

private abbrev S := scalarUnitRep (completionAutHom (K := K) P)
private abbrev D := stabilizer G P

/-- The actual class vanishes after inflation at this upper place. The
hypothesis is the native preimage relation, not a vanishing input. -/
def LocalLineVanishes (a : PointCocycle W (MonoidHom.id G))
    (f : cocycles₂ (twistUnitRep W (MonoidHom.id G) a)) : Prop :=
  ∀ z : H2 (S (K := K) w),
    ((groupCohomology.functor ℤ (D (K := K) w) 2).map
      (scalarCoefficient W (completionAutHom P) (localCocycle W a P))) z =
      H2π _ (completionLineCocycle W P a f) →
    completionAbsoluteInflation (over (K := K) w) z = 0

private theorem completionLine_value (a : PointCocycle W (MonoidHom.id G))
    (f : cocycles₂ (twistUnitRep W (MonoidHom.id G) a)) (s t : D (K := K) w) :
    (show Additive LFˣ from completionLineCocycle W P a f (s,t)).toMul.val =
      functionFieldMap W (completionInclusion (K := K) P)
        (show Additive LCˣ from f (s.val,t.val)).toMul.val := rfl

set_option maxHeartbeats 85000 in
private theorem completionValue_one_of_fraction (hI : IntegralCoefficients V)
    (he : w.relE (algebraMap K L) = 1) {z : LCˣ} (u : BasisFraction L) (hu : Represents W z u)
    (h : ∀ x ∈ u.units, ‖completionInclusion (K := K) P x.val‖ = 1) :
    completionVerticalValue w W hI he (functionFieldMap W (completionInclusion (K := K) P) z.val) = 1 := by
  letI := completionIntegers_isDVR w
  let π₀ := baseUniformizer (K := K) w
  let hp₀ := baseUniformizer_ord w he
  exact basisFraction_image_value_one W (completionInclusion (K := K) P)
    (completionModel V hI) (completionModel_generic V hI)
    (liftCompletionUniformizer w π₀ hp₀) (liftCompletionUniformizer_ne_zero w π₀ hp₀)
    (completion_residue_ker w π₀ hp₀) u hu h

end AtPlace

set_option maxHeartbeats 130000 in
/-- On the true finite-stage rational line cocycle, all scalar
preimages have trivial absolute localization outside finitely many
upper finite places. The exception set is obtained from finitely many
genuine coefficients; it is not supplied as an assumption. -/
theorem geometric_line_eventually_absolute_zero
    (a : PointCocycle W (MonoidHom.id G))
    (f : cocycles₂ (twistUnitRep W (MonoidHom.id G) a)) :
    ∀ᶠ w : FinPlace L in cofinite, LocalLineVanishes W w a f := by
  letI : Fintype G := Fintype.ofFinite G
  letI : (C).IsElliptic := inferInstanceAs (W.map (algebraMap K L)).IsElliptic
  choose u hu using fun q : G × G => exists_basisFraction W (show Additive LCˣ from f q).toMul
  let Hcoeff := nonzeroUnits (curveCoefficients C)
  let Hpts := Finset.univ.biUnion (fun s : G => nonzeroUnits (affineCoordinates C (-a.toFun s)))
  let Hfunc := Finset.univ.biUnion (fun q : G × G => (u q).units)
  let supportUnits := Hcoeff ∪ Hpts ∪ Hfunc
  filter_upwards [finiteGood_cofinite (K := K) supportUnits] with w hw
  let P := Place.fin w
  let F := Place.Completion P
  letI := completionAlg (K := K) P
  letI := completionIntegers_isDVR w
  let V := W.baseChange F
  let f₀ := completionInclusion (K := K) P
  have he : w.relE (algebraMap K L) = 1 := hw.1
  have hCo : Hcoeff ⊆ supportUnits := fun x hx =>
    Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hx)))
  have hP (s : G) : nonzeroUnits (affineCoordinates C (-a.toFun s)) ⊆ supportUnits := fun x hx =>
    Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
      (Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,hx⟩))))
  have hU (q : G × G) : (u q).units ⊆ supportUnits := fun x hx =>
    Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨q,Finset.mem_univ _,hx⟩))
  have hI : IntegralCoefficients V :=
    integral_coefficients_of_values w W (good_norm_le_one w supportUnits (curveCoefficients C) hCo hw)
  have hn : (C).Δ ≠ 0 := (C).isUnit_Δ.ne_zero
  have hΔ : ‖V.Δ‖ = 1 := discriminant_norm_of_values w W
    (good_norm_unit w supportUnits hw (Units.mk0 (C).Δ hn)
      (hCo (nonzeroUnits_mem (curveCoefficients C) (C).Δ (by simp [curveCoefficients]) hn)))
  have hA (s : D (K := K) w) : IntegralPoint V (-(localCocycle W a P).toFun s) := by
    change IntegralPoint V (-(Affine.Point.map (W' := W) f₀ (a.toFun s.val)))
    rw [← map_neg]
    exact integral_point_map_of_values w W (-a.toFun s.val)
      (good_norm_le_one w supportUnits (affineCoordinates C (-a.toFun s.val)) (hP s.val) hw)
  have hv (s t : D (K := K) w) :
      completionVerticalValue w W hI he (show Additive (Affine.FunctionField V)ˣ from
        completionLineCocycle W P a f (s,t)).toMul.val = 1 := by
    rw [completionLine_value W w a f s t]
    exact completionValue_one_of_fraction W w hI he (u (s.val,t.val)) (hu (s.val,t.val))
      (fun x hx => good_norm_unit w supportUnits hw x (hU (s.val,t.val) hx))
  intro z hz
  exact goodCompletion_line_preimage_vanishes w W hI hΔ he (localCocycle W a P)
    hA (completionLineCocycle W P a f) hv z hz

#print axioms geometric_line_eventually_absolute_zero

end CasselsGeometricLineFiniteSupportScratch
