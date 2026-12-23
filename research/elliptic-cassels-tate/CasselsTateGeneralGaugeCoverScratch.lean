import CasselsTateGaugeLineCorrectionScratch
import CasselsTateFiniteGaugeScalarScratch
import CasselsLocalScalarFiniteDescentScratch
import CasselsWeierstrassLineNaturalityScratch
import CasselsNormalEmbeddingComparisonScratch

set_option autoImplicit false
noncomputable section

namespace CasselsTateGeneralGaugeCoverScratch

open WeierstrassCurve Affine CategoryTheory Rep groupCohomology
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassFunctionFieldMapScratch
open CasselsWeierstrassAnyTranslationScratch CasselsWeierstrassAnyTranslationNaturalityScratch
open CasselsWeierstrassTwistScratch (pointCoeff)
open CasselsGeometricLocalResidualScratch CasselsTwistedLineCochainScratch
open CasselsGeometricLineScalarCocycleScratch
open CasselsWeierstrassLineNaturalityScratch CasselsRationalConstantsDescentScratch
open CasselsNormalEmbeddingComparisonScratch CasselsScalarObstructionLiftScratch
open CasselsTateGaugeTranslationScratch CasselsTateGaugeLineCorrectionScratch
open CasselsFiniteWeierstrassLineDivisorScratch CasselsNativeScalarLiftScratch
open CasselsLocalScalarFiniteDescentScratch CasselsTateFiniteGaugeScalarScratch
open scoped Classical

variable {K F T : Type} [Field K] [Field F] [Field T] [Algebra K F] [Algebra K T]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
local notation "V" => W.baseChange F
local notation "L" => Affine.FunctionField (W.baseChange F)
local notation "M" => Affine.FunctionField (W.baseChange T)
local notation "E" => Affine.Point (W.baseChange F)
local instance : (W.baseChange F).IsElliptic := inferInstanceAs (W.map (algebraMap K F)).IsElliptic
local instance : (W.baseChange T).IsElliptic := inferInstanceAs (W.map (algebraMap K T)).IsElliptic

variable {D D' : Type} [Group D] [Group D'] [CharZero F] [CharZero T] [IsAlgClosed T]
variable (σ : D →* Gal(F/K)) (τ : D' →* Gal(T/K))

def chord (b : PointCocycle W σ) (Q : E) (g : D) :=
  lineUnit V Q (-b.toFun g)

def unitBoundary {B U : Type} [Group B] [CommGroup U] [MulDistribMulAction B U]
    (u : B → U) (g h : B) : U :=
  (g • u h) / u (g*h) * u g

def gaugeUnit (Q : E) : Lˣ →* Lˣ :=
  Units.map (translationHom V (-Q)).toRingHom.toMonoidHom

private theorem gaugeUnit_push (ν : F →ₐ[K] T) (Q : E) (u : Lˣ) :
    Units.map (functionFieldMap W ν).toMonoidHom (gaugeUnit W Q u) =
      gaugeUnit W (Point.map ν Q) (Units.map (functionFieldMap W ν).toMonoidHom u) := by
  apply Units.ext
  change functionFieldMap W ν (translationHom V (-Q) u.val) =
      translationHom (W.baseChange T) (-(Point.map ν Q)) (functionFieldMap W ν u.val)
  have h := DFunLike.congr_fun (functionFieldMap_translation W ν (-Q)) u.val
  rw [map_neg] at h
  exact h

private theorem map_unitBoundary {D0 D1 U Z : Type} [Group D0] [Group D1]
    [CommGroup U] [CommGroup Z] [MulDistribMulAction D0 U] [MulDistribMulAction D1 Z]
    (q : D1 →* D0) (i : U →* Z) (p : D0 → U) (hi : ∀ g x, i (q g • x) = g • i x) (g h : D1) :
    i (unitBoundary p (q g) (q h)) = unitBoundary (fun g => i (p (q g))) g h := by
  simp only [unitBoundary,map_mul,map_div,hi]

theorem gauge_units_on_cover (ν : F →ₐ[K] T) (j : D' →* D)
    (hj : Function.Surjective j)
    (hπ : ∀ g, ν.comp (σ (j g)).toAlgHom = (τ g).toAlgHom.comp ν)
    (a b : PointCocycle W (σ)) (Q : E) :
    let a' := translatedCocycle W (σ) a Q
    letI := restrictedRationalUnitAction W σ a'
    ∀ g h, ∃ t : Fˣ, Units.map (algebraMap F L).toMonoidHom t =
      lineCochain W (σ) a' b g h /
      gaugeUnit W Q (lineCochain W (σ) a b g h) /
      unitBoundary (chord W σ b Q) g h := by
  let a' := translatedCocycle W (σ) a Q
  letI := restrictedRationalUnitAction W σ a'
  let q := j
  let hq := hπ
  let A := a.push W (σ) (τ) q ν hq
  let B := b.push W (σ) (τ) q ν hq
  let A' := translatedCocycle W (τ) A (Point.map ν Q)
  letI := restrictedRationalUnitAction W τ A'
  let i := Units.map (functionFieldMap W ν).toMonoidHom
  have hA : a'.push W (σ) (τ) q ν hq = A' :=
    translatedCocycle_push W (σ) (τ) q ν hq a Q
  have ha (g h : D') : i (lineCochain W (σ) a b (q g) (q h)) =
      lineCochain W (τ) A B g h :=
    lineCochain_push W (σ) (τ) q ν hq a b g h
  have hb (g h : D') : i (lineCochain W (σ) a' b (q g) (q h)) =
      lineCochain W (τ) A' B g h := by
    have h₀ := lineCochain_push W (σ) (τ) q ν hq a' b g h
    rw [hA] at h₀
    exact h₀
  have he (g : D') (u : Lˣ) : i (q g • u) = g • i u := by
    apply Units.ext
    have h₀ := twistMap_push W (σ) (τ) q ν hq a' g u.val
    rw [hA] at h₀
    exact h₀
  have hp (g : D') : i (chord W σ b Q (q g)) = chord W τ B (Point.map ν Q) g := by
    unfold chord
    rw [lineUnit_natural,map_neg]
    rfl
  dsimp only
  intro g h
  obtain ⟨g,rfl⟩ := hj g
  obtain ⟨h,rfl⟩ := hj h
  obtain ⟨t,ht⟩ := geometric_gauge_line_scalar W (τ) A B (Point.map ν Q) g h
  have hh : i (lineCochain W (σ) a' b (q g) (q h) /
      gaugeUnit W Q (lineCochain W (σ) a b (q g) (q h)) /
      unitBoundary (chord W σ b Q) (q g) (q h)) =
      lineCochain W (τ) A' B g h /
      gaugeUnit W (Point.map ν Q) (lineCochain W (τ) A B g h) /
      unitBoundary (chord W τ B (Point.map ν Q)) g h := by
    rw [map_div,map_div,hb,gaugeUnit_push,ha,map_unitBoundary q i (chord W σ b Q) he,funext hp]
  exact scalarUnit_descends_by_angular W ν _ t (hh.trans ht.symm)

#print axioms gauge_units_on_cover

end CasselsTateGeneralGaugeCoverScratch
