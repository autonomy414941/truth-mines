import CasselsTateGaugeLineCorrectionScratch
import CasselsTateSameStagePairingScratch
import CasselsWeierstrassLineNaturalityScratch
import CasselsNormalEmbeddingComparisonScratch

set_option autoImplicit false
noncomputable section

namespace CasselsTateFiniteGaugeScalarScratch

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
open CasselsTateSameStagePairingScratch
open scoped Classical

variable {K F T : Type} [Field K] [Field F] [Field T] [Algebra K F] [Algebra K T]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
local notation "V" => W.baseChange F
local notation "L" => Affine.FunctionField (W.baseChange F)
local notation "M" => Affine.FunctionField (W.baseChange T)
local notation "E" => Affine.Point (W.baseChange F)
local instance : (W.baseChange F).IsElliptic := inferInstanceAs (W.map (algebraMap K F)).IsElliptic
local instance : (W.baseChange T).IsElliptic := inferInstanceAs (W.map (algebraMap K T)).IsElliptic

section General

variable {G H : Type} [Group G] [Group H]
variable (σ : G →* Gal(F/K)) (τ : H →* Gal(T/K)) (p : H →* G) (ν : F →ₐ[K] T)
variable (hν : ∀ g, ν.comp (σ (p g)).toAlgHom = (τ g).toAlgHom.comp ν)

/-- Change of the point representative commutes with change of the
actual coefficient field and restriction of automorphisms. -/
theorem translatedCocycle_push (a : PointCocycle W σ) (Q : E) :
    (translatedCocycle W σ a Q).push W σ τ p ν hν =
      translatedCocycle W τ (a.push W σ τ p ν hν) (Point.map ν Q) := by
  have he (g : H) : Point.map ν (a.toFun (p g) + Q - pointCoeff W (σ (p g)) Q) =
      Point.map ν (a.toFun (p g)) + Point.map ν Q - pointCoeff W (τ g) (Point.map ν Q) := by
    rw [map_sub,map_add]
    have hq : Point.map ν (Point.map (W' := W) (σ (p g)).toAlgHom Q) =
        Point.map (W' := W) (τ g).toAlgHom (Point.map ν Q) := by
      rw [Point.map_map,Point.map_map,hν]
    exact congrArg (fun R => Point.map ν (a.toFun (p g)) + Point.map ν Q - R) hq
  cases a
  change PointCocycle.mk _ _ = PointCocycle.mk _ _
  congr 1
  exact funext he

private def gaugeUnit (Q : E) : Lˣ →* Lˣ :=
  Units.map (translationHom V (-Q)).toRingHom.toMonoidHom

private theorem gaugeUnit_push (Q : E) (u : Lˣ) :
    Units.map (functionFieldMap W ν).toMonoidHom (gaugeUnit W Q u) =
      gaugeUnit W (Point.map ν Q) (Units.map (functionFieldMap W ν).toMonoidHom u) := by
  apply Units.ext
  change functionFieldMap W ν (translationHom V (-Q) u.val) =
      translationHom (W.baseChange T) (-(Point.map ν Q)) (functionFieldMap W ν u.val)
  have h := DFunLike.congr_fun (functionFieldMap_translation W ν (-Q)) u.val
  rw [map_neg] at h
  exact h

end General

section Finite

variable [IsGalois K F] [IsGalois K T] [IsAlgClosed T]
local notation "G" => Gal(F/K)
local notation "H" => Gal(T/K)

private def chord (b : PointCocycle W (MonoidHom.id G)) (Q : E) (g : G) :=
  lineUnit V Q (-b.toFun g)

private def unitBoundary {D U : Type} [Group D] [CommGroup U] [MulDistribMulAction D U]
    (u : D → U) (g h : D) : U :=
  (g • u h) / u (g*h) * u g

private theorem map_unitBoundary {D D' U Z : Type} [Group D] [Group D']
    [CommGroup U] [CommGroup Z] [MulDistribMulAction D U] [MulDistribMulAction D' Z]
    (q : D' →* D) (i : U →* Z) (p : D → U) (hi : ∀ g x, i (q g • x) = g • i x) (g h : D') :
    i (unitBoundary p (q g) (q h)) = unitBoundary (fun g => i (p (q g))) g h := by
  simp only [unitBoundary,map_mul,map_div,hi]

private theorem tag_unitBoundary {D U : Type} [Group D] [CommGroup U] [MulDistribMulAction D U]
    (p : D → U) (g h : D) :
    Additive.ofMul (unitBoundary p g h) =
      d₁ (action (Rep.ofMulDistribMulAction D U)) (fun g => Additive.ofMul (p g)) g h := by
  simp only [unitBoundary,ofMul_mul,ofMul_div,d₁]
  rfl

private theorem finite_gauge_units (ν : F →ₐ[K] T)
    (a b : PointCocycle W (MonoidHom.id G)) (Q : E) :
    let a' := translatedCocycle W (MonoidHom.id G) a Q
    letI := rationalUnitAction W a'
    ∀ g h, ∃ t : Fˣ, Units.map (algebraMap F L).toMonoidHom t =
      lineCochain W (MonoidHom.id G) a' b g h /
      gaugeUnit W Q (lineCochain W (MonoidHom.id G) a b g h) /
      unitBoundary (chord W b Q) g h := by
  let a' := translatedCocycle W (MonoidHom.id G) a Q
  letI := rationalUnitAction W a'
  let q := restrictAlong ν
  let hq (g : H) : ν.comp (q g).toAlgHom = g.toAlgHom.comp ν :=
    AlgHom.ext (restrictAlong_commutes ν g)
  let A := a.push W (MonoidHom.id G) (MonoidHom.id H) q ν hq
  let B := b.push W (MonoidHom.id G) (MonoidHom.id H) q ν hq
  let A' := translatedCocycle W (MonoidHom.id H) A (Point.map ν Q)
  letI := rationalUnitAction W A'
  let i := Units.map (functionFieldMap W ν).toMonoidHom
  have hA : a'.push W (MonoidHom.id G) (MonoidHom.id H) q ν hq = A' :=
    translatedCocycle_push W (MonoidHom.id G) (MonoidHom.id H) q ν hq a Q
  have ha (g h : H) : i (lineCochain W (MonoidHom.id G) a b (q g) (q h)) =
      lineCochain W (MonoidHom.id H) A B g h :=
    lineCochain_push W (MonoidHom.id G) (MonoidHom.id H) q ν hq a b g h
  have hb (g h : H) : i (lineCochain W (MonoidHom.id G) a' b (q g) (q h)) =
      lineCochain W (MonoidHom.id H) A' B g h := by
    have h₀ := lineCochain_push W (MonoidHom.id G) (MonoidHom.id H) q ν hq a' b g h
    rw [hA] at h₀
    exact h₀
  have he (g : H) (u : Lˣ) : i (q g • u) = g • i u := by
    apply Units.ext
    have h₀ := twistMap_push W (MonoidHom.id G) (MonoidHom.id H) q ν hq a' g u.val
    rw [hA] at h₀
    exact h₀
  have hp (g : H) : i (chord W b Q (q g)) = chord W B (Point.map ν Q) g := by
    unfold chord
    rw [lineUnit_natural,map_neg]
    rfl
  dsimp only
  intro g h
  obtain ⟨g,rfl⟩ := restrictAlong_surjective ν g
  obtain ⟨h,rfl⟩ := restrictAlong_surjective ν h
  obtain ⟨t,ht⟩ := geometric_gauge_line_scalar W (MonoidHom.id H) A B (Point.map ν Q) g h
  have hh : i (lineCochain W (MonoidHom.id G) a' b (q g) (q h) /
      gaugeUnit W Q (lineCochain W (MonoidHom.id G) a b (q g) (q h)) /
      unitBoundary (chord W b Q) (q g) (q h)) =
      lineCochain W (MonoidHom.id H) A' B g h /
      gaugeUnit W (Point.map ν Q) (lineCochain W (MonoidHom.id H) A B g h) /
      unitBoundary (chord W B (Point.map ν Q)) g h := by
    rw [map_div,map_div,hb,gaugeUnit_push,ha,map_unitBoundary q i (chord W b Q) he,funext hp]
  exact scalarUnit_descends W ν _ t (hh.trans ht.symm)

private theorem scalar_ratio {U B : Type} [CommGroup U] [CommGroup B]
    (j : U →* B) (t t₀ s : U) (l l₀ d : B) (hs : j s = l/l₀/d) :
    Additive.ofMul (j (s*t₀/t)) =
      Additive.ofMul (l/j t) - Additive.ofMul (l₀/j t₀) - Additive.ofMul d := by
  simp only [map_div,map_mul,hs,ofMul_div,ofMul_mul]
  abel

/-- After change of the first point representative, actual
corrected classes differ by a single global scalar class, modulo
the genuine induced translation homomorphism. -/
theorem finite_gauge_corrected_class (ν : F →ₐ[K] T)
    (a b : PointCocycle W (MonoidHom.id G)) (Q : E) :
    let a' := translatedCocycle W (MonoidHom.id G) a Q
    let B := twistUnitRep W (MonoidHom.id G) a
    let B' := twistUnitRep W (MonoidHom.id G) a'
    ∀ (f : cocycles₂ B) (f' : cocycles₂ B') (t t' : G → G → Fˣ),
      (∀ g h, f (g,h) = Additive.ofMul (lineCochain W (MonoidHom.id G) a b g h /
        Units.map (algebraMap F L).toMonoidHom (t g h))) →
      (∀ g h, f' (g,h) = Additive.ofMul (lineCochain W (MonoidHom.id G) a' b g h /
        Units.map (algebraMap F L).toMonoidHom (t' g h))) →
      ∃ x : H2 (scalarUnitRep (MonoidHom.id G)),
        let d := mapCocycles₂ (MonoidHom.id G) (translatedTwistCoefficient W (MonoidHom.id G) a Q) f
        ((groupCohomology.functor ℤ G 2).map (scalarCoefficient W (MonoidHom.id G) a')) x =
          H2π B' (f' - d) := by
  intro a' B B' f f' t t' hf hf'
  letI := rationalUnitAction W a'
  let S := scalarUnitRep (MonoidHom.id G)
  let i := scalarCoefficient W (MonoidHom.id G) a'
  let j := Units.map (algebraMap F L).toMonoidHom
  let k := translatedTwistCoefficient W (MonoidHom.id G) a Q
  let d := mapCocycles₂ (MonoidHom.id G) k f
  let p := chord W b Q
  let u (g : G) : B' := Additive.ofMul (p g)
  let ℓ := lineCochain W (MonoidHom.id G) a b
  let ℓ' := lineCochain W (MonoidHom.id G) a' b
  have hc (x : Fˣ) : gaugeUnit W Q (j x) = j x := by
    apply Units.ext
    exact (translationHom V (-Q)).commutes x.val
  have hd (g h : G) : d (g,h) = Additive.ofMul (gaugeUnit W Q (ℓ g h) / j (t g h)) := by
    have e : d (g,h) = k.hom (f (g,h)) := rfl
    rw [e,hf]
    change Additive.ofMul (gaugeUnit W Q (ℓ g h / j (t g h))) = _
    rw [map_div,hc]
  have hs (g h : G) : ∃ x : S, i.hom x =
      (f' - d) (g,h) - d₁ (action B') u g h := by
    obtain ⟨v,hv⟩ := finite_gauge_units W ν a b Q g h
    refine ⟨Additive.ofMul (v * t g h / t' g h),?_⟩
    have e := scalar_ratio j (t' g h) (t g h) v
      (ℓ' g h) (gaugeUnit W Q (ℓ g h)) (unitBoundary p g h) hv
    exact e.trans (congrArg₂ (· - ·) (congrArg₂ (· - ·) (hf' g h).symm (hd g h).symm)
      (tag_unitBoundary p g h))
  obtain ⟨sc,hsc⟩ := exists_scalar_cocycle_of_values i
    (scalarCoefficient_injective W (MonoidHom.id G) a') (f' - d) u hs
  exact ⟨H2π S sc,scalar_class_of_cochain i sc _ u hsc⟩

end Finite

#print axioms translatedCocycle_push
#print axioms finite_gauge_units
#print axioms finite_gauge_corrected_class

end CasselsTateFiniteGaugeScalarScratch
