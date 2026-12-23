import CasselsTateGaugeTranslationScratch

set_option autoImplicit false
noncomputable section

namespace CasselsTateGaugeLineCorrectionScratch

open WeierstrassCurve Affine
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassFunctionFieldMapScratch
open CasselsWeierstrassAnyTranslationScratch CasselsWeierstrassAnyTranslationNaturalityScratch
open CasselsWeierstrassTwistScratch (pointCoeff pointCoeff_one)
open CasselsGeometricLineScalarCocycleScratch CasselsGeometricLocalResidualScratch
open CasselsTwistedLineCochainScratch CasselsFiniteWeierstrassLineDivisorScratch
open CasselsWeierstrassGeometricLineDivisorScratch CasselsWeierstrassProjectiveDivisorExactScratch
open CasselsWeierstrassDivisorActionsScratch CasselsDegreeZeroOmitPointScratch
open CasselsScalarObstructionLiftScratch CasselsTateGaugeTranslationScratch
open scoped Classical WeierstrassCurve.Affine

variable {K F : Type} [Field K] [Field F] [IsAlgClosed F] [Algebra K F]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
variable {Γ : Type} [Group Γ] (σ : Γ →* Gal(F/K))

local notation "V" => W.baseChange F
local notation "L" => Affine.FunctionField (W.baseChange F)
local notation "E" => Affine.Point (W.baseChange F)
local notation "D₀" => AddMonoidHom.ker (degree E)

local instance : (W.baseChange F).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K F)).IsElliptic

private def translatePerm (Q : E) : E ≃ E where
  toFun P := P+Q
  invFun P := P-Q
  left_inv P := add_sub_cancel_right P Q
  right_inv P := sub_add_cancel P Q

private theorem pushTranslate_pointDiv (Q P : E) :
    pushDegreeZero (translatePerm W Q) (pointDiv V P) =
      pointDiv V (P+Q) - pointDiv V Q := by
  apply Subtype.ext
  change Finsupp.domCongr (translatePerm W Q)
    ((Finsupp.single P 1 - Finsupp.single 0 1) : E →₀ ℤ) =
      (Finsupp.single (P+Q) 1 - Finsupp.single 0 1) -
        (Finsupp.single Q 1 - Finsupp.single 0 1)
  simp only [map_sub,Finsupp.domCongr_apply,Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.mapDomain_single,translatePerm,Equiv.coe_fn_mk,zero_add]
  abel

private abbrev translateUnit (Q : E) : Lˣ →* Lˣ :=
  Units.map (translationHom V (-Q)).toRingHom.toMonoidHom

private theorem principal_translate (Q : E) (u : Lˣ) :
    projectivePrincipal V (Additive.ofMul (translateUnit W Q u)) =
      pushDegreeZero (translatePerm W Q) (projectivePrincipal V (Additive.ofMul u)) := by
  have he (P : E) : translatePerm W Q P = Q + pointCoeff W (1 : Gal(F/K)) P := by
    change P+Q = _
    rw [pointCoeff_one,add_comm]
  have h := projectivePrincipal_affine W (1 : Gal(F/K)) Q (translatePerm W Q) he u
  rw [show (1 : Gal(F/K)).toAlgHom = AlgHom.id K F from rfl,functionFieldMap_id,
    RingHom.comp_id] at h
  dsimp only [translateUnit]
  rw [CasselsWeierstrassAnyTranslationNaturalityScratch.translationHom_eq_closed]
  exact h

private theorem gauge_push_pointDiv (a : PointCocycle W σ) (Q P : E) (g : Γ) :
    pushDegreeZero (translatePerm W Q) (twistedDivAction W σ a g (pointDiv V P)) =
      twistedDivAction W σ (translatedCocycle W σ a Q) g
        (pushDegreeZero (translatePerm W Q) (pointDiv V P)) := by
  let e := pushDegreeZero (translatePerm W Q)
  let a' := translatedCocycle W σ a Q
  change e (twistedDivAction W σ a g (pointDiv V P)) =
      twistedDivAction W σ a' g (e (pointDiv V P))
  have h₁ : a'.toFun g + pointCoeff W (σ g) (P+Q) = a.toFun g + pointCoeff W (σ g) P + Q := by
    change (a.toFun g+Q-pointCoeff W (σ g) Q) + pointCoeff W (σ g) (P+Q) = _
    rw [map_add]
    abel
  have h₂ : a'.toFun g + pointCoeff W (σ g) Q = a.toFun g + Q := by
    change (a.toFun g+Q-pointCoeff W (σ g) Q) + pointCoeff W (σ g) Q = _
    abel
  simp only [twistedDivAction_pointDiv,e,map_sub,pushTranslate_pointDiv,h₁,h₂]
  abel

private theorem gauge_map_div_coboundary (a b : PointCocycle W σ) (Q : E) (g h : Γ) :
    pushDegreeZero (translatePerm W Q)
       (d₁ (twistedDivAction W σ a) (fun k => pointDiv V (-b.toFun k)) g h) =
      d₁ (twistedDivAction W σ (translatedCocycle W σ a Q))
        (fun k => pushDegreeZero (translatePerm W Q) (pointDiv V (-b.toFun k))) g h := by
  simp only [d₁,map_add,map_sub,gauge_push_pointDiv]

private def gaugePrimitive (b : PointCocycle W σ) (Q : E) (g : Γ) : Lˣ :=
  lineUnit V Q (-b.toFun g)

private theorem gaugePrimitive_principal (b : PointCocycle W σ) (Q : E) (g : Γ) :
    projectivePrincipal V (Additive.ofMul (gaugePrimitive W σ b Q g)) =
      pointDiv V (-b.toFun g) - pushDegreeZero (translatePerm W Q) (pointDiv V (-b.toFun g)) := by
  rw [gaugePrimitive,lineUnit_projectivePrincipal,pushTranslate_pointDiv,add_comm Q]
  abel

private def unitBoundary {G A : Type} [Group G] [CommGroup A] [MulDistribMulAction G A]
    (u : G → A) (g h : G) : A :=
  (g • u h) / u (g*h) * u g

/-- Geometric change of the first representative by a point
translation, up to an actual scalar and the boundary of the chord
through the translating point and the negative point lift. -/
theorem geometric_gauge_line_scalar (a b : PointCocycle W σ) (Q : E) (g h : Γ) :
    let a' := translatedCocycle W σ a Q
    letI := restrictedRationalUnitAction W σ a'
    ∃ c : Fˣ, Units.map (algebraMap F L).toMonoidHom c =
      lineCochain W σ a' b g h / translateUnit W Q (lineCochain W σ a b g h) /
        unitBoundary (gaugePrimitive W σ b Q) g h := by
  let a' := translatedCocycle W σ a Q
  letI := restrictedRationalUnitAction W σ a'
  let u := gaugePrimitive W σ b Q
  let P := projectivePrincipal V
  let α := twistedDivAction W σ a'
  let z := pushDegreeZero (translatePerm W Q)
  let D (s : Γ) := pointDiv V (-b.toFun s)
  have hu : P (Additive.ofMul (unitBoundary u g h)) = d₁ α (fun k => P (Additive.ofMul (u k))) g h := by
    have he : P (Additive.ofMul (g • u h)) = α g (P (Additive.ofMul (u h))) :=
      projected_action W σ a' g (u h)
    simp only [unitBoundary,ofMul_mul,ofMul_div,map_add,map_sub,d₁,he]
  have hl : (fun k => P (Additive.ofMul (u k))) = (fun k => D k - z (D k)) :=
    funext (gaugePrimitive_principal W σ b Q)
  apply (projectivePrincipal_zero_iff_constants V _).1
  change P (Additive.ofMul (lineCochain W σ a' b g h /
    translateUnit W Q (lineCochain W σ a b g h) / unitBoundary u g h)) = 0
  rw [ofMul_div,ofMul_div,map_sub,map_sub,hu,hl]
  dsimp only [P]
  rw [lineCochain_principal,principal_translate,lineCochain_principal,gauge_map_div_coboundary]
  have hsub : d₁ α (fun k => D k - z (D k)) g h = d₁ α D g h - d₁ α (fun k => z (D k)) g h := by
    simp only [d₁,map_sub]
    abel
  rw [hsub]
  dsimp only [α,D,z]
  abel

#print axioms geometric_gauge_line_scalar

end CasselsTateGaugeLineCorrectionScratch
