import CasselsIntegralCompletionPointScratch
import CasselsFiniteCompletionVerticalOrderScratch
import CasselsWeierstrassCompletionTwistScratch

set_option autoImplicit false
noncomputable section

namespace CasselsFiniteCompletionTwistVerticalScratch

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.Local
open WeierstrassCurve Affine IsLocalRing MulAction
open CasselsIntegralCompletionPointScratch CasselsIntegralCompletionModelScratch
open CasselsVerticalModelTransportScratch CasselsFiniteCompletionVerticalBaseScratch
open CasselsFiniteCompletionVerticalOrderScratch
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassCompletionTwistScratch
open CasselsWeierstrassFunctionFieldMapScratch CasselsWeierstrassAnyTranslationScratch
open scoped WithZero

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable [Algebra K L] [IsGalois K L]
variable (w : FinPlace L)

local notation "P" => Place.fin w
local notation "F" => Place.Completion (Place.fin w)
local notation "v" => FinPlace.comap (algebraMap K L) w
local notation "B" => Place.Completion (Place.fin v)
local notation "R" => integers F
local notation "φ" => residue R

private abbrev over : (P).comap (algebraMap K L) = Place.fin v :=
  FinPlace.over (i := algebraMap K L) (w := w) rfl

attribute [local instance] completionAlg

private abbrev D := stabilizer Gal(L/K) P

/-- At an unramified place the uniformizer of the base completion
is itself a uniformizer of the upper completion. -/
def baseUniformizer : Fˣ :=
  Place.mapUnits (over (K := K) w) (v).uniformizer

theorem baseUniformizer_ord (he : w.relE (algebraMap K L) = 1) :
    w.ord (baseUniformizer (K := K) w) = 1 := by
  change w.ord (Place.mapUnits (over (K := K) w) (v).uniformizer) = 1
  rw [FinPlace.ord_mapUnits,he,Nat.cast_one,one_mul,FinPlace.ord_uniformizer]

variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
local notation "V" => WeierstrassCurve.baseChange W F

/-- The actual vertical value on the equation used by the local
twisted rational-unit action. -/
def completionVerticalValue (hI : IntegralCoefficients V) (he : w.relE (algebraMap K L) = 1) :
    Valuation (Affine.FunctionField V) ℤᵐ⁰ :=
  letI := completionIntegers_isDVR w
  let u := baseUniformizer (K := K) w
  let hu := baseUniformizer_ord w he
  modelValuation (completionModel V hI) V (completionModel_generic V hI) φ
    (liftCompletionUniformizer w u hu) (liftCompletionUniformizer_ne_zero w u hu)
    (completion_residue_ker w u hu)

private theorem modelValue_scalar (C : WeierstrassCurve.Affine F)
    (C₀ : WeierstrassCurve.Affine R) (hC : C₀.map (algebraMap R F) = C)
    (u : Fˣ) (hu : w.ord u = 1) (a : Fˣ) :
    letI := completionIntegers_isDVR w
    modelValuation C₀ C hC φ (liftCompletionUniformizer w u hu)
      (liftCompletionUniformizer_ne_zero w u hu) (completion_residue_ker w u hu)
      (algebraMap F C.FunctionField a.val) = WithZero.exp (-w.ord a) := by
  letI := completionIntegers_isDVR w
  subst C
  exact verticalValue_scalar w u hu C₀ a

theorem completionVerticalValue_scalar (hI : IntegralCoefficients V)
    (he : w.relE (algebraMap K L) = 1) (a : Fˣ) :
    completionVerticalValue w W hI he (algebraMap F (Affine.FunctionField V) a.val) =
      WithZero.exp (-w.ord a) :=
  modelValue_scalar w V (completionModel V hI) (completionModel_generic V hI)
    (baseUniformizer (K := K) w) (baseUniformizer_ord w he) a

private theorem completedAction_norm (s : D (K := K) w) (x : F) :
    ‖completionAutHom (K := K) P s x‖ = ‖x‖ := by
  let h := over (K := K) w
  letI := Place.mapAlgebra (algebraMap K L) h
  let e := Place.stabilizerEquiv h
  exact (congrArg norm (Place.stabilizerEquiv_apply h s x).symm).trans
    (completionGalois_norm w v h (e s) x)

private theorem completedAction_fixes_uniformizer (he : w.relE (algebraMap K L) = 1)
    (s : D (K := K) w) :
    completionAutHom (K := K) P s (baseUniformizer (K := K) w).val =
      (baseUniformizer (K := K) w).val := by
  let h := over (K := K) w
  letI := Place.mapAlgebra (algebraMap K L) h
  let e := Place.stabilizerEquiv h
  exact (Place.stabilizerEquiv_apply h s _).symm.trans ((e s).commutes (v).uniformizer.val)

set_option maxHeartbeats 95000 in
/-- The normalized vertical value is fixed by the actual local twist
action: completed coefficient conjugation and translation by the
integral point. -/
theorem completionVerticalValue_twist (hI : IntegralCoefficients V)
    (hΔ : ‖(V).Δ‖ = 1) (he : w.relE (algebraMap K L) = 1)
    (a : PointCocycle W (completionAutHom (K := K) P)) (s : D (K := K) w)
    (ha : IntegralPoint V (-a.toFun s)) (z : (Affine.FunctionField V)ˣ) :
    completionVerticalValue w W hI he (twistMap W (completionAutHom P) a s z.val) =
      completionVerticalValue w W hI he z.val := by
  letI := completionIntegers_isDVR w
  let W₀ := completionModel V hI
  let hW := completionModel_generic V hI
  let u := baseUniformizer (K := K) w
  let hu := baseUniformizer_ord w he
  let π := liftCompletionUniformizer w u hu
  let hπ := liftCompletionUniformizer_ne_zero w u hu
  let hker := completion_residue_ker w u hu
  let σ := completionAutHom (K := K) P s
  let hn := completedAction_norm (K := K) w s
  let τ := integerAction w σ hn
  let j := functionFieldMap W σ.toAlgHom
  let z' := Units.map j.toMonoidHom z
  letI : W₀.IsElliptic := completionModel_elliptic V hI hΔ
  change modelValuation W₀ V hW φ π hπ hker (translationHom V (-a.toFun s) z'.val) =
    modelValuation W₀ V hW φ π hπ hker z.val
  have ht := modelValuation_translate_integral W₀ V hW π hπ hker (-a.toFun s) ha z'
  have hC (c : R) : j (algebraMap F (Affine.FunctionField V) (algebraMap R F c)) =
      algebraMap F (Affine.FunctionField V) (algebraMap R F (τ c)) :=
    functionFieldMap_coefficient W σ.toAlgHom c.val
  have hfix : τ π = π :=
    Subtype.ext (completedAction_fixes_uniformizer w he s)
  have hcoeff := modelValuation_coefficient W₀ V hW φ π hπ hker τ j hC
    (functionFieldMap_X W σ.toAlgHom) (functionFieldMap_Y W σ.toAlgHom)
    (integerAction_residue_eq_zero w σ hn) hfix z
  exact ht.trans hcoeff

#print axioms completionVerticalValue_scalar
#print axioms completionVerticalValue_twist

end CasselsFiniteCompletionTwistVerticalScratch
