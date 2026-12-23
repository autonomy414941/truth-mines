import CasselsWeierstrassAngularScratch
import CasselsWeierstrassTwistScratch

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassAngularNaturalityScratch

open WeierstrassCurve Affine
open CasselsWeierstrassAngularScratch CasselsWeierstrassGenericPointScratch
open CasselsWeierstrassInfinityValuationScratch CasselsWeierstrassTranslationScratch
open CasselsWeierstrassFunctionFieldMapScratch CasselsWeierstrassTranslationNaturalityScratch
open CasselsWeierstrassTwistScratch
open scoped Classical WithZero

variable {K F T : Type} [Field K] [Field F] [Field T]
variable [IsAlgClosed F] [IsAlgClosed T] [Algebra K F] [Algebra K T]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
local notation "V₁" => W.baseChange F
local notation "V₂" => W.baseChange T
local notation "L₁" => Affine.FunctionField V₁
local notation "L₂" => Affine.FunctionField V₂

local instance : (W.baseChange F).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K F)).IsElliptic

local instance : (W.baseChange T).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K T)).IsElliptic

theorem functionFieldMap_parameter (g : F →ₐ[K] T) :
    functionFieldMap W g (parameter V₁) = parameter V₂ := by
  simp only [parameter,map_div₀,functionFieldMap_X,functionFieldMap_Y]

theorem functionFieldMap_normalize (g : F →ₐ[K] T) (f : L₁ˣ) :
    functionFieldMap W g (normalize V₁ f) = normalize V₂ (Units.map (functionFieldMap W g) f) := by
  change functionFieldMap W g
    ((f : L₁) * parameter V₁ ^ WithZero.log (infinityValuation V₁ (f : L₁))) =
      functionFieldMap W g (f : L₁) * parameter V₂ ^
        WithZero.log (infinityValuation V₂ (functionFieldMap W g (f : L₁)))
  rw [map_mul,map_zpow₀,functionFieldMap_parameter,infinity_functionFieldMap]

/-- Angular components commute with actual extension of the
coefficients, independent of a choice of a polynomial presentation. -/
theorem angularCoefficient_natural (g : F →ₐ[K] T) (f : L₁ˣ) :
    angularCoefficient V₂ (Units.map (functionFieldMap W g) f) =
      Units.map g (angularCoefficient V₁ f) := by
  apply Units.ext
  change angularValue V₂ _ = g (angularValue V₁ f)
  apply angularValue_unique
  rw [← functionFieldMap_normalize,← functionFieldMap_coefficient,← map_sub,infinity_functionFieldMap]
  exact angularValue_spec V₁ f

local notation "G" => Gal(F/K)

def twistPointAngular (Q : Affine.Point V₁) : L₁ˣ →* Fˣ :=
  (angularCoefficient V₁).comp (Units.map (translationHom V₁ Q).toRingHom)

set_option maxHeartbeats 500000 in
/-- A rational point of a twist gives a Galois-equivariant retraction
from actual rational units to constants, needed to identify the local
Brauer class uniquely. -/
theorem twistPointAngular_equivariant (a : PointCocycle (F := F) W) (g : G)
    (Q : Affine.Point V₁) (hQ : (twistPointAction W a).smul g Q = Q) (f : L₁ˣ) :
    twistPointAngular W Q (Units.map (twistFunctionHom W a g).toMonoidHom f) =
      Units.map g.toAlgHom (twistPointAngular W Q f) := by
  simp only [twistPointAngular,MonoidHom.comp_apply]
  let t : L₁ →+* L₁ := (translationHom V₁ Q).toRingHom
  let c : L₁ →+* L₁ := functionFieldMap W g.toAlgHom
  have hU : Units.map t.toMonoidHom (Units.map (twistFunctionHom W a g).toMonoidHom f) =
      Units.map c.toMonoidHom (Units.map t.toMonoidHom f) :=
    Units.ext (translation_conjugates_twist W a g Q hQ (f : L₁))
  exact (congrArg (angularCoefficient V₁) hU).trans
    (angularCoefficient_natural (F := F) (T := F) W g.toAlgHom (Units.map t.toMonoidHom f))

set_option maxHeartbeats 500000 in
theorem twistPointAngular_constant (Q : Affine.Point V₁) (c : Fˣ) :
    twistPointAngular W Q (Units.map (algebraMap F L₁) c) = c := by
  simp only [twistPointAngular,MonoidHom.comp_apply]
  let t : L₁ →+* L₁ := (translationHom V₁ Q).toRingHom
  let i : F →+* L₁ := algebraMap F L₁
  have hc : Units.map t.toMonoidHom (Units.map i.toMonoidHom c) = Units.map i.toMonoidHom c :=
    Units.ext (AlgHom.commutes (translationHom V₁ Q) (c : F))
  exact (congrArg (angularCoefficient V₁) hc).trans (angularCoefficient_constant V₁ c)

#print axioms angularCoefficient_natural
#print axioms twistPointAngular_equivariant
#print axioms twistPointAngular_constant

end CasselsWeierstrassAngularNaturalityScratch
