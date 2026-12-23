import CasselsCorrectedLineCocycleScratch
import CasselsLocalScalarFiniteDescentScratch

set_option autoImplicit false
set_option maxHeartbeats 160000
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsTateGlobalLineInflationScratch

open TruthMines.Core.NumberTheory.Arith
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology
open CasselsWeierstrassRestrictedTwistScratch
open CasselsWeierstrassFunctionFieldMapScratch CasselsCorrectedLineCocycleScratch
open CasselsLocalScalarFiniteDescentScratch CasselsTwistedLineCochainScratch
open CasselsGeometricLocalResidualScratch

open scoped Classical

variable {K C T : Type} [Field K] [Field C] [Field T]
variable [NumberField K] [NumberField C] [NumberField T]
variable [Algebra K C] [Algebra C T] [Algebra K T] [IsScalarTower K C T]
variable [IsGalois K C] [IsGalois C T] [IsGalois K T]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]

local notation "G" => Gal(C/K)
local notation "J" => Gal(T/K)
local notation "q" => (quotient (K := K) (C := C) (T := T))
local notation "ν" => (coefficientInclusion (K := K) (C := C) (T := T))

section Global


variable (a : CasselsWeierstrassRestrictedTwistScratch.PointCocycle W (MonoidHom.id Gal(C/K)))


def inflateLineCoeff :
    res q (twistUnitRep W (MonoidHom.id G) a) ⟶
      twistUnitRep W (MonoidHom.id J) (extendPointCocycle W (C := C) (T := T) a) :=
  by exact rationalCoverCoeff W (MonoidHom.id G) (MonoidHom.id J) q ν (quotient_commutes (K := K) (C := C) (T := T)) a

def inflateLineCocycle (f : cocycles₂ (twistUnitRep W (MonoidHom.id G) a)) :
    cocycles₂ (twistUnitRep W (MonoidHom.id J) (extendPointCocycle W (C := C) (T := T) a)) :=
  by exact mapCocycles₂ q (inflateLineCoeff (C := C) (T := T) W a) f


def inflateScalarPrimitive (t : G → G → Cˣ) (g h : J) : Tˣ :=
  Units.map (ν).toMonoidHom (t (q g) (q h))

theorem correctedLine_inflation (b : PointCocycle W (MonoidHom.id G))
    (f : cocycles₂ (twistUnitRep W (MonoidHom.id G) a)) (t : G → G → Cˣ)
    (hf : ∀ g h : G, f (g,h) = Additive.ofMul (lineCochain W (MonoidHom.id G) a b g h /
      Units.map (algebraMap C (W.baseChange C).FunctionField).toMonoidHom (t g h)))
    (g h : J) :
    inflateLineCocycle (T := T) W a f (g,h) =
      Additive.ofMul (lineCochain W (MonoidHom.id J)
        (extendPointCocycle W (C := C) (T := T) a) (extendPointCocycle W (C := C) (T := T) b) g h /
      Units.map (algebraMap T (W.baseChange T).FunctionField).toMonoidHom
        (inflateScalarPrimitive (K := K) (T := T) t g h)) := by
  have hm : inflateLineCocycle (T := T) W a f (g,h) =
      (inflateLineCoeff (T := T) W a).hom (f (q g,q h)) := rfl
  rw [hm,hf]
  change Additive.ofMul (Units.map (functionFieldMap W ν).toMonoidHom
      (lineCochain W (MonoidHom.id G) a b (q g) (q h) /
        Units.map (algebraMap C (W.baseChange C).FunctionField).toMonoidHom (t (q g) (q h)))) = _
  apply congrArg Additive.ofMul
  rw [map_div, lineCochain_push W (MonoidHom.id G) (MonoidHom.id J) q ν (quotient_commutes (K := K) (C := C) (T := T)),
    CasselsLocalScalarFiniteDescentScratch.map_constant_natural]
  rfl

end Global

#print axioms correctedLine_inflation

end CasselsTateGlobalLineInflationScratch
