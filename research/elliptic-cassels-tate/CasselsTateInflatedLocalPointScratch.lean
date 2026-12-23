import CasselsTateNativeCompletionTowerScratch
import CasselsCorrectedLineCocycleScratch

set_option autoImplicit false
set_option linter.style.haveILetI false

open scoped Classical
noncomputable section

namespace CasselsTateInflatedLocalPointScratch

open TruthMines.Core.NumberTheory.Arith
open WeierstrassCurve Affine CategoryTheory MulAction
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassCompletionTwistScratch
open CasselsTateNativeCompletionTowerScratch CasselsBrauerCompletionBaseChangeScratch
open CasselsCorrectedLineCocycleScratch CasselsScalarInflationNativeScratch

variable {K C T : Type} [Field K] [Field C] [Field T] [NumberField K] [NumberField C] [NumberField T]
variable [Algebra K C] [Algebra C T] [Algebra K T] [IsScalarTower K C T]
variable [IsGalois K C] [IsGalois C T] [IsGalois K T]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic] (u : Place T)

local notation "MPlace" => topPlaceOverMiddle (C := C) u
local notation "D₀" => stabilizer Gal(C/K) MPlace
local notation "D₁" => stabilizer Gal(T/K) u

/-- Localizing an inflated point cocycle gives the inflation of the
localized point cocycle on the actual tower of completions. -/
theorem localCocycle_extendPointCocycle (a : PointCocycle W (MonoidHom.id Gal(C/K))) :
    letI := completionAlg (K := K) MPlace
    letI := completionAlg (K := K) u
    let p := nativeTowerProjection (K := K) (C := C) u
    let i := nativeCompletionInclusion (K := K) (C := C) u
    let σ := completionAutHom (K := K) MPlace
    let τ := completionAutHom (K := K) u
    localCocycle W (extendPointCocycle W (T := T) a) u =
      (localCocycle W a MPlace).push W σ τ p i
        (nativeCompletionInclusion_equivariant (K := K) (C := C) u) := by
  letI := completionAlg (K := K) MPlace
  letI := completionAlg (K := K) u
  let p := nativeTowerProjection (K := K) (C := C) u
  let i := nativeCompletionInclusion (K := K) (C := C) u
  let σ := completionAutHom (K := K) MPlace
  let τ := completionAutHom (K := K) u
  let H := (nativeCompletionInclusion_equivariant (K := K) (C := C) u)
  have hp (s : D₁) : (p s).val = (quotient (K := K) (C := C) (T := T)) s.val :=
    DFunLike.congr_fun (nativeTowerProjection_val (K := K) (C := C) u) s
  have he (s : D₁) :
      (localCocycle W (extendPointCocycle W (T := T) a) u).toFun s =
        ((localCocycle W a MPlace).push W σ τ p i H).toFun s := by
    change Point.map (completionInclusion (K := K) u)
      (Point.map (coefficientInclusion (K := K) (C := C) (T := T))
        (a.toFun (quotient s.val))) =
      Point.map i (Point.map (completionInclusion (K := K) MPlace) (a.toFun (p s).val))
    rw [Point.map_map,Point.map_map,← hp]
    rw [nativeCompletionInclusion_commutes (K := K) (C := C) u]
  cases a
  change PointCocycle.mk _ _ = PointCocycle.mk _ _
  congr 1
  exact funext he

#print axioms localCocycle_extendPointCocycle

end CasselsTateInflatedLocalPointScratch
