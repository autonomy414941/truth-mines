import CasselsTateResidualTowerScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsTateStagePointTowerScratch

open TruthMines.Core.NumberTheory.Arith
open WeierstrassCurve Affine
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassCompletionTwistScratch
open CasselsTateResidualTowerScratch CasselsTateNativeCompletionTowerScratch
open CasselsBrauerCompletionBaseChangeScratch CasselsTateInflatedLocalPointScratch
open CasselsLocalScalarFiniteDescentScratch CasselsCorrectedLineCocycleScratch
open scoped Classical

variable {K C T : Type} [Field K] [Field C] [Field T] [NumberField K] [NumberField C] [NumberField T]
variable [Algebra K C] [Algebra C T] [Algebra K T] [IsScalarTower K C T]
variable [IsGalois K C] [IsGalois K T] [IsGalois C T]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
variable {u : Place T}

theorem localPoint_of_inflation (a : PointCocycle W (MonoidHom.id Gal(C/K)))
    (h : hasLocalTwistedPoint W a (topPlaceOverMiddle (C := C) u)) :
    hasLocalTwistedPoint W (extendPointCocycle (K := K) (C := C) (T := T) W a) u := by
  letI := completionAlg (K := K) (topPlaceOverMiddle (C := C) u)
  letI := completionAlg (K := K) u
  let w₀ := topPlaceOverMiddle (C := C) u
  let i := nativeCompletionInclusion (K := K) (C := C) u
  let p := nativeTowerProjection (K := K) (C := C) u
  let σ := completionAutHom (K := K) w₀
  let τ := completionAutHom (K := K) u
  let A := localCocycle W a w₀
  obtain ⟨P,hP⟩ := h
  refine ⟨Point.map (W' := W) i P,?_⟩
  intro g
  have h₀ := fixedTwistPoint_push W σ τ p i
    (nativeCompletionInclusion_equivariant (K := K) (C := C) u) A P hP g
  rw [← localCocycle_extendPointCocycle (K := K) (C := C) (T := T) W u a] at h₀
  exact h₀

#print axioms localPoint_of_inflation

end CasselsTateStagePointTowerScratch
