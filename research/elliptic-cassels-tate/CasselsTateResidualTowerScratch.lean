import CasselsTateRationalInflationScratch
import CasselsTateSameStagePairingScratch
import CasselsTateInflatedLocalPointScratch
import CasselsNativeLineScalarNaturalityScratch

set_option autoImplicit false
set_option maxHeartbeats 310000
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsTateResidualTowerScratch

open TruthMines.Core.NumberTheory.Arith
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology MulAction
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassCompletionTwistScratch
open CasselsTateNativeCompletionTowerScratch CasselsBrauerCompletionBaseChangeScratch
open CasselsWeierstrassFunctionFieldMapScratch CasselsCorrectedLineCocycleScratch
open CasselsLocalScalarFiniteDescentScratch CasselsTwistedLineCochainScratch
open CasselsActualCompletionLineClassScratch CasselsGeometricLocalResidualScratch
open CasselsNativeLineScalarNaturalityScratch CasselsTateNativeResidualFamilyScratch
open CasselsCompletionScalarInflationScratch
open CasselsGeometricLineScalarCocycleScratch
open CasselsTateSameStagePairingScratch CasselsTateInflatedLocalPointScratch
open CasselsTateGlobalLineInflationScratch CasselsTateRationalInflationScratch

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

section Local

variable (u : Place T) (a : CasselsWeierstrassRestrictedTwistScratch.PointCocycle W (MonoidHom.id Gal(C/K)))
local notation "U" => topPlaceOverMiddle (C := C) u
local notation "D" => stabilizer G U
local notation "H" => stabilizer J u
local instance middleCompletionAlg : Algebra K (U).Completion := completionAlg (K := K) U
local instance topCompletionAlg : Algebra K u.Completion := completionAlg (K := K) u
local notation "p" => (nativeTowerProjection (K := K) (C := C) u)
local notation "i" => (nativeCompletionInclusion (K := K) (C := C) u)
local notation "σ" => (completionAutHom (K := K) (L := C) U)
local notation "τ" => (completionAutHom (K := K) (L := T) u)
local notation "a₀" => localCocycle (K := K) (L := C) W a U
local notation "a₁" => localCocycle (K := K) (L := T) W (extendPointCocycle W (C := C) (T := T) a) u

/-- The native scalar preimage of the genuinely corrected localized
line class inflates on the actual tower of completions. -/
theorem residualAt_inflated (f : cocycles₂ (twistUnitRep W (MonoidHom.id Gal(C/K)) a))
    (r : placeScalarSource (K := K) (w := U))
    (hr : IsResidualAt (K := K) (L := C) W a f U r) :
    IsResidualAt (K := K) (L := T) W (extendPointCocycle (K := K) (C := C) (T := T) W a)
      (inflateLineCocycle (K := K) (C := C) (T := T) W a f) u
      (nativeTowerScalarInflation (K := K) (C := C) u r) := by
  let A := twistUnitRep W (MonoidHom.id Gal(C/K)) a
  let aTop := extendPointCocycle (K := K) (C := C) (T := T) W a
  let B := twistUnitRep W (MonoidHom.id Gal(T/K)) aTop
  let C₀ := twistUnitRep W σ a₀
  let C₁ := twistUnitRep W τ a₁
  let d := (stabilizer Gal(C/K) U).subtype
  let e := (stabilizer Gal(T/K) u).subtype
  let j := inflateLineCoeff (K := K) (C := C) (T := T) W a
  let u₀ := completionLineCoeff (K := K) (C := C) W U a
  let u₁ := completionLineCoeff (K := K) (C := T) W u aTop
  let k := nativeTowerLineCoeffDirect (K := K) (C := C) (T := T) W u a
  let x := H2π A f
  let l₀ := groupCohomology.map d u₀ 2
  let l₁ := groupCohomology.map e u₁ 2
  let t := groupCohomology.map q j 2
  let m := groupCohomology.map p k 2
  let I₀ := (groupCohomology.functor ℤ D 2).map (scalarCoefficient W σ a₀)
  let I₁ := (groupCohomology.functor ℤ H 2).map (scalarCoefficient W τ a₁)
  let S := nativeTowerScalarInflation (K := K) (C := C) u
  let F := inflateLineCocycle (K := K) (C := C) (T := T) W a f
  have hs : I₀ r = l₀ x := hr.trans (H2π_comp_map_apply d u₀ f).symm
  have hm : m (l₀ x) = l₁ (t x) := by
    have H₀ := completionLineH2_tower (K := K) (C := C) (T := T) W u a
    exact (congrArg (fun z => (ConcreteCategory.hom z) x) H₀).symm
  have hS : I₁ (S r) = m (I₀ r) := by
    have H₀ := nativeTowerLine_scalar_square (K := K) (C := C) (T := T) W u a
    exact (congrArg (fun z => (ConcreteCategory.hom z) r) H₀).symm
  have hF : t x = H2π B F := H2π_comp_map_apply q j f
  change I₁ (S r) = H2π C₁ (completionLineCocycle W u aTop F)
  have hs' : m (I₀ r) = m (l₀ x) := congrArg (fun z => m z) hs
  have hf' : l₁ (t x) = l₁ (H2π B F) := congrArg (fun z => l₁ z) hF
  exact hS.trans (hs'.trans (hm.trans (hf'.trans (H2π_comp_map_apply e u₁ F))))

end Local

#print axioms residualAt_inflated

end CasselsTateResidualTowerScratch
