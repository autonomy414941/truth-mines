module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVD4FinalComparison
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVD4Assembly
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeCyclePull
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVCanonicalBivector
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVCanonicalComparison
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVFinalSymmetric
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSigmaPullTrace
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVCurvatureTrace
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVTorusPull
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVCentralHighAnti
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativePullProducts
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVAtiyahPullComparison
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVFullCurvatureComparison
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVTraceTransgression
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVGeneralEndD
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeBundlePull
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVTotalPullback

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativePullback
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVChartConnection
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVAtiyahProducts
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVAmbientAtiyah
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVMatrixProducts
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeExtComparison
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVTwoTermComplex
import all TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChernTraceGluing
import all TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChernTraceLocal
import all TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChernConnectionLocal

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeMatrixBridge
import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.DeRhamAveraging

import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVWeakSemiregularity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

namespace TruthMines.Results.WeakSemiregularityObstruction

open Bundle Set Filter Complex TruthMines.Core.AlgebraicGeometry.Hodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge.Spectral
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann
open scoped TruthMines.Core.AlgebraicGeometry.Hodge.TorusHochschildShortcuts
open scoped BigOperators ContDiff Manifold Matrix Topology DirectSum TensorProduct ExteriorAlgebra Matrix.Norms.Operator
noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false




section D4Assembly
variable {g : ℕ} (hg : 3≤g)
local notation "PV" => AbelianCover g
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "L₃" => PolarizedPeriodData.L₀ (ppavPeriodData 3)
local notation "E" => ppavWitnessBundle g hg
local notation "E₃" => ppavWitnessBundle 3 le_rfl
local notation "pr" => ppavCoverProj g hg
local notation "d" => bundleEndDolbeaultD L₀ E
local notation "d₃" => bundleEndDolbeaultD L₃ E₃
local notation "B₀" => Pi.basisFun ℂ (Fin g)
local notation "X" => ComplexTorus L₀
local notation "X₃" => ComplexTorus L₃
local instance : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
local instance : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0
local instance : ChartedSpace PV X := torusChartedSpace L₀
local instance : IsManifold 𝓘(ℝ,PV) ∞ X := torus_isRealManifold L₀
local instance : T2Space X := (ppavPeriodData g).fiberT2 0
local instance : CompactSpace X := (ppavPeriodData g).fiberCompact 0
local instance : IsManifold 𝓘(ℂ,PV) ∞ X :=
  haveI : IsManifold 𝓘(ℂ,PV) (⊤ : ℕ∞ω) X := torus_isManifold L₀
  IsManifold.of_le le_top
local instance : ContMDiffVectorBundle ∞ (Fin 4→ℂ) E 𝓘(ℂ,PV) := ppavWitnessBundle_isHolomorphic g hg
local instance : VectorBundle ℝ (Fin 4→ℂ) E := nativeVectorBundleRealification (F:=Fin 4→ℂ) (V:=E)
local instance : ContMDiffVectorBundle ∞ (Fin 4→ℂ) E 𝓘(ℝ,PV) :=
  nativeSmoothBundleRealification («E»:=PV) (F:=Fin 4→ℂ) (V:=E)
local instance : DiscreteTopology L₃ := (ppavPeriodData 3).fiberDiscrete 0
local instance : IsZLattice ℝ L₃ := (ppavPeriodData 3).fiberLattice 0
local instance : ChartedSpace (AbelianCover 3) X₃ := torusChartedSpace L₃
local instance : IsManifold 𝓘(ℝ,AbelianCover 3) ∞ X₃ := torus_isRealManifold L₃
local instance : T2Space X₃ := (ppavPeriodData 3).fiberT2 0
local instance : CompactSpace X₃ := (ppavPeriodData 3).fiberCompact 0
local instance : IsManifold 𝓘(ℂ,AbelianCover 3) ∞ X₃ :=
  haveI : IsManifold 𝓘(ℂ,AbelianCover 3) (⊤ : ℕ∞ω) X₃ := torus_isManifold L₃
  IsManifold.of_le le_top
local instance : ContMDiffVectorBundle ∞ (Fin 4→ℂ) E₃ 𝓘(ℂ,AbelianCover 3) := ppavWitnessBundle_isHolomorphic 3 le_rfl
local instance : VectorBundle ℝ (Fin 4→ℂ) E₃ := nativeVectorBundleRealification (F:=Fin 4→ℂ) (V:=E₃)
local instance : ContMDiffVectorBundle ∞ (Fin 4→ℂ) E₃ 𝓘(ℝ,AbelianCover 3) :=
  nativeSmoothBundleRealification («E»:=AbelianCover 3) (F:=Fin 4→ℂ) (V:=E₃)

set_option maxHeartbeats 650000 in
private theorem ttRawTracePullExact_final {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : d4WitnessCharts hg ι) : ttRawTracePullExact hg c := by
  intro κ _ _ c₃ η hσ hclosed q
  exact ttSigmaPull_exact_trace hg c c₃ η hσ hclosed q

set_option maxHeartbeats 1800000 in
/-- The actual rank-four witness has weak but not full semiregularity,
for every permitted chart system and every dimension at least three. -/
private theorem ppavWitnessBundle_weakSemiregularity {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : d4WitnessCharts hg ι) :
    (∃ (ev : TorusHT2 L₀→ₗ[ℂ]BundleDolbeaultExt L₀ E 2)
        (σ : BundleDolbeaultExt L₀ E 2→ₗ[ℂ]⨁ q : Fin (g-1),TorusDolbeaultCohomology L₀ q.val (q.val+2)),
      IsCanonicalAtiyahHKR L₀ E c ev ∧ IsCanonicalSemiregularity L₀ E c σ) ∧
    (∀ (ev : TorusHT2 L₀→ₗ[ℂ]BundleDolbeaultExt L₀ E 2)
        (σ : BundleDolbeaultExt L₀ E 2→ₗ[ℂ]⨁ q : Fin (g-1),TorusDolbeaultCohomology L₀ q.val (q.val+2)),
      IsCanonicalAtiyahHKR L₀ E c ev→IsCanonicalSemiregularity L₀ E c σ→
      ObeysBuchweitzFlenner L₀ E ev σ ∧ Function.Injective (σ.domRestrict (LinearMap.range ev)) ∧
      (g=3→Module.finrank ℂ (LinearMap.range ev)=6) ∧ ¬Function.Surjective ev ∧ ¬Function.Injective σ) := by
  exact ppavWitnessBundle_weakSemiregularity_of_raw_trace hg c (ttRawTracePullExact_final hg c)

end D4Assembly
end
end TruthMines.Results.WeakSemiregularityObstruction
