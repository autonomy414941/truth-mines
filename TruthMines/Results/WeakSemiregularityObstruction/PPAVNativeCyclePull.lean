module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVCentralDetector
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceNativeCohomology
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
open scoped BigOperators ContDiff Manifold Matrix Topology DirectSum TensorProduct ExteriorAlgebra Matrix.Norms.Operator
noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false




section NativeCentralSigma
local notation "L₃" => PolarizedPeriodData.L₀ (ppavPeriodData 3)
local notation "E₃" => ppavWitnessBundle 3 le_rfl
local notation "A₃" => ppavCocycle10 (g:=3) le_rfl
local notation "B₃" => ppavCocycle6 (g:=3) le_rfl
local instance : DiscreteTopology L₃ := (ppavPeriodData 3).fiberDiscrete 0
local instance : IsZLattice ℝ L₃ := (ppavPeriodData 3).fiberLattice 0
local notation "X₃" => ComplexTorus L₃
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
local instance (p q : ℕ) : Module.Finite ℂ (TorusDolbeaultCohomology L₃ p q) :=
  Module.Finite.of_injective (torusTotalDolbeaultLof L₃ p q) (by
    intro a b h
    exact DirectSum.of_injective (p,q)
      (by simpa only [torusTotalDolbeaultLof,DirectSum.lof_eq_of] using h))

variable {g : ℕ} (hg : 3≤g)
local notation "PV" => AbelianCover g
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "E" => ppavWitnessBundle g hg
local notation "A" => ppavCocycle10 hg
local notation "B" => ppavCocycle6 hg
local notation "pr" => ppavCoverProj g hg
local notation "δ" => ttDifferential
local instance : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
local instance : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0

private theorem ttNativePull_zero_raw {k : ℕ} : ttNativePull hg (0:RawEndForm L₃ E₃ k)=0 := by
  unfold ttNativePull
  rw [ttLift_zero_raw,show ttPull pr (0:ttForm 3 10 10 k)=0 from (ttPullLM 10 10 k pr).map_zero,
    ttDescend_zero_raw]

private theorem ttPullNativeCycle_closed (η : bundleEndDolbeaultClosed L₃ E₃ 0 2) :
    bundleEndDolbeaultD L₀ E 0 2 (ttNativePullPure hg 2 η.val)=0 := by
  let hD : rawEndSmoothPure L₃ E₃ 0 (bundleEndDolbeaultD L₃ E₃ 0 2 η.val) := by
    rw [show bundleEndDolbeaultD L₃ E₃ 0 2 η.val=0 from η.property]
    exact (0 : BundleEndPureForm L₃ E₃ 0 3).property
  rw [ttNativePull_D hg η.val hD,show bundleEndDolbeaultD L₃ E₃ 0 2 η.val=0 from η.property,ttNativePull_zero_raw]

private def ttPullNativeCycle (η : bundleEndDolbeaultClosed L₃ E₃ 0 2) : bundleEndDolbeaultClosed L₀ E 0 2 :=
  ⟨ttNativePullPure hg 2 η.val,ttPullNativeCycle_closed hg η⟩

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 600000 in
private theorem ttPullNativeCycle_raw (η : bundleEndDolbeaultClosed L₃ E₃ 0 2) :
    (ttPullNativeCycle hg η).val.val = ttNativePull hg η.val.val := by
  simp only [ttPullNativeCycle,ttNativePullPure,Subtype.coe_mk]

private theorem ttPullAA_raw {k : ℕ} (F : ttSections A₃ A₃ k) :
    (ttPullAA hg k F).val = ttPull pr F.val := rfl

private theorem ttPullAB_raw {k : ℕ} (F : ttSections A₃ B₃ k) :
    (ttPullAB hg k F).val = ttPull pr F.val := rfl

private theorem ttAR_raw_local {h : ℕ} (hh : 3≤h) {k : ℕ}
    (F : ttSections (ppavCocycle10 hh) (ppavCocycle10 hh) k) :
    (ttAR hh (ppavCocycle10 hh) k F).val=ttRight F.val (ttR hh) := rfl

private theorem ttPullAR {k : ℕ} (F : ttSections A₃ A₃ k) :
    ttAR hg A k (ttPullAA hg k F)=ttPullAB hg k (ttAR (g:=3) le_rfl A₃ k F) := by
  apply Subtype.ext
  rw [ttAR_raw_local,ttPullAA_raw,ttPullAB_raw,ttAR_raw_local,ttPull_right,ttR_pull]

private theorem ttPullTotal_tuple (F : ttTotal (g:=3) le_rfl 1) :
    ttPullTotal hg 1 F =
      (ttPullAB hg 3 F.1,ttPullAA hg 2 F.2.1,ttPullBB hg 2 F.2.2.1,ttPullBA hg 1 F.2.2.2) := rfl

private theorem ttNativeLift_pull_cycle (η : bundleEndDolbeaultClosed L₃ E₃ 0 2) :
    ttLiftNative hg 2 (ttPullNativeCycle hg η).val =
      ttPullAA hg 2 (ttLiftNative (g:=3) le_rfl 2 η.val) := by
  apply Subtype.ext
  rw [ttLiftNative_val,ttPullNativeCycle_raw,ttPullAA_raw,ttLiftNative_val]
  exact ttNativePull_lift hg η.val.val

set_option maxHeartbeats 600000 in
private theorem ttNativeInclude_pull (η : bundleEndDolbeaultClosed L₃ E₃ 0 2) :
    (ttNativeInclude₂ hg (ttPullNativeCycle hg η)).val=ttPullTotal hg 1 (ttNativeInclude₂ (g:=3) le_rfl η).val := by
  rw [ttNativeInclude₂_val,ttNativeInclude₂_val,ttPullTotal_tuple,
    ttNativeLift_pull_cycle,ttPullSections_D,ttPullAR,map_zero,map_zero]

private theorem ttNativePullCycle_nonexact (η : bundleEndDolbeaultClosed L₃ E₃ 0 2)
    (hη : η∉bundleEndDolbeaultExact L₃ E₃ 0 2) : ttPullNativeCycle hg η∉bundleEndDolbeaultExact L₀ E 0 2 := by
  intro h
  obtain ⟨u,hu⟩ := (ttNativeInclude₂_exact_iff hg (ttPullNativeCycle hg η)).mpr h
  change ttTotalD hg 0 u=(ttNativeInclude₂ hg (ttPullNativeCycle hg η)).val at hu
  rw [ttNativeInclude_pull] at hu
  obtain ⟨v,hv⟩ := ttPullTotal_detect_boundary hg _ u hu
  exact hη ((ttNativeInclude₂_exact_iff (g:=3) le_rfl η).mp ⟨v,hv⟩)

end NativeCentralSigma
end
end TruthMines.Results.WeakSemiregularityObstruction
