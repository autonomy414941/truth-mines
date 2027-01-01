module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVD4Assembly
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeCyclePull
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVCanonicalBivector
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVCanonicalComparison
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVFinalSymmetric
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeBundlePull
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVWeakSemiregularity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeMatrixBridge

namespace TruthMines.Results.WeakSemiregularityObstruction

open Bundle Set Filter Complex TruthMines.Core.AlgebraicGeometry.Hodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge.Spectral
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann
open scoped BigOperators ContDiff Manifold Matrix Topology DirectSum TensorProduct ExteriorAlgebra Matrix.Norms.Operator
open scoped TruthMines.Core.AlgebraicGeometry.Hodge.TorusHochschildShortcuts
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

/-- Exact raw trace comparison needed by the final integration. The
geometric trace theorem must supply this statement; nothing is added to
the frozen claim. -/
private abbrev ttRawTracePullExact {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : d4WitnessCharts hg ι) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c₃ : d4WitnessCharts (g:=3) le_rfl κ)
    (η : bundleEndDolbeaultClosed L₃ E₃ 0 2),
    canonicalSemiregularity L₃ E₃ c₃ ((bundleEndDolbeaultExact L₃ E₃ 0 2).mkQ η)=0 →
    rawEndCenterClosed L₀ E (ttNativePull hg η.val.val) → ∀ q : ℕ,
    ∃ G : torusPureForms (k:=q+(q+1)) L₀ q,
      TorusDolbeault.dTypeMinus q G.val =
        sigmaTraceForm L₀ E c q (ttNativePull_smoothPure hg η.val.val η.val.property)

private theorem ttSigmaTraceForm_congr {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : d4WitnessCharts hg ι) (q : ℕ) (F G : RawEndForm L₀ E 2)
    (hF : rawEndSmoothPure L₀ E 0 F) (hG : rawEndSmoothPure L₀ E 0 G) (h : F=G) :
    sigmaTraceForm L₀ E c q (u:=F) hF=sigmaTraceForm L₀ E c q (u:=G) hG := by
  subst G
  rfl

set_option backward.isDefEq.respectTransparency true in
private theorem ttSigmaOnCycles_val_local {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : d4WitnessCharts hg ι) (q : ℕ) (U : bundleEndDolbeaultClosed L₀ E 0 2) :
    (sigmaOnCycles L₀ E c q U).val=sigmaTraceForm L₀ E c q (u:=U.val.val) U.val.property := by
  simp only [sigmaOnCycles,LinearMap.coe_mk,AddHom.coe_mk,Subtype.coe_mk]

set_option maxHeartbeats 900000 in
private theorem ttSigmaTracePull_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : d4WitnessCharts hg ι) (η : bundleEndDolbeaultClosed L₃ E₃ 0 2) (q : ℕ) :
    sigmaTraceForm L₀ E c q (ttNativePull_smoothPure hg η.val.val η.val.property) =
      (sigmaOnCycles L₀ E c q (ttPullNativeCycle hg η)).val := by
  let U := ttPullNativeCycle hg η
  have hU : rawEndSmoothPure L₀ E 0 U.val.val := U.val.property
  have hP : rawEndSmoothPure L₀ E 0 (ttNativePull hg η.val.val) :=
    ttNativePull_smoothPure hg η.val.val η.val.property
  have h : ttNativePull hg η.val.val = U.val.val := (ttPullNativeCycle_raw hg η).symm
  exact (ttSigmaTraceForm_congr hg c q _ _ hP hU h).trans (ttSigmaOnCycles_val_local hg c q U).symm

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 900000 in
private theorem ttSigmaPullTraceExact_of_raw_trace {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : d4WitnessCharts hg ι) (h : ttRawTracePullExact hg c) : ttSigmaPullTraceExact hg c := by
  intro κ _ _ c₃ η hσ q
  let U := ttPullNativeCycle hg η
  have hcl : rawEndCenterClosed L₀ E U.val.val :=
    (bundleEndD_eq_zero_iff_center L₀ E U.val).mp U.property
  have hP : rawEndCenterClosed L₀ E (ttNativePull hg η.val.val) := by
    rw [show ttNativePull hg η.val.val = U.val.val from (ttPullNativeCycle_raw hg η).symm]
    exact hcl
  obtain ⟨G,hG⟩ := h κ c₃ η hσ hP q.val
  exact ⟨G,hG.trans (ttSigmaTracePull_eq hg c η q.val)⟩

set_option maxHeartbeats 1800000 in
/-- The complete semiregularity conclusion conditional only on the
remaining exact raw trace pullback comparison. The three canonical
evaluation relations have already been proved unconditionally. -/
theorem ppavWitnessBundle_weakSemiregularity_of_raw_trace {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : d4WitnessCharts hg ι) (h : ttRawTracePullExact hg c) :
    (∃ (ev : TorusHT2 L₀→ₗ[ℂ]BundleDolbeaultExt L₀ E 2)
        (σ : BundleDolbeaultExt L₀ E 2→ₗ[ℂ]⨁ q : Fin (g-1),TorusDolbeaultCohomology L₀ q.val (q.val+2)),
      IsCanonicalAtiyahHKR L₀ E c ev ∧ IsCanonicalSemiregularity L₀ E c σ) ∧
    (∀ (ev : TorusHT2 L₀→ₗ[ℂ]BundleDolbeaultExt L₀ E 2)
        (σ : BundleDolbeaultExt L₀ E 2→ₗ[ℂ]⨁ q : Fin (g-1),TorusDolbeaultCohomology L₀ q.val (q.val+2)),
      IsCanonicalAtiyahHKR L₀ E c ev→IsCanonicalSemiregularity L₀ E c σ→
      ObeysBuchweitzFlenner L₀ E ev σ ∧ Function.Injective (σ.domRestrict (LinearMap.range ev)) ∧
      (g=3→Module.finrank ℂ (LinearMap.range ev)=6) ∧ ¬Function.Surjective ev ∧ ¬Function.Injective σ) := by
  exact ppavWitnessBundle_weakSemiregularity_of_comparisons hg c
    (ttCanonical_bivector_relation hg c) (ttCanonical_symmetric hg c)
    (ttCanonical_transverse hg c) (ttSigmaPullTraceExact_of_raw_trace hg c h)

end D4Assembly
end
end TruthMines.Results.WeakSemiregularityObstruction
