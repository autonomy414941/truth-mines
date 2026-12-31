module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVCurvaturePull
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVScalarTracePullBase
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
open scoped BigOperators ContDiff Manifold Matrix Topology DirectSum TensorProduct ExteriorAlgebra Matrix.Norms.Operator
noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false




section SigmaPullTrace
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
attribute [local instance] ttCurvPullDiscrete0
local instance : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0
local instance : ChartedSpace PV X := torusChartedSpace L₀
local instance : IsManifold 𝓘(ℝ,PV) ∞ X := torus_isRealManifold L₀
local instance : T2Space X := (ppavPeriodData g).fiberT2 0
local instance : CompactSpace X := (ppavPeriodData g).fiberCompact 0
local instance : IsManifold 𝓘(ℂ,PV) ∞ X :=
  haveI : IsManifold 𝓘(ℂ,PV) (⊤ : ℕ∞ω) X := torus_isManifold L₀
  IsManifold.of_le le_top
attribute [local instance] ttCurvPullHolomorphic0
attribute [local instance] ttCurvPullVectorReal0
attribute [local instance] ttCurvPullSmoothReal0
attribute [local instance] ttCurvPullDiscrete3
local instance : IsZLattice ℝ L₃ := (ppavPeriodData 3).fiberLattice 0
local instance : ChartedSpace (AbelianCover 3) X₃ := torusChartedSpace L₃
local instance : IsManifold 𝓘(ℝ,AbelianCover 3) ∞ X₃ := torus_isRealManifold L₃
local instance : T2Space X₃ := (ppavPeriodData 3).fiberT2 0
local instance : CompactSpace X₃ := (ppavPeriodData 3).fiberCompact 0
local instance : IsManifold 𝓘(ℂ,AbelianCover 3) ∞ X₃ :=
  haveI : IsManifold 𝓘(ℂ,AbelianCover 3) (⊤ : ℕ∞ω) X₃ := torus_isManifold L₃
  IsManifold.of_le le_top
attribute [local instance] ttCurvPullHolomorphic3
attribute [local instance] ttCurvPullVectorReal3
attribute [local instance] ttCurvPullSmoothReal3

local notation "Q" => (QuotientAddGroup.mk (s:=(Submodule.toAddSubgroup L₀)))
local notation "Q₃" => (QuotientAddGroup.mk (s:=(Submodule.toAddSubgroup L₃)))

private theorem ttTracePrimitiveSum (q : ℕ)
    (A K : TorusSmoothForm L₀ (q+(q+2))) (H G : torusPureForms (k:=q+(q+1)) L₀ q)
    (hH : TorusDolbeault.dTypeMinus q H.val=A-K) (hG : TorusDolbeault.dTypeMinus q G.val=K) :
    TorusDolbeault.dTypeMinus q (H+G).val=A := by
  change TorusDolbeault.differentialOnForms q (H.val+G.val)=A
  rw [map_add,TorusDolbeault.differentialOnForms_apply,TorusDolbeault.differentialOnForms_apply,hH,hG]
  exact sub_add_cancel A K

private theorem ttAtiyahCurvature_closed_local {ι : Type} [Fintype ι] [DecidableEq ι] (c : d4WitnessCharts hg ι) :
    rawEndCenterClosed L₀ E (atiyahCurvatureForm L₀ E c) :=
  (bundleEndD_eq_zero_iff_center L₀ E
    (⟨atiyahCurvatureForm L₀ E c,atiyahCurvatureForm_mem_pure L₀ E c⟩ : BundleEndPureForm L₀ E 1 1)).mp
    (atiyahCurvatureForm_D_zero L₀ E c)

private theorem ttTraceDifferenceTransport (A K U : RawEndForm L₀ E 2)
    (hA : rawEndSmoothPure L₀ E 1 A) (hK : rawEndSmoothPure L₀ E 1 K)
    (hAc : rawEndCenterClosed L₀ E A) (hKc : rawEndCenterClosed L₀ E K)
    (hU : rawEndSmoothPure L₀ E 0 U) (hcU : rawEndCenterClosed L₀ E U)
    (Δ : RawEndForm L₀ E 1) (hΔ : rawEndSmoothPure L₀ E 1 Δ)
    (hD : ttEndD hg Δ=A-K) (q : ℕ)
    (F G : TorusSmoothForm L₀ (q+(q+2)))
    (hF : ttCurvatureTrace hg A hA hAc U hU q=F)
    (hG : ttCurvatureTrace hg K hK hKc U hU q=G) :
    ∃ H : torusPureForms (k:=q+(q+1)) L₀ q, TorusDolbeault.dTypeMinus q H.val=F-G := by
  obtain ⟨H,hH⟩ := ttCurvatureTrace_exact_difference hg A K hA hK hAc hKc U hU hcU Δ hΔ hD q
  exact ⟨H,hH.trans (congrArg₂ (fun a b : TorusSmoothForm L₀ (q+(q+2))=>a-b) hF hG)⟩

private theorem ttTraceDifferenceTransport_exists (A K U : RawEndForm L₀ E 2)
    (hA : rawEndSmoothPure L₀ E 1 A) (hK : rawEndSmoothPure L₀ E 1 K)
    (hAc : rawEndCenterClosed L₀ E A) (hKc : rawEndCenterClosed L₀ E K)
    (hU : rawEndSmoothPure L₀ E 0 U) (hcU : rawEndCenterClosed L₀ E U)
    (hΔ : ∃ Δ : RawEndForm L₀ E 1, rawEndSmoothPure L₀ E 1 Δ ∧ ttEndD hg Δ=A-K)
    (q : ℕ) (F G : TorusSmoothForm L₀ (q+(q+2)))
    (hF : ttCurvatureTrace hg A hA hAc U hU q=F)
    (hG : ttCurvatureTrace hg K hK hKc U hU q=G) :
    ∃ H : torusPureForms (k:=q+(q+1)) L₀ q, TorusDolbeault.dTypeMinus q H.val=F-G := by
  obtain ⟨Δ,hΔ,hD⟩ := hΔ
  exact ttTraceDifferenceTransport hg A K U hA hK hAc hKc hU hcU Δ hΔ hD q F G hF hG

/-- Bundle the raw comparison data to keep the dependent proof fields
abstract during the scalar transport argument. -/
private structure TTTraceData (q : ℕ) (F G : TorusSmoothForm L₀ (q+(q+2))) where
  A : RawEndForm L₀ E 2
  K : RawEndForm L₀ E 2
  U : RawEndForm L₀ E 2
  hA : rawEndSmoothPure L₀ E 1 A
  hK : rawEndSmoothPure L₀ E 1 K
  hAc : rawEndCenterClosed L₀ E A
  hKc : rawEndCenterClosed L₀ E K
  hU : rawEndSmoothPure L₀ E 0 U
  hcU : rawEndCenterClosed L₀ E U
  hDelta : ∃ Δ : RawEndForm L₀ E 1, rawEndSmoothPure L₀ E 1 Δ ∧ ttEndD hg Δ=A-K
  hF : ttCurvatureTrace hg A hA hAc U hU q=F
  hG : ttCurvatureTrace hg K hK hKc U hU q=G

private theorem ttTraceData_exact (q : ℕ) (F G : TorusSmoothForm L₀ (q+(q+2))) (D : TTTraceData hg q F G) :
    ∃ H : torusPureForms (k:=q+(q+1)) L₀ q, TorusDolbeault.dTypeMinus q H.val=F-G := by
  cases D with
  | mk A K U hA hK hAc hKc hU hcU hDelta hF hG =>
    exact ttTraceDifferenceTransport_exists hg A K U hA hK hAc hKc hU hcU hDelta q F G hF hG

set_option maxHeartbeats 900000 in
private theorem ttCurvatureTrace_pulledSigma {κ : Type} [Fintype κ] [DecidableEq κ]
    (c₃ : d4WitnessCharts (g:=3) le_rfl κ) (η : bundleEndDolbeaultClosed L₃ E₃ 0 2)
    (hA₃ : rawEndSmoothPure L₃ E₃ 1 (atiyahCurvatureForm L₃ E₃ c₃))
    (hA₃c : rawEndCenterClosed L₃ E₃ (atiyahCurvatureForm L₃ E₃ c₃))
    (hK : rawEndSmoothPure L₀ E 1 (ttNativePull hg (atiyahCurvatureForm L₃ E₃ c₃)))
    (hKc : rawEndCenterClosed L₀ E (ttNativePull hg (atiyahCurvatureForm L₃ E₃ c₃)))
    (hU : rawEndSmoothPure L₀ E 0 (ttNativePull hg η.val.val)) (q : ℕ) :
    ttCurvatureTrace hg (ttNativePull hg (atiyahCurvatureForm L₃ E₃ c₃)) hK hKc (ttNativePull hg η.val.val) hU q =
      ttTorusPull hg (sigmaTraceForm L₃ E₃ c₃ q η.val.property) := by
  have hPull := ttCurvatureTrace_pull hg (atiyahCurvatureForm L₃ E₃ c₃) hA₃ hA₃c η.val.val η.val.property hK hKc hU q
  have hSigma := ttCurvatureTrace_eq_sigma (g:=3) le_rfl c₃ η.val.val η.val.property hA₃ hA₃c q
  exact hPull.trans (congrArg (ttTorusPull hg) hSigma)


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
private theorem ttSigmaTrace_data {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (c : d4WitnessCharts hg ι) (c₃ : d4WitnessCharts (g:=3) le_rfl κ)
    (η : bundleEndDolbeaultClosed L₃ E₃ 0 2)
    (hclosed : rawEndCenterClosed L₀ E (ttNativePull hg η.val.val))
    (hU : rawEndSmoothPure L₀ E 0 (ttNativePull hg η.val.val)) (q : ℕ) :
    Nonempty (TTTraceData hg q (sigmaTraceForm L₀ E c q hU)
      (ttTorusPull hg (sigmaTraceForm L₃ E₃ c₃ q η.val.property))) := by
  have hA := atiyahCurvatureForm_mem_pure L₀ E c
  have hAc := ttAtiyahCurvature_closed_local hg c
  have hA₃ := atiyahCurvatureForm_mem_pure L₃ E₃ c₃
  have hA₃c := ttAtiyahCurvature_closed_local (g:=3) le_rfl c₃
  have hK := ttNativePull_smoothPure hg (atiyahCurvatureForm L₃ E₃ c₃) hA₃
  have hKc := ttCurvaturePull_closed hg c c₃
  have hDelta := ttCurvaturePullDifference hg c c₃
  have hT := ttCurvatureTrace_pulledSigma hg c₃ η hA₃ hA₃c hK hKc hU q
  have hAeq := ttCurvatureTrace_eq_sigma hg c (ttNativePull hg η.val.val) hU hA hAc q
  refine ⟨{
    A := atiyahCurvatureForm L₀ E c
    K := ttNativePull hg (atiyahCurvatureForm L₃ E₃ c₃)
    U := ttNativePull hg η.val.val
    hA := ?_
    hK := ?_
    hAc := ?_
    hKc := ?_
    hU := ?_
    hcU := ?_
    hDelta := ?_
    hF := ?_
    hG := ?_
  }⟩
  · exact hA
  · exact hK
  · exact hAc
  · exact hKc
  · exact hU
  · exact hclosed
  · exact hDelta
  · exact hAeq
  · exact hT


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
private theorem ttSigmaCurvature_trace_difference {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (c : d4WitnessCharts hg ι) (c₃ : d4WitnessCharts (g:=3) le_rfl κ)
    (η : bundleEndDolbeaultClosed L₃ E₃ 0 2)
    (hclosed : rawEndCenterClosed L₀ E (ttNativePull hg η.val.val))
    (hU : rawEndSmoothPure L₀ E 0 (ttNativePull hg η.val.val)) (q : ℕ) :
    ∃ G : torusPureForms (k:=q+(q+1)) L₀ q,
      TorusDolbeault.dTypeMinus q G.val=sigmaTraceForm L₀ E c q hU-
        ttTorusPull hg (sigmaTraceForm L₃ E₃ c₃ q η.val.property) := by
  let F : TorusSmoothForm L₀ (q+(q+2)) := sigmaTraceForm L₀ E c q hU
  let G : TorusSmoothForm L₀ (q+(q+2)) := ttTorusPull hg (sigmaTraceForm L₃ E₃ c₃ q η.val.property)
  change ∃ H : torusPureForms (k:=q+(q+1)) L₀ q, TorusDolbeault.dTypeMinus q H.val = F-G
  have hData : Nonempty (TTTraceData hg q F G) := ttSigmaTrace_data hg c c₃ η hclosed hU q
  let D : TTTraceData hg q F G := Classical.choice hData
  have hResult := ttTraceData_exact hg q F G D
  exact hResult


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private theorem ttSigmaPull_exact_trace {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (c : d4WitnessCharts hg ι) (c₃ : d4WitnessCharts (g:=3) le_rfl κ)
    (η : bundleEndDolbeaultClosed L₃ E₃ 0 2)
    (hσ : canonicalSemiregularity L₃ E₃ c₃ ((bundleEndDolbeaultExact L₃ E₃ 0 2).mkQ η)=0)
    (hclosed : rawEndCenterClosed L₀ E (ttNativePull hg η.val.val)) (q : ℕ) :
    ∃ G : torusPureForms (k:=q+(q+1)) L₀ q,
      TorusDolbeault.dTypeMinus q G.val=sigmaTraceForm L₀ E c q (ttNativePull_smoothPure hg η.val.val η.val.property) := by
  obtain ⟨H,hH⟩ := ttSigmaCurvature_trace_difference hg c c₃ η hclosed
    (ttNativePull_smoothPure hg η.val.val η.val.property) q
  obtain ⟨G,hG⟩ := ttSigmaCentral_pull_exact hg c₃ η hσ q
  generalize hA : sigmaTraceForm L₀ E c q (ttNativePull_smoothPure hg η.val.val η.val.property)=A at hH ⊢
  generalize hK : ttTorusPull hg (sigmaTraceForm L₃ E₃ c₃ q η.val.property)=K at hH hG
  exact ⟨H+G,ttTracePrimitiveSum (g:=g) q A K H G hH hG⟩

end SigmaPullTrace
end
end TruthMines.Results.WeakSemiregularityObstruction
