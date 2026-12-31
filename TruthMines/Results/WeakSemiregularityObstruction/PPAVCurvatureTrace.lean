module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVAtiyahPullComparison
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




section CurvatureTrace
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

local notation "wedge" => rawEndWedge L₀ E
local notation "powF" => rawEndPower L₀ E
local notation "castF" => rawEndCast L₀ E

private def ttCurvatureTrace (A : RawEndForm L₀ E 2) (hA : rawEndSmoothPure L₀ E 1 A)
    (hcA : rawEndCenterClosed L₀ E A) (η : RawEndForm L₀ E 2) (hη : rawEndSmoothPure L₀ E 0 η)
    (q : ℕ) : TorusSmoothForm L₀ (q+(q+2)) :=
  (q.factorial:ℂ)⁻¹ • rawTraceTorusForm L₀ E
    (rawEndCast_smoothPure L₀ E (show 2*q+2=q+(q+2) by omega)
      (rawEndWedge_smoothPure L₀ E (rawEndPower_smoothClosed L₀ E A hA hcA q).1 hη))

private theorem ttCurvatureTrace_pure (A : RawEndForm L₀ E 2) (hA : rawEndSmoothPure L₀ E 1 A)
    (hcA : rawEndCenterClosed L₀ E A) (η : RawEndForm L₀ E 2) (hη : rawEndSmoothPure L₀ E 0 η)
    (q : ℕ) : ttCurvatureTrace hg A hA hcA η hη q∈torusPureForms L₀ q := by
  unfold ttCurvatureTrace
  exact (torusPureForms L₀ q).smul_mem _ (rawTraceTorusForm_pure L₀ E _)

private theorem ttTraceTorus_sub {k p : ℕ} {F H : RawEndForm L₀ E k}
    (hF : rawEndSmoothPure L₀ E p F) (hH : rawEndSmoothPure L₀ E p H) :
    rawTraceTorusForm L₀ E (ttRawSmoothPure_sub hg hF hH)=rawTraceTorusForm L₀ E hF-rawTraceTorusForm L₀ E hH := by
  apply TorusSmoothForm.ext_of_lift
  rw [TorusSmoothForm.lift_sub,rawTraceTorusForm_lift,rawTraceTorusForm_lift,rawTraceTorusForm_lift]
  funext y
  change rawEndTrace L₀ E (F-H) (QuotientAddGroup.mk y)=_
  rw [map_sub]
  rfl

private theorem ttCurvatureTrace_exact_difference (A K : RawEndForm L₀ E 2)
    (hA : rawEndSmoothPure L₀ E 1 A) (hK : rawEndSmoothPure L₀ E 1 K)
    (hAc : rawEndCenterClosed L₀ E A) (hKc : rawEndCenterClosed L₀ E K)
    (η : RawEndForm L₀ E 2) (hη : rawEndSmoothPure L₀ E 0 η) (hcη : rawEndCenterClosed L₀ E η)
    (Δ : RawEndForm L₀ E 1) (hΔ : rawEndSmoothPure L₀ E 1 Δ) (hD : ttEndD hg Δ=A-K) (q : ℕ) :
    ∃ G : torusPureForms (k:=q+(q+1)) L₀ q,
      TorusDolbeault.dTypeMinus q G.val=ttCurvatureTrace hg A hA hAc η hη q-ttCurvatureTrace hg K hK hKc η hη q := by
  cases q with
  | zero =>
    refine ⟨0,?_⟩
    change TorusDolbeault.differentialOnForms 0 0=_
    rw [map_zero]
    exact (sub_self (ttCurvatureTrace hg A hA hAc η hη 0)).symm
  | succ n =>
    let q := n+1
    let U := wedge (ttPowerPrimitive hg A K Δ n) η
    let V := castF (show (2*n+1)+2=q+(q+1) by dsimp [q];omega) U
    let P := castF (show 2*q+2=q+(q+2) by omega) (wedge (powF A q) η)
    let Q := castF (show 2*q+2=q+(q+2) by omega) (wedge (powF K q) η)
    have hU : rawEndSmoothPure L₀ E q U := rawEndWedge_smoothPure L₀ E (p:=n+1) (r:=0)
      (ttPowerPrimitive_good hg A K Δ hA hK hKc hΔ n) hη
    have hV : rawEndSmoothPure L₀ E q V := rawEndCast_smoothPure L₀ E _ hU
    have hP : rawEndSmoothPure L₀ E q P := rawEndCast_smoothPure L₀ E _
      (rawEndWedge_smoothPure L₀ E (p:=q) (r:=0) (rawEndPower_smoothClosed L₀ E A hA hAc q).1 hη)
    have hQ : rawEndSmoothPure L₀ E q Q := rawEndCast_smoothPure L₀ E _
      (rawEndWedge_smoothPure L₀ E (p:=q) (r:=0) (rawEndPower_smoothClosed L₀ E K hK hKc q).1 hη)
    have hVP : ttEndD hg V=P-Q := by
      unfold V U P Q
      rw [ttEndD_cast,ttTracePowerPrimitive_D hg A K Δ η hA hK hAc hKc hΔ hD hη hcη,map_sub]
      rfl
    have hDV : rawEndSmoothPure L₀ E q (ttEndD hg V) := by rw [hVP]; exact ttRawSmoothPure_sub hg hP hQ
    refine ⟨⟨(q.factorial:ℂ)⁻¹ • rawTraceTorusForm L₀ E hV,
      (torusPureForms L₀ q).smul_mem _ (rawTraceTorusForm_pure L₀ E hV)⟩,?_⟩
    change TorusDolbeault.dTypeMinus q ((q.factorial:ℂ)⁻¹ • rawTraceTorusForm L₀ E hV)=
      (q.factorial:ℂ)⁻¹ • rawTraceTorusForm L₀ E hP-(q.factorial:ℂ)⁻¹ • rawTraceTorusForm L₀ E hQ
    change TorusDolbeault.differentialOnForms q ((q.factorial:ℂ)⁻¹ • rawTraceTorusForm L₀ E hV)=_
    rw [map_smul,TorusDolbeault.differentialOnForms_apply,ttEndD_trace hg (show q≤q+(q+1) by omega) hV hDV]
    have he : rawTraceTorusForm L₀ E hDV=rawTraceTorusForm L₀ E (ttRawSmoothPure_sub hg hP hQ) := by
      apply TorusSmoothForm.ext_of_lift
      rw [rawTraceTorusForm_lift,rawTraceTorusForm_lift,hVP]
    rw [he,ttTraceTorus_sub hg hP hQ]
    exact smul_sub (q.factorial:ℂ)⁻¹ (rawTraceTorusForm L₀ E hP) (rawTraceTorusForm L₀ E hQ)

end CurvatureTrace
end
end TruthMines.Results.WeakSemiregularityObstruction
