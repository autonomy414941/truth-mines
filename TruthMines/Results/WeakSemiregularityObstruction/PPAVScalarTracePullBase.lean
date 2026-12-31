module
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

local notation "Q" => (QuotientAddGroup.mk (s:=(Submodule.toAddSubgroup L₀)))
local notation "Q₃" => (QuotientAddGroup.mk (s:=(Submodule.toAddSubgroup L₃)))

private theorem ttPullCentralPoint_mk (y : PV) : ttPullCentralPoint hg (Q y)=Q₃ (pr y) := by
  unfold ttPullCentralPoint
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  rw [←map_sub]
  exact ppavCoverProj_mem_L0 hg (QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq (Q y)))

set_option maxHeartbeats 700000 in
private theorem ttTorusTrace_pull {k p : ℕ} (η : RawEndForm L₃ E₃ k) (hη : rawEndSmoothPure L₃ E₃ p η)
    (hP : rawEndSmoothPure L₀ E p (ttNativePull hg η)) :
    rawTraceTorusForm L₀ E hP=ttTorusPull hg (rawTraceTorusForm L₃ E₃ hη) := by
  let F : TorusSmoothForm L₀ k := rawTraceTorusForm L₀ E hP
  let H : TorusSmoothForm L₃ k := rawTraceTorusForm L₃ E₃ hη
  change F=ttTorusPull hg H
  have hF : F.lift = fun y => rawEndTrace L₀ E (ttNativePull hg η) (Q y) :=
    rawTraceTorusForm_lift L₀ E (η:=ttNativePull hg η) hP
  have hH : H.lift = fun y => rawEndTrace L₃ E₃ η (Q₃ y) :=
    rawTraceTorusForm_lift L₃ E₃ (η:=η) hη
  apply TorusSmoothForm.ext_of_lift
  rw [hF,ttTorusPull_lift hg H,hH]
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  change rawEndTrace L₀ E (ttNativePull hg η) (Q y) v=rawEndTrace L₃ E₃ η (Q₃ (pr y)) (pr ∘ v)
  have he := ttNativePull_trace hg η (Q y) v
  have hm := congrArg (fun x : X₃ => rawEndTrace L₃ E₃ η x (pr ∘ v))
    (ttPullCentralPoint_mk hg y)
  exact he.trans hm

private theorem ttTorusPull_smul {k : ℕ} (c : ℂ) (F : TorusSmoothForm L₃ k) :
    ttTorusPull hg (c • F)=c • ttTorusPull hg F := by
  apply TorusSmoothForm.ext_of_lift
  rw [ttTorusPull_lift,TorusSmoothForm.lift_smul,TorusSmoothForm.lift_smul,ttTorusPull_lift]
  funext y
  ext v
  rfl

private theorem ttNativePull_power (A : RawEndForm L₃ E₃ 2) (q : ℕ) :
    ttNativePull hg (rawEndPower L₃ E₃ A q)=rawEndPower L₀ E (ttNativePull hg A) q := by
  induction q with
  | zero =>
    funext x
    apply AlternatingMap.ext
    intro v
    apply nativeEndMatrix_injective L₀ E (mem_baseSet_trivializationAt _ _ x)
    rw [ttNativePull_eval]
    simp only [rawEndPower,AlternatingMap.constOfIsEmpty_apply,Function.const_apply]
    rw [nativeEndMatrix_id L₃ E₃ (mem_baseSet_trivializationAt _ _ _),nativeEndMatrix_id L₀ E (mem_baseSet_trivializationAt _ _ _),
      Matrix.mul_one,ttPull_UV]
  | succ q ih =>
    rw [rawEndPower,rawEndPower,ttNativePull_wedge,ih]

private theorem ttNativePull_cast {k l : ℕ} (h : k=l) (η : RawEndForm L₃ E₃ k) :
    ttNativePull hg (rawEndCast L₃ E₃ h η)=rawEndCast L₀ E h (ttNativePull hg η) := by
  cases h
  rw [rawEndCast_refl,rawEndCast_refl]

private theorem ttCurvatureTrace_pull (A : RawEndForm L₃ E₃ 2) (hA : rawEndSmoothPure L₃ E₃ 1 A)
    (hcA : rawEndCenterClosed L₃ E₃ A) (η : RawEndForm L₃ E₃ 2) (hη : rawEndSmoothPure L₃ E₃ 0 η)
    (hK : rawEndSmoothPure L₀ E 1 (ttNativePull hg A)) (hKc : rawEndCenterClosed L₀ E (ttNativePull hg A))
    (hU : rawEndSmoothPure L₀ E 0 (ttNativePull hg η)) (q : ℕ) :
    ttCurvatureTrace hg (ttNativePull hg A) hK hKc (ttNativePull hg η) hU q=
      ttTorusPull hg (ttCurvatureTrace (g:=3) le_rfl A hA hcA η hη q) := by
  let P := rawEndCast L₃ E₃ (show 2*q+2=q+(q+2) by omega) (rawEndWedge L₃ E₃ (rawEndPower L₃ E₃ A q) η)
  let P' := rawEndCast L₀ E (show 2*q+2=q+(q+2) by omega)
    (rawEndWedge L₀ E (rawEndPower L₀ E (ttNativePull hg A) q) (ttNativePull hg η))
  have hP : rawEndSmoothPure L₃ E₃ q P := rawEndCast_smoothPure L₃ E₃ _
    (rawEndWedge_smoothPure L₃ E₃ (p:=q) (r:=0) (rawEndPower_smoothClosed L₃ E₃ A hA hcA q).1 hη)
  have hP' : rawEndSmoothPure L₀ E q P' := rawEndCast_smoothPure L₀ E _
    (rawEndWedge_smoothPure L₀ E (p:=q) (r:=0) (rawEndPower_smoothClosed L₀ E _ hK hKc q).1 hU)
  have he : ttNativePull hg P=P' := by
    unfold P P'
    rw [ttNativePull_cast,ttNativePull_wedge,ttNativePull_power]
  have hPull : rawEndSmoothPure L₀ E q (ttNativePull hg P) := he.symm ▸ hP'
  change (q.factorial:ℂ)⁻¹ • rawTraceTorusForm L₀ E hP'=
    ttTorusPull hg ((q.factorial:ℂ)⁻¹ • rawTraceTorusForm L₃ E₃ hP)
  rw [ttTorusPull_smul,←ttTorusTrace_pull hg P hP hPull]
  congr 1
  apply TorusSmoothForm.ext_of_lift
  rw [rawTraceTorusForm_lift,rawTraceTorusForm_lift,he]

set_option backward.isDefEq.respectTransparency true in
private theorem ttCurvatureTrace_eq_sigma {ι:Type} [Fintype ι] [DecidableEq ι]
    (c : d4WitnessCharts hg ι) (η : RawEndForm L₀ E 2) (hη : rawEndSmoothPure L₀ E 0 η)
    (hA : rawEndSmoothPure L₀ E 1 (atiyahCurvatureForm L₀ E c))
    (hAc : rawEndCenterClosed L₀ E (atiyahCurvatureForm L₀ E c)) (q : ℕ) :
    ttCurvatureTrace hg (atiyahCurvatureForm L₀ E c) hA hAc η hη q=sigmaTraceForm L₀ E c q hη := rfl

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1000000 in
private theorem ttSigmaCentral_pull_exact {κ : Type} [Fintype κ] [DecidableEq κ]
    (c₃ : d4WitnessCharts (g:=3) le_rfl κ) (η : bundleEndDolbeaultClosed L₃ E₃ 0 2)
    (hσ : canonicalSemiregularity L₃ E₃ c₃ ((bundleEndDolbeaultExact L₃ E₃ 0 2).mkQ η)=0) (q : ℕ) :
    ∃ G : torusPureForms (k:=q+(q+1)) L₀ q,
      TorusDolbeault.dTypeMinus q G.val=ttTorusPull hg (sigmaTraceForm L₃ E₃ c₃ q η.val.property) := by
  by_cases hq:q<2
  · let j : Fin (3-1) := ⟨q,hq⟩
    have hh := congrArg (fun f=>f j) hσ
    rw [canonicalSemiregularity_component L₃ E₃ c₃ η j] at hh
    change (torusDolbeaultExact L₃ j.val (j.val+2)).mkQ (sigmaOnCycles L₃ E₃ c₃ j.val η)=0 at hh
    dsimp [j] at hh
    rw [Submodule.Quotient.mk_eq_zero] at hh
    exact ttTorusPull_exact hg (sigmaOnCycles L₃ E₃ c₃ q η) hh
  · have hz : sigmaTraceForm L₃ E₃ c₃ q η.val.property=0 :=
      ttCentralHighAnti_form _ (by omega) (by omega) (sigmaTraceForm_pure L₃ E₃ c₃ q η.val.property)
    rw [hz,ttTorusPull_zero]
    refine ⟨0,?_⟩
    change TorusDolbeault.differentialOnForms q 0=0
    exact map_zero _


end SigmaPullTrace
end
end TruthMines.Results.WeakSemiregularityObstruction
