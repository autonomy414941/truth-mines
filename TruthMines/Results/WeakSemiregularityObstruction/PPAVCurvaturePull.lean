module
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
import all TruthMines.Core.Geometry.Hodge.ChernWeil.ChernTraceGluing
import all TruthMines.Core.Geometry.Hodge.ChernWeil.ChernTraceLocal
import all TruthMines.Core.Geometry.Hodge.ChernWeil.ChernConnectionLocal

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeMatrixBridge
import TruthMines.Core.Geometry.Hodge.ComplexTori.DeRhamAveraging

import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVWeakSemiregularity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

namespace TruthMines.Results.WeakSemiregularityObstruction

open Bundle Set Filter Complex TruthMines.Core.Geometry.Hodge
open TruthMines.Core.Geometry.Hodge.TorusHodge
open TruthMines.Core.Geometry.Hodge.TorusHodge.Spectral
open TruthMines.Core.Geometry.Hodge.TorusHodgeRiemann
open scoped BigOperators ContDiff Manifold Matrix Topology DirectSum TensorProduct ExteriorAlgebra Matrix.Norms.Operator
noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false




section CurvaturePull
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

private theorem ttAddDiff {M : Type*} [AddCommGroup M] {a b c : M}
    (h : a=b+c) : c=a-b := by rw [h];abel

private theorem ttDiffCancel {M : Type*} [AddCommGroup M] (a b c : M) :
    a-b=(a-c)-(b-c) := by abel

private def ttNativePullLM (k : ℕ) : RawEndForm L₃ E₃ k→ₗ[ℂ]RawEndForm L₀ E k where
  toFun := ttNativePull hg
  map_add' := ttNativePull_linear_add hg
  map_smul' a F := ttNativePull_linear_smul hg a F

private theorem ttNativePullLM_apply {k : ℕ} (F : RawEndForm L₃ E₃ k) :
    ttNativePullLM hg k F=ttNativePull hg F := rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
private theorem ttAtDiff_D {ι:Type} [Fintype ι] [DecidableEq ι] (c : d4WitnessCharts hg ι) (z : PV) :
    d 0 0 (ttAtDiffNative hg c z)=(ttActualAtNative hg c z).val-(ttProjectedAtNative hg z).val :=
  ttAddDiff (ttActualAtNative_compare hg c z)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
private theorem ttAtDiff_D_pure {ι:Type} [Fintype ι] [DecidableEq ι] (c : d4WitnessCharts hg ι) (z : PV) :
    rawEndSmoothPure L₀ E 0 (d 0 0 (ttAtDiffNative hg c z)) := by
  rw [ttAtDiff_D hg c z]
  have hA : rawEndSmoothPure L₀ E 0 (ttActualAtNative hg c z).val := (ttActualAtNative hg c z).property
  have hP : rawEndSmoothPure L₀ E 0 (ttProjectedAtNative hg z).val := (ttProjectedAtNative hg z).property
  exact ttRawSmoothPure_sub hg (k:=1) (p:=0) hA hP

private def ttCurvaturePrimitive0 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (c : d4WitnessCharts hg ι) (c₃ : d4WitnessCharts (g:=3) le_rfl κ) (z : PV) :
    BundleEndPureForm L₀ E 0 0 :=
  ttAtDiffNative hg c z-ttNativePullPure hg 0 (ttAtDiffNative (g:=3) le_rfl c₃ (pr z))

set_option maxHeartbeats 900000 in
private theorem ttNativePull_neg {k : ℕ} (B : RawEndForm L₃ E₃ k) :
    ttNativePull hg (-B)= -ttNativePull hg B := by
  calc
    _=ttNativePull hg ((-1:ℂ) • B) := congrArg (ttNativePull hg) (neg_one_smul ℂ B).symm
    _=(-1:ℂ) • ttNativePull hg B := ttNativePull_linear_smul hg (-1) B
    _=_ := neg_one_smul ℂ (ttNativePull hg B)

set_option maxHeartbeats 900000 in
private theorem ttNativePull_sub {k : ℕ} (A B : RawEndForm L₃ E₃ k) :
    ttNativePull hg (A-B)=ttNativePull hg A-ttNativePull hg B := by
  rw [sub_eq_add_neg,ttNativePull_linear_add hg,ttNativePull_neg hg]
  rfl

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1000000 in
private theorem ttCurvaturePrimitive0_pulled_D {κ : Type} [Fintype κ] [DecidableEq κ]
    (c₃ : d4WitnessCharts (g:=3) le_rfl κ) (z : PV) :
    d 0 0 (ttNativePullPure hg 0 (ttAtDiffNative (g:=3) le_rfl c₃ (pr z)))=
      ttNativePull hg (ttActualAtNative (g:=3) le_rfl c₃ (pr z)).val-(ttProjectedAtNative hg z).val := by
  have hD := ttNativePull_D hg (ttAtDiffNative (g:=3) le_rfl c₃ (pr z))
    (ttAtDiff_D_pure (g:=3) le_rfl c₃ (pr z))
  have h₂ := ttAtDiff_D (g:=3) le_rfl c₃ (pr z)
  have hp := ttProjectedAt_pull hg z
  have ht := congrArg (ttNativePull hg (k:=1)) h₂
  have hm := ttNativePull_sub hg (ttActualAtNative (g:=3) le_rfl c₃ (pr z)).val
    (ttProjectedAtNative (g:=3) le_rfl (pr z)).val
  have hs := congrArg
    (fun t : RawEndForm L₀ E 1=>ttNativePull hg (ttActualAtNative (g:=3) le_rfl c₃ (pr z)).val-t) hp.symm
  exact hD.trans (ht.trans (hm.trans hs))

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1200000 in
private theorem ttCurvaturePrimitive0_D {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (c : d4WitnessCharts hg ι) (c₃ : d4WitnessCharts (g:=3) le_rfl κ) (z : PV) :
    d 0 0 (ttCurvaturePrimitive0 hg c c₃ z) =
      (ttActualAtNative hg c z).val-ttNativePull hg (ttActualAtNative (g:=3) le_rfl c₃ (pr z)).val := by
  have h₁ := ttAtDiff_D hg c z
  have h₂ := ttCurvaturePrimitive0_pulled_D hg c₃ z
  unfold ttCurvaturePrimitive0
  generalize hx : ttAtDiffNative hg c z=x at h₁ ⊢
  generalize hy : ttNativePullPure hg 0 (ttAtDiffNative (g:=3) le_rfl c₃ (pr z))=y at h₂ ⊢
  generalize ha : (ttActualAtNative hg c z).val=a at h₁ ⊢
  generalize hb : ttNativePull hg (ttActualAtNative (g:=3) le_rfl c₃ (pr z)).val=b at h₂ ⊢
  generalize hp : (ttProjectedAtNative hg z).val=p at h₁ h₂
  rw [map_sub,h₁,h₂]
  exact (ttDiffCancel a b p).symm


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
private theorem ttActualAtNative_raw {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : d4WitnessCharts hg ι) (z : PV) :
    (ttActualAtNative hg c z).val=rawEndHoloInterior L₀ E z (atiyahCurvatureForm L₀ E c) := rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
private theorem ttCurvatureContractions {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (c : d4WitnessCharts hg ι) (c₃ : d4WitnessCharts (g:=3) le_rfl κ) (z : PV) :
    rawEndHoloInterior L₀ E z
      (atiyahCurvatureForm L₀ E c-ttNativePull hg (atiyahCurvatureForm L₃ E₃ c₃)) =
      d 0 0 (ttCurvaturePrimitive0 hg c c₃ z) := by
  rw [map_sub,ttNativePull_holoInterior,ttCurvaturePrimitive0_D hg c c₃ z,
    ttActualAtNative_raw hg c z,ttActualAtNative_raw (g:=3) le_rfl c₃ (pr z)]

private theorem ttCurvatureDiff_fromNative
    (A K : RawEndForm L₀ E 2) (hA : rawEndSmoothPure L₀ E 1 A) (hK : rawEndSmoothPure L₀ E 1 K)
    (dx : PV→BundleEndPureForm L₀ E 0 0)
    (he : ∀ z,rawEndHoloInterior L₀ E z (A-K)=d 0 0 (dx z)) :
    ∃ Δ : RawEndForm L₀ E 1, rawEndSmoothPure L₀ E 1 Δ ∧ ttEndD hg Δ=A-K := by
  let ξ (i : Fin g) := dx (B₀ i)
  have hDx (i : Fin g) : ttEndD hg (ξ i).val=rawEndHoloInterior L₀ E (B₀ i) (A-K) :=
    (ttEndD_eq_native hg (ξ i)).trans (he (B₀ i)).symm
  have hsub : rawEndSmoothPure L₀ E 1 (A-K) := ttRawSmoothPure_sub hg (k:=2) (p:=1) hA hK
  have hGood (i : Fin g) : rawEndSmoothPure L₀ E 0 (ttEndD hg (ξ i).val) :=
    (hDx i).symm ▸ rawEndHoloInterior_smoothPure L₀ E (k:=1) (p:=0) hsub (B₀ i)
  exact ttFullCurvatureDiff hg A K hA hK (fun i=>(ξ i).val) (fun i=>(ξ i).property) hGood (fun i=>(hDx i).symm)

set_option maxHeartbeats 1500000 in
private theorem ttCurvaturePullDifference {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (c : d4WitnessCharts hg ι) (c₃ : d4WitnessCharts (g:=3) le_rfl κ) :
    ∃ Δ : RawEndForm L₀ E 1, rawEndSmoothPure L₀ E 1 Δ ∧
      ttEndD hg Δ=atiyahCurvatureForm L₀ E c-ttNativePull hg (atiyahCurvatureForm L₃ E₃ c₃) :=
  ttCurvatureDiff_fromNative hg (atiyahCurvatureForm L₀ E c)
    (ttNativePull hg (atiyahCurvatureForm L₃ E₃ c₃)) (atiyahCurvatureForm_mem_pure L₀ E c)
    (ttNativePull_smoothPure hg _ (atiyahCurvatureForm_mem_pure L₃ E₃ c₃))
    (ttCurvaturePrimitive0 hg c c₃) (ttCurvatureContractions hg c c₃)

private theorem ttEndD_sub_native {k p : ℕ} {A K : RawEndForm L₀ E k}
    (hA : rawEndSmoothPure L₀ E p A) (hK : rawEndSmoothPure L₀ E p K) :
    ttEndD hg (A-K)=ttEndD hg A-ttEndD hg K := by
  rw [sub_eq_add_neg,ttEndD_add hg hA (ttRawSmoothPure_neg hg hK),ttEndD_neg hg K hK]
  rfl

private theorem ttCurvatureBoundary_closed (A K : RawEndForm L₀ E 2)
    (hA : rawEndSmoothPure L₀ E 1 A) (hK : rawEndSmoothPure L₀ E 1 K)
    (hAc : rawEndCenterClosed L₀ E A)
    (Δ : RawEndForm L₀ E 1) (hΔ : rawEndSmoothPure L₀ E 1 Δ) (hD : ttEndD hg Δ=A-K) :
    rawEndCenterClosed L₀ E K := by
  have hDD := ttEndD_zero_of_closed hg (ttEndD hg Δ) (ttEndD_closed hg Δ (by decide : 1≤1) hΔ)
  have he : ttEndD hg (ttEndD hg Δ)=ttEndD hg (A-K) := congrArg (ttEndD hg (k:=2)) hD
  have hz := he.symm.trans hDD
  have hzero : ttEndD hg A-ttEndD hg K=0 := (ttEndD_sub_native hg hA hK).symm.trans hz
  exact ttEndD_closed_of_zero hg K ((sub_eq_zero.mp hzero).symm.trans (ttEndD_zero_of_closed hg A hAc))

set_option maxHeartbeats 1500000 in
private theorem ttCurvaturePull_closed {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (c : d4WitnessCharts hg ι) (c₃ : d4WitnessCharts (g:=3) le_rfl κ) :
    rawEndCenterClosed L₀ E (ttNativePull hg (atiyahCurvatureForm L₃ E₃ c₃)) := by
  obtain ⟨Δ,hΔ,hD⟩ := ttCurvaturePullDifference hg c c₃
  have hAc : rawEndCenterClosed L₀ E (atiyahCurvatureForm L₀ E c) :=
    (bundleEndD_eq_zero_iff_center L₀ E ⟨_,atiyahCurvatureForm_mem_pure L₀ E c⟩).mp (atiyahCurvatureForm_D_zero L₀ E c)
  exact ttCurvatureBoundary_closed hg _ _ (atiyahCurvatureForm_mem_pure L₀ E c)
    (ttNativePull_smoothPure hg _ (atiyahCurvatureForm_mem_pure L₃ E₃ c₃)) hAc Δ hΔ hD

end CurvaturePull
end
end TruthMines.Results.WeakSemiregularityObstruction
