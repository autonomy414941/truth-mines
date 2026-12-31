module

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVProductHomotopy
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVAtiyahComparison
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




section NativeWedgeComparison

variable {g : ℕ} (hg : 3≤g)
local notation "PV" => AbelianCover g
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "X" => ComplexTorus L₀
local notation "E" => ppavWitnessBundle g hg
local notation "Q" => (QuotientAddGroup.mk (s:=(Submodule.toAddSubgroup L₀)))
local notation "A" => ppavCocycle10 hg
local notation "B" => ppavCocycle6 hg
local notation "P" => ttP hg
local notation "d" => bundleEndDolbeaultD L₀ E
local notation "wedge" => rawEndWedge L₀ E
local instance : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
local instance : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0
local instance : ChartedSpace PV X := torusChartedSpace L₀
local instance : IsManifold 𝓘(ℝ,PV) ∞ X := torus_isRealManifold L₀
local instance : T2Space X := (ppavPeriodData g).fiberT2 0
local instance : CompactSpace X := (ppavPeriodData g).fiberCompact 0
local instance : IsManifold 𝓘(ℂ,PV) ∞ X :=
  haveI : IsManifold 𝓘(ℂ,PV) (⊤ : ℕ∞ω) X := torus_isManifold L₀
  IsManifold.of_le le_top
local instance : ContMDiffVectorBundle ∞ (Fin 4→ℂ) E 𝓘(ℂ,PV) :=
  ppavWitnessBundle_isHolomorphic g hg
local instance : VectorBundle ℝ (Fin 4→ℂ) E :=
  nativeVectorBundleRealification (F:=Fin 4→ℂ) (V:=E)
local instance : ContMDiffVectorBundle ∞ (Fin 4→ℂ) E 𝓘(ℝ,PV) :=
  nativeSmoothBundleRealification («E»:=PV) (F:=Fin 4→ℂ) (V:=E)


private theorem ttEntry_D_center {p q : ℕ} (η : BundleEndPureForm L₀ E p q)
    (x : X) (a b : Fin 4) :
    entryAlt L₀ E x a b (d p q η) (Quotient.out x)=
      chartDbar (entryAlt L₀ E x a b η.val) (Quotient.out x) := by
  ext v
  rw [←bundleEndD_entry_center L₀ E η x a b v]
  change trivEntryLM L₀ E x (Q (Quotient.out x)) a b (d p q η (Q (Quotient.out x)) v)=_
  rw [show Q (Quotient.out x)=x from Quotient.out_eq x]

private theorem ttNativeRaw_ext {k : ℕ} (η ξ : RawEndForm L₀ E k)
    (h : ∀ x : X, ∀ a b, entryAlt L₀ E x a b η (Quotient.out x)=
      entryAlt L₀ E x a b ξ (Quotient.out x)) : η=ξ := by
  funext x
  apply AlternatingMap.ext
  intro v
  apply nativeEndMatrix_injective L₀ E (mem_baseSet_trivializationAt _ _ x)
  ext a b
  have he := congrArg (fun F : Alt k PV=>F v) (h x a b)
  change trivEntryLM L₀ E x (Q (Quotient.out x)) a b (η (Q (Quotient.out x)) v)=
    trivEntryLM L₀ E x (Q (Quotient.out x)) a b (ξ (Q (Quotient.out x)) v) at he
  rw [show Q (Quotient.out x)=x from Quotient.out_eq x] at he
  exact he

private def ttNativeProduct01 (η : BundleEndPureForm L₀ E 0 0)
    (ξ : BundleEndPureForm L₀ E 0 1) : BundleEndPureForm L₀ E 0 1 :=
  ⟨wedge η.val ξ.val,rawEndWedge_smoothPure L₀ E (k:=0) (l:=1) (p:=0) (r:=0) η.property ξ.property⟩

private def ttNativeProduct10 (η : BundleEndPureForm L₀ E 0 1)
    (ξ : BundleEndPureForm L₀ E 0 0) : BundleEndPureForm L₀ E 0 1 :=
  ⟨wedge η.val ξ.val,rawEndWedge_smoothPure L₀ E (k:=1) (l:=0) (p:=0) (r:=0) η.property ξ.property⟩

private theorem ttNativeProduct01_D (η : BundleEndPureForm L₀ E 0 0)
    (ξ : BundleEndPureForm L₀ E 0 1) (hξ : d 0 1 ξ=0) :
    d 0 1 (ttNativeProduct01 hg η ξ)=wedge (d 0 0 η) ξ.val := by
  apply ttNativeRaw_ext hg
  intro x a b
  let S := Q ⁻¹' (trivializationAt (Fin 4→ℂ) E x).baseSet
  have hS : IsOpen S := (trivializationAt (Fin 4→ℂ) E x).open_baseSet.preimage QuotientAddGroup.continuous_mk
  have hy : Quotient.out x ∈ S := by
    change Q (Quotient.out x) ∈ (trivializationAt (Fin 4→ℂ) E x).baseSet
    rw [show Q (Quotient.out x)=x from Quotient.out_eq x]
    exact mem_baseSet_trivializationAt _ _ _
  have hcl := (bundleEndD_eq_zero_iff_center L₀ E ξ).mp hξ
  rw [ttEntry_D_center]
  change chartDbar (entryAlt L₀ E x a b (wedge η.val ξ.val)) (Quotient.out x)=_
  have he : entryAlt L₀ E x a b (wedge η.val ξ.val)=ᶠ[𝓝 (Quotient.out x)]
      (fun y=>∑ j : Fin 4,wedgeCovector (entryAlt L₀ E x a j η.val y)
        (entryAlt L₀ E x j b ξ.val y)) := by
    filter_upwards [hS.mem_nhds hy] with y hy
    exact entryAlt_rawEndWedge L₀ E x a b η.val ξ.val y hy
  rw [chartDbar_congr he,chartDbar_finset_sum]
  · rw [entryAlt_rawEndWedge L₀ E x a b _ _ _ hy]
    apply Finset.sum_congr rfl
    intro j _
    rw [chartDbar_wedge _ _ hS hy (by decide) (by decide) (η.property.1 x a j) (ξ.property.1 x j b)
      (entryAlt_rawWeight L₀ E η.property x a j) (entryAlt_rawWeight L₀ E ξ.property x j b),
      ←ttEntry_D_center hg η x a j,hcl x j b]
    have hz : wedgeCovector (entryAlt L₀ E x a j η.val (Quotient.out x)) (0 : Alt 2 PV)=0 := by
      change wedgeCovectorBilinear («E»:=PV) 0 2 _ 0=0
      rw [map_zero]
    rw [hz]
    ext v
    simp [altDomCongr]
    change _ + (0:ℂ) = _
    rw [add_zero]
    rfl
  · intro j _
    exact ((contDiff_wedgeCovector 0 1).comp_contDiffOn
      ((η.property.1 x a j).prodMk (ξ.property.1 x j b))).contDiffAt (hS.mem_nhds hy)
      |>.differentiableAt (by simp)

private theorem ttNativeProduct10_D (η : BundleEndPureForm L₀ E 0 1)
    (ξ : BundleEndPureForm L₀ E 0 0) (hη : d 0 1 η=0) :
    d 0 1 (ttNativeProduct10 hg η ξ)=-wedge η.val (d 0 0 ξ) := by
  apply ttNativeRaw_ext hg
  intro x a b
  let S := Q ⁻¹' (trivializationAt (Fin 4→ℂ) E x).baseSet
  have hS : IsOpen S := (trivializationAt (Fin 4→ℂ) E x).open_baseSet.preimage QuotientAddGroup.continuous_mk
  have hy : Quotient.out x ∈ S := by
    change Q (Quotient.out x) ∈ (trivializationAt (Fin 4→ℂ) E x).baseSet
    rw [show Q (Quotient.out x)=x from Quotient.out_eq x]
    exact mem_baseSet_trivializationAt _ _ _
  have hcl := (bundleEndD_eq_zero_iff_center L₀ E η).mp hη
  rw [ttEntry_D_center]
  change chartDbar (entryAlt L₀ E x a b (wedge η.val ξ.val)) (Quotient.out x)=_
  have he : entryAlt L₀ E x a b (wedge η.val ξ.val)=ᶠ[𝓝 (Quotient.out x)]
      (fun y=>∑ j : Fin 4,wedgeCovector (entryAlt L₀ E x a j η.val y)
        (entryAlt L₀ E x j b ξ.val y)) := by
    filter_upwards [hS.mem_nhds hy] with y hy
    exact entryAlt_rawEndWedge L₀ E x a b η.val ξ.val y hy
  rw [chartDbar_congr he,chartDbar_finset_sum]
  · have hn : entryAlt L₀ E x a b (-wedge η.val (d 0 0 ξ)) (Quotient.out x)=
      -entryAlt L₀ E x a b (wedge η.val (d 0 0 ξ)) (Quotient.out x) := by
      ext v
      change trivEntryLM L₀ E x (Q (Quotient.out x)) a b (-wedge η.val (d 0 0 ξ) (Q (Quotient.out x)) v)=_
      rw [map_neg]
      rfl
    rw [hn,entryAlt_rawEndWedge L₀ E x a b _ _ _ hy,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [chartDbar_wedge _ _ hS hy (by decide) (by decide) (η.property.1 x a j) (ξ.property.1 x j b)
      (entryAlt_rawWeight L₀ E η.property x a j) (entryAlt_rawWeight L₀ E ξ.property x j b),
      ←ttEntry_D_center hg ξ x j b,hcl x a j]
    have hz : wedgeCovector (0 : Alt 2 PV) (entryAlt L₀ E x j b ξ.val (Quotient.out x))=0 := by
      change wedgeCovectorBilinear («E»:=PV) 2 0 0 _=0
      rw [map_zero]
      rfl
    rw [hz]
    ext v
    simp [altDomCongr]
    change (0:ℂ)+(-_)=-_
    rw [zero_add]
    rfl
  · intro j _
    exact ((contDiff_wedgeCovector 1 0).comp_contDiffOn
      ((η.property.1 x a j).prodMk (ξ.property.1 x j b))).contDiffAt (hS.mem_nhds hy)
      |>.differentiableAt (by simp)

private def ttProjectedAtNative (u : PV) : BundleEndPureForm L₀ E 0 1 :=
  ttDescendPure hg (ttRetract hg 0 (ttAtTotal hg u)) (ttRetract_G_zero hg 0 (ttAtTotal hg u))

private theorem ttProjectedAtNative_closed (u : PV) : d 0 1 (ttProjectedAtNative hg u)=0 := by
  unfold ttProjectedAtNative
  rw [ttDescendPure_D hg _ _ (ttRetract_P_right hg 0 (ttAtTotal hg u))]
  have h := ttRetract_chain hg 0 (ttAtTotal hg u)
  rw [ttAtTotal_closed,map_zero] at h
  rw [←h]
  exact ttDescend_zero_raw hg 2

private def ttActualAtNative {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : d4WitnessCharts hg ι) (u : PV) : BundleEndPureForm L₀ E 0 1 :=
  ⟨rawEndHoloInterior L₀ E u (atiyahCurvatureForm L₀ E c),
    ((mem_closedRaw_iff L₀ E (p:=0) (q:=1) _).1 (atiyahInterior_mem_closedRaw L₀ E c u)).1⟩

private theorem ttActualAtNative_closed {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : d4WitnessCharts hg ι) (u : PV) : d 0 1 (ttActualAtNative hg c u)=0 :=
  (bundleEndD_eq_zero_iff_center L₀ E _).mpr
    ((mem_closedRaw_iff L₀ E (p:=0) (q:=1) _).1 (atiyahInterior_mem_closedRaw L₀ E c u)).2

private theorem ttProjectedAtNative_val (u : PV) :
    (ttProjectedAtNative hg u).val=ttDescend hg (ttRetract hg 0 (ttAtTotal hg u)).val := by
  unfold ttProjectedAtNative
  exact ttDescendPure_val hg _ _

private theorem ttWedge_change_exact (α β a b : BundleEndPureForm L₀ E 0 1)
    (dx dy : BundleEndPureForm L₀ E 0 0) (hβ : d 0 1 β=0) (ha : d 0 1 a=0)
    (hu : α.val=a.val+d 0 0 dx) (hv : β.val=b.val+d 0 0 dy) :
    ∃ φ : BundleEndPureForm L₀ E 0 1,wedge α.val β.val-wedge a.val b.val=d 0 1 φ := by
  refine ⟨ttNativeProduct01 hg dx β-ttNativeProduct10 hg a dy,?_⟩
  rw [map_sub,ttNativeProduct01_D hg dx β hβ,ttNativeProduct10_D hg a dy ha]
  rw [hu,hv]
  simp only [map_add,LinearMap.add_apply]
  abel

private def ttAtDiffNative {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : d4WitnessCharts hg ι) (u : PV) : BundleEndPureForm L₀ E 0 0 :=
  (-ttν) • ttConnDiffNative hg c u

private theorem ttActualAtNative_compare {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : d4WitnessCharts hg ι) (u : PV) :
    (ttActualAtNative hg c u).val=(ttProjectedAtNative hg u).val+d 0 0 (ttAtDiffNative hg c u) := by
  rw [ttProjectedAtNative_val,ttAtDiffNative,map_smul]
  exact ttNativeAtiyah_compare hg c u

/-- Changing arbitrary weighted charts changes the native product by a
true Dolbeault boundary, through the explicit connection difference. -/
private theorem ttNativeAtWedge_change {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : d4WitnessCharts hg ι) (u v : PV) :
    ∃ φ : BundleEndPureForm L₀ E 0 1,
      wedge (ttActualAtNative hg c u).val (ttActualAtNative hg c v).val -
      wedge (ttProjectedAtNative hg u).val (ttProjectedAtNative hg v).val=d 0 1 φ :=
  ttWedge_change_exact hg _ _ _ _ _ _ (ttActualAtNative_closed hg c v) (ttProjectedAtNative_closed hg u)
    (ttActualAtNative_compare hg c u) (ttActualAtNative_compare hg c v)

end NativeWedgeComparison

end
end TruthMines.Results.WeakSemiregularityObstruction
