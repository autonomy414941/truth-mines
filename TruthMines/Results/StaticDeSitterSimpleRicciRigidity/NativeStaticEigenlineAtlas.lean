/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticEigenlineCompactCover
public import Mathlib.Geometry.Manifold.IsManifold.Basic

/-! # Pullback smooth half-space atlas of the actual eigenline cover -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity.StaticEigenlineCover
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
variable (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S)
local notation "C" => StaticEigenlineCover S hgap

def sheet (z : C) : OpenPartialHomeomorph C M :=
  (proj_isLocalHomeomorph S hgap z).choose

theorem sheet_mem_source (z : C) : z∈(sheet S hgap z).source :=
  (proj_isLocalHomeomorph S hgap z).choose_spec.1

theorem sheet_eq_proj (z : C) : (sheet S hgap z : C→M)=proj S hgap :=
  (proj_isLocalHomeomorph S hgap z).choose_spec.2.symm

def coverChart (z : C) : OpenPartialHomeomorph C HalfSpace3 :=
  (sheet S hgap z).trans (chartAt HalfSpace3 (proj S hgap z))

theorem coverChart_mem_source (z : C) : z∈(coverChart S hgap z).source := by
  change z∈(sheet S hgap z).source ∧ sheet S hgap z z∈(chartAt HalfSpace3 (proj S hgap z)).source
  refine ⟨sheet_mem_source S hgap z,?_⟩
  rw [sheet_eq_proj]
  exact mem_chart_source _ _

instance chartedSpace : ChartedSpace HalfSpace3 C where
  atlas := Set.range (coverChart S hgap)
  chartAt := coverChart S hgap
  mem_chart_source := coverChart_mem_source S hgap
  chart_mem_atlas := fun z=>⟨z,rfl⟩

theorem coverChart_apply (z y : C) :
    coverChart S hgap z y = chartAt HalfSpace3 (proj S hgap z) (proj S hgap y) := by
  change chartAt HalfSpace3 (proj S hgap z) (sheet S hgap z y)=_
  rw [sheet_eq_proj]

theorem coverChart_symm_proj (z : C) {y : HalfSpace3} (hy : y∈(coverChart S hgap z).target) :
    proj S hgap ((coverChart S hgap z).symm y) =
      (chartAt HalfSpace3 (proj S hgap z)).symm y := by
  change y∈(chartAt HalfSpace3 (proj S hgap z)).target ∧
    (chartAt HalfSpace3 (proj S hgap z)).symm y ∈ (sheet S hgap z).target at hy
  calc
    _ = sheet S hgap z ((coverChart S hgap z).symm y) :=
      congrFun (sheet_eq_proj S hgap z).symm _
    _ = _ := (sheet S hgap z).right_inv hy.2

theorem coverChart_proj_mem_source (z y : C) (hy : y∈(coverChart S hgap z).source) :
    proj S hgap y∈(chartAt HalfSpace3 (proj S hgap z)).source := by
  change y∈(sheet S hgap z).source ∧ sheet S hgap z y∈(chartAt HalfSpace3 (proj S hgap z)).source at hy
  simpa only [sheet_eq_proj S hgap z] using hy.2

/-- The cover atlas has the base's true smooth chart transitions, simply
restricted to intersections of the chosen local sheets. -/
instance isManifold : IsManifold I3 ∞ C := by
  apply isManifold_of_contDiffOn
  intro f g hf hg
  change f∈Set.range (coverChart S hgap) at hf
  change g∈Set.range (coverChart S hgap) at hg
  obtain ⟨z,rfl⟩ := hf
  obtain ⟨w,rfl⟩ := hg
  let a := chartAt HalfSpace3 (proj S hgap z)
  let b := chartAt HalfSpace3 (proj S hgap w)
  have hbase := ((contDiffGroupoid ∞ I3).compatible
    (chart_mem_atlas HalfSpace3 (proj S hgap z)) (chart_mem_atlas HalfSpace3 (proj S hgap w))).1
  let D := I3.symm ⁻¹' ((coverChart S hgap z).symm.trans (coverChart S hgap w)).source ∩ range I3
  have hsub : D ⊆ I3.symm ⁻¹' (a.symm.trans b).source ∩ range I3 := by
    intro x hx
    refine ⟨?_,hx.2⟩
    have hm : I3.symm x∈(coverChart S hgap z).target ∧
        (coverChart S hgap z).symm (I3.symm x)∈(coverChart S hgap w).source := hx.1
    have ha : I3.symm x∈a.target := hm.1.1
    have hb := coverChart_proj_mem_source S hgap w _ hm.2
    rw [coverChart_symm_proj S hgap z hm.1] at hb
    exact ⟨ha,hb⟩
  apply (hbase.mono hsub).congr
  intro x hx
  have hm : I3.symm x∈(coverChart S hgap z).target ∧
      (coverChart S hgap z).symm (I3.symm x)∈(coverChart S hgap w).source := hx.1
  change I3 (coverChart S hgap w ((coverChart S hgap z).symm (I3.symm x))) =
    I3 (b (a.symm (I3.symm x)))
  rw [coverChart_apply,coverChart_symm_proj S hgap z hm.1]

theorem cover_boundary_eq :
    I3.boundary C = proj S hgap ⁻¹' I3.boundary M := by
  ext z
  change extChartAt I3 z z ∈ frontier (range I3) ↔
    extChartAt I3 (proj S hgap z) (proj S hgap z)∈frontier (range I3)
  change I3 (coverChart S hgap z z)∈_ ↔ _
  rw [coverChart_apply]
  rfl

theorem cover_interior_eq :
    I3.interior C = proj S hgap ⁻¹' I3.interior M := by
  ext z
  change extChartAt I3 z z∈interior (range I3) ↔
    extChartAt I3 (proj S hgap z) (proj S hgap z)∈interior (range I3)
  change I3 (coverChart S hgap z z)∈_ ↔ _
  rw [coverChart_apply]
  rfl

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity.StaticEigenlineCover
