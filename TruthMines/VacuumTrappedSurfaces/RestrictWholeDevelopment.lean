module

public import TruthMines.VacuumTrappedSurfaces.WholeInitialForms
public import TruthMines.Core.Geometry.Lorentzian.OpenMetricRestriction

/-!
# Restricting a whole vacuum development without changing either initial form

The inclusion of nested product neighborhoods preserves the actual time
velocity. Every marked isometry to the initially solved patches remains an
isometry after restriction, so the same intrinsic first and second forms are
retained.
-/
@[expose] public section
noncomputable section
open Set Filter Bundle
open scoped Topology ContDiff Manifold
open scoped TruthMines.VacuumTrappedSurfaces.ProductSpacetime
open TruthMines.BlackHoleUniqueness TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.VacuumTrappedSurfaces.ProductSpacetime TruthMines.VacuumTrappedSurfaces.IsometryGerm
namespace TruthMines.VacuumTrappedSurfaces.GlobalExistence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
  {h : PseudoRiemannianMetric I₃ S}
  {k : (s : S) → TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ}

theorem inclusion_time_vector {U V : TopologicalSpace.Opens (ℝ × S)} (sub : U ≤ V) (ne : Nonempty U) (q : U) :
    mfderiv I₄ I₄ (OpenRestriction.inclusionMap sub ne : U → V) q (timeVectorOn U q) =
      timeVectorOn V (OpenRestriction.inclusionMap sub ne q) := by
  let e := OpenRestriction.inclusionMap sub ne
  apply (inclusion_invertible (e q)).injective
  rw [push_timeVectorOn]
  rw [←mfderiv_comp_apply (g := (Subtype.val : V → ℝ × S)) (f := (e : U → V)) q
    ((contMDiff_subtype_val (I := I₄) (U := V) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp))
    ((OpenRestriction.inclusionMap_smooth sub ne).contMDiffAt.mdifferentiableAt (by simp))]
  exact push_timeVectorOn U q

theorem sectionNonempty [Nonempty S] {U : TopologicalSpace.Opens (ℝ × S)} (full : ∀ s : S, ((0:ℝ),s) ∈ U) :
    Nonempty U := ⟨⟨((0:ℝ),Classical.choice (inferInstance : Nonempty S)),full _⟩⟩

/-- Shrinking to any prescribed open product neighborhood of the full
zero section. The metric is the exact pullback under the ordinary inclusion. -/
def WholeVacuumNeighborhood.cut [Nonempty S] (Z : WholeVacuumNeighborhood h k)
    (U : TopologicalSpace.Opens (ℝ × S)) (sub : U ≤ Z.N) (full : ∀ s : S, ((0:ℝ),s) ∈ U) :
    WholeVacuumNeighborhood h k where
  patch := Z.patch
  gauge := Z.gauge
  N := U
  full := full
  metric := OpenRestriction.metric Z.metric sub (sectionNonempty full)
  vacuum := by
    let ne := sectionNonempty full
    let e := OpenRestriction.inclusionMap sub ne
    let G := OpenRestriction.metric Z.metric sub ne
    apply (isVacuum_iff_chartAt_ricci G).mpr
    intro q i j
    exact chartAt_ricci_zero_of_vacuum_isometry G Z.metric e (OpenRestriction.isometry Z.metric sub ne)
      Z.vacuum (OpenRestriction.inclusionMap_source sub ne ▸ mem_univ q) i j
  compare := by
    intro s i orig
    let P := Z.patch i
    let A := Z.gauge i
    let nb := sectionNonempty full
    let j := OpenRestriction.inclusionMap sub nb
    let G := OpenRestriction.metric Z.metric sub nb
    let x : U := ⟨((0:ℝ),s),full s⟩
    let ne : Nonempty U := ⟨x⟩
    let no : Nonempty Z.N := ⟨Z.zero s⟩
    obtain ⟨W,op,point,iso⟩ := Z.compare s i orig
    let E := P.solvedMap A no W op
    let V := (j : U → Z.N) ⁻¹' W
    have ov : IsOpen V := op.preimage ((OpenRestriction.inclusionMap_smooth sub nb (E := Vec4)).continuous)
    let F := P.solvedMap A ne V ov
    have inSrc {z : U} (hz : z ∈ F.source) : j z ∈ E.source := by
      refine ⟨?_,hz.2⟩
      simpa only [OpenPartialHomeomorph.subtypeRestr_source,mem_preimage,j,OpenRestriction.inclusionMap_val] using
        P.solved_original_source A hz
    have fwd := AtlasChart.subtypeRestr_smooth ne (P.normalMap A)
      (fun z hz => (P.normalMap_smooth A hz).contMDiffWithinAt)
    have inv := AtlasChart.subtypeRestr_inverse_smooth ne (P.normalMap A)
      (fun z hz => (P.normalMap_inverse_smooth A hz).contMDiffWithinAt)
    have xF : x ∈ F.source := by
      refine ⟨?_,point.2⟩
      simpa only [OpenPartialHomeomorph.subtypeRestr_source,mem_preimage] using
        (show x.val ∈ (P.normalMap A).source from orig.1)
    refine ⟨V,ov,xF,fwd.mono inter_subset_left,inv.mono inter_subset_left,?_⟩
    intro z hz v w
    have jz : z ∈ j.source := OpenRestriction.inclusionMap_source sub nb ▸ mem_univ _
    have old := iso.2.2 (j z) (inSrc hz) (mfderiv I₄ I₄ (j : U → Z.N) z v) (mfderiv I₄ I₄ j z w)
    have restricted := (OpenRestriction.isometry Z.metric sub nb).2.2 z jz v w
    have df : MDifferentiableAt I₄ I₄ (E : Z.N → P.U) (j z) :=
      (iso.1.contMDiffAt (E.open_source.mem_nhds (inSrc hz))).mdifferentiableAt (by simp)
    have dj := (OpenRestriction.inclusionMap_smooth sub nb (E := Vec4)).contMDiffAt.mdifferentiableAt (x := z) (by simp)
    have eq (b : TangentSpace I₄ z) : mfderiv I₄ I₄ (F : U → P.U) z b =
        mfderiv I₄ I₄ (E : Z.N → P.U) (j z) (mfderiv I₄ I₄ j z b) := mfderiv_comp_apply z df dj b
    change P.metric.form (F z) (mfderiv I₄ I₄ F z v) (mfderiv I₄ I₄ F z w) = _
    rw [eq v,eq w]
    exact old.trans restricted

end TruthMines.VacuumTrappedSurfaces.GlobalExistence
