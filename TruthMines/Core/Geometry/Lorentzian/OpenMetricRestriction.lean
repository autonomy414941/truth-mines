module

public import TruthMines.Core.Geometry.Lorentzian.MetricDescent
public import TruthMines.Core.Geometry.Lorentzian.OpenChartRestriction

/-!
# Restricting a Lorentzian metric to a smaller open submanifold

The two open sets are subtypes of the same ambient manifold, so the smaller
space remains an actual open subset and not a nested existential subtype.
Their inclusion is an isometry onto precisely the smaller region.
-/
@[expose] public section
noncomputable section
open Set Filter Bundle
open scoped Topology ContDiff Manifold
namespace TruthMines.Core.Geometry.Lorentzian.OpenRestriction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {U V : TopologicalSpace.Opens M}
local notation "I₀" => 𝓘(ℝ,E)

def inclusionMap (sub : U ≤ V) (ne : Nonempty U) : OpenPartialHomeomorph U V :=
  letI : Nonempty U := ne
  (Topology.IsOpenEmbedding.inclusion sub (U.isOpen.preimage continuous_subtype_val)).toOpenPartialHomeomorph
    (Set.inclusion sub)

theorem inclusionMap_val (sub : U ≤ V) (ne : Nonempty U) (q : U) : (inclusionMap sub ne q).val = q.val := rfl

theorem inclusionMap_source (sub : U ≤ V) (ne : Nonempty U) : (inclusionMap sub ne).source = univ := rfl

theorem inclusionMap_mem_target (sub : U ≤ V) (ne : Nonempty U) (q : V) :
    q ∈ (inclusionMap sub ne).target ↔ q.val ∈ U := by
  let e := inclusionMap sub ne
  constructor
  · intro hq
    have val : (e.symm q).val = q.val := congrArg Subtype.val (e.right_inv hq)
    exact val ▸ (e.symm q).prop
  · intro hq
    let z : U := ⟨q.val,hq⟩
    have sz : z ∈ e.source := inclusionMap_source sub ne ▸ mem_univ _
    have eq : e z = q := Subtype.ext rfl
    exact eq ▸ e.map_source sz

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I₀ ∞ M] in
theorem inclusionMap_smooth (sub : U ≤ V) (ne : Nonempty U) :
    ContMDiff I₀ I₀ ∞ (inclusionMap sub ne : U → V) := contMDiff_inclusion sub

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I₀ ∞ M] in
theorem inclusionMap_inverse_smooth (sub : U ≤ V) (ne : Nonempty U) :
    ContMDiffOn I₀ I₀ ∞ ((inclusionMap sub ne).symm : V → U) (inclusionMap sub ne).target := by
  let e := inclusionMap sub ne
  intro y hy
  have rep : (Subtype.val : U → M) ∘ (e.symm : V → U) =ᶠ[𝓝 y] (Subtype.val : V → M) := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact congrArg Subtype.val (e.right_inv hz)
  exact ((ContMDiffAt.subtypeVal_comp_iff U e.symm y).mp
    ((contMDiff_subtype_val (I := I₀) (U := V) (n := ∞)).contMDiffAt.congr_of_eventuallyEq rep)).contMDiffWithinAt

theorem exists_restriction (G : LorentzianMetric I₀ V) (sub : U ≤ V) (ne : Nonempty U) :
    ∃ G' : LorentzianMetric I₀ U, ∀ q, G'.form q = AtlasChart.pullbackBilinear
      (E := E) (F := E) G.form (inclusionMap sub ne : U → V) q := by
  apply AtlasChart.metric_of_germ_pullbacks (fun _ : Unit => ↥V) (fun _ => G)
  intro q
  exact ⟨(),(inclusionMap sub ne : U → V),AtlasChart.localDiffeomorph_of_smooth_inverse _
    (inclusionMap_smooth sub ne).contMDiffOn (inclusionMap_inverse_smooth sub ne)
    (inclusionMap_source sub ne ▸ mem_univ q),.of_forall fun _ => rfl⟩

def metric (G : LorentzianMetric I₀ V) (sub : U ≤ V) (ne : Nonempty U) : LorentzianMetric I₀ U :=
  (exists_restriction G sub ne).choose

theorem form (G : LorentzianMetric I₀ V) (sub : U ≤ V) (ne : Nonempty U) (q : U) :
    (metric G sub ne).form q = AtlasChart.pullbackBilinear (E := E) (F := E) G.form
      (inclusionMap sub ne : U → V) q := (exists_restriction G sub ne).choose_spec q

theorem isometry (G : LorentzianMetric I₀ V) (sub : U ≤ V) (ne : Nonempty U) :
    (metric G sub ne).IsLocalIsometry G (inclusionMap sub ne) := by
  refine ⟨(inclusionMap_smooth sub ne).contMDiffOn,inclusionMap_inverse_smooth sub ne,?_⟩
  intro q _ v w
  exact (congrArg (fun B : TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ => B v w) (form G sub ne q)).symm

end TruthMines.Core.Geometry.Lorentzian.OpenRestriction
