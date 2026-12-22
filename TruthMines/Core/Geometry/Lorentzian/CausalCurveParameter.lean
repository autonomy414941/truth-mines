module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Algebra.Module.LocallyConvex
/-!
# Endpoint-free curves on a maximal connected visit to an open region

A purely topological parameter lemma used to pass from local Cauchy
diamonds to their union, with the full relative two-sided endpoint rule.
-/
@[expose] public section
open Set Filter
open scoped Topology
namespace TruthMines.Core.Geometry.Lorentzian.CausalCurve
noncomputable section
set_option autoImplicit false

variable {α X : Type*} [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]
  [DenselyOrdered α] [NoMaxOrder α] [LocallyConnectedSpace α] [TopologicalSpace X] [T2Space X]

/-- A future-endpoint-free curve on an interval remains future-endpoint-free
inside a smaller open region on every maximal connected visit. Finite exit
parameters in the original interval cannot acquire an endpoint inside the
smaller region. All intervals may be unbounded. -/
theorem no_endpoint_atTop_component
    {J : Set α} (oj : IsOpen J) (ord : OrdConnected J)
    {f : α → X} (cf : ContinuousOn f J) {U V : Set X} (ov : IsOpen V) (vu : V ⊆ U)
    (endfree : ∀ y ∈ U, ¬ Tendsto (fun t : J => f t.1) atTop (𝓝 y))
    {s : α} (hs : s ∈ J ∩ f ⁻¹' V) :
    ∀ y ∈ V, ¬ Tendsto (fun t : connectedComponentIn (J ∩ f ⁻¹' V) s => f t.1) atTop (𝓝 y) := by
  classical
  let A := J ∩ f ⁻¹' V
  let C := connectedComponentIn A s
  have oa : IsOpen A := cf.isOpen_inter_preimage oj ov
  have oc : IsOpen C := oa.connectedComponentIn
  have ne : s ∈ C := mem_connectedComponentIn hs
  have into : C ⊆ A := connectedComponentIn_subset A s
  have ci : OrdConnected C := isPreconnected_connectedComponentIn.ordConnected
  have sub : C ⊆ J := fun t ht => (into ht).1
  let : Nonempty C := ⟨⟨s,ne⟩⟩
  let : Nonempty J := ⟨⟨s,hs.1⟩⟩
  intro y hy endC
  by_cases cofinal : ∀ j ∈ J, ∃ t ∈ C, j ≤ t
  · apply endfree y (vu hy)
    intro D hD
    obtain ⟨a, ha⟩ := eventually_atTop.1 (endC hD)
    apply eventually_atTop.2
    refine ⟨⟨a.1,sub a.2⟩,?_⟩
    intro j hj
    obtain ⟨b,bc,jb⟩ := cofinal j.1 j.2
    have jc : j.1 ∈ C := ci.out a.2 bc ⟨hj,jb⟩
    exact ha ⟨j.1,jc⟩ hj
  · push Not at cofinal
    obtain ⟨j,hj,upper⟩ := cofinal
    have bdd : BddAbove C := ⟨j, fun t ht => (upper t ht).le⟩
    let b := sSup C
    have sb : s ≤ b := le_csSup bdd ne
    have bj : b ≤ j := csSup_le ⟨s,ne⟩ (fun t ht => (upper t ht).le)
    have bJ : b ∈ J := ord.out hs.1 hj ⟨sb,bj⟩
    have bt : Tendsto (fun t : C => t.1) atTop (𝓝 b) :=
      SupConvergenceClass.tendsto_coe_atTop_isLUB _ _ (isLUB_csSup ⟨s,ne⟩ bdd)
    have bt' : Tendsto (fun t : C => t.1) atTop (𝓝[J] b) :=
      tendsto_nhdsWithin_iff.2 ⟨bt, .of_forall fun t => sub t.2⟩
    have eq : f b = y := tendsto_nhds_unique ((cf b bJ).tendsto.comp bt') endC
    have ba : b ∈ A := ⟨bJ,show f b ∈ V from eq.symm ▸ hy⟩
    have bc : b ∈ closure C := csSup_mem_closure ⟨s,ne⟩ bdd
    let Q := connectedComponentIn A b
    have bq : b ∈ Q := mem_connectedComponentIn ba
    obtain ⟨z,zq,zc⟩ := mem_closure_iff.1 bc Q oa.connectedComponentIn bq
    have cq : C = Q := (connectedComponentIn_eq zc).trans (connectedComponentIn_eq zq).symm
    have bc' : b ∈ C := cq ▸ bq
    have both : ∀ᶠ x in 𝓝[>] b, x ∈ C ∧ b < x :=
      Filter.Eventually.and ((show ∀ᶠ x in 𝓝[>] b, x ∈ C from mem_nhdsWithin_of_mem_nhds (oc.mem_nhds bc'))) self_mem_nhdsWithin
    obtain ⟨x,hx,bx⟩ := both.exists
    exact bx.not_ge (le_csSup bdd hx)

/-- Both endpoints remain absent on the component. The past end follows by
using the order-dual parameter, not a bounded-time convention. -/
theorem no_endpoints_component
    {J : Set ℝ} (oj : IsOpen J) (ord : OrdConnected J)
    {f : ℝ → X} (cf : ContinuousOn f J) {U V : Set X} (ov : IsOpen V) (vu : V ⊆ U)
    (endfree : ∀ y ∈ U, (¬ Tendsto (fun t : J => f t.1) atBot (𝓝 y)) ∧
      (¬ Tendsto (fun t : J => f t.1) atTop (𝓝 y)))
    {s : ℝ} (hs : s ∈ J ∩ f ⁻¹' V) :
    ∀ y ∈ V,
      (¬ Tendsto (fun t : connectedComponentIn (J ∩ f ⁻¹' V) s => f t.1) atBot (𝓝 y)) ∧
      (¬ Tendsto (fun t : connectedComponentIn (J ∩ f ⁻¹' V) s => f t.1) atTop (𝓝 y)) := by
  let : LocallyConnectedSpace ℝᵒᵈ := (inferInstance : LocallyConnectedSpace ℝ)
  intro y hy
  exact ⟨no_endpoint_atTop_component (α := ℝᵒᵈ) oj ord.dual cf ov vu (fun z hz => (endfree z hz).1) hs y hy,
    no_endpoint_atTop_component oj ord cf ov vu (fun z hz => (endfree z hz).2) hs y hy⟩

end
end TruthMines.Core.Geometry.Lorentzian.CausalCurve
