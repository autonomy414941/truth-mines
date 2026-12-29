module
public import WCCResearch.TailProjection
public import WCCResearch.TrialsByEnd

/-!
# Testing genericity on the actual leading-tail classes

Local lifting of prescribed exact exteriors is an explicit geometric input.
The statements for arbitrary reference domains separate the Baire property
of the relation from the category calculation. The sufficient test using
countably many reference rules needs no such additional input.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open Set Bundle Filter Topology
open scoped Topology Manifold ContDiff BoundedContinuousFunction
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.WeakCosmicCensorship

namespace Weighted

open TopologicalSpace Slices

variable {U : Set Data}

/-- Every sufficiently close leading class can be reached in a prescribed
neighborhood, with any one of its exact exteriors. -/
def ExactLift (U : Set Data) : Prop :=
  ∀ a : U, ∀ V : Set U, IsOpen V → a ∈ V →
    ∀ᶠ y in 𝓝 (classMap U a), ∀ b : U, classMap U b = y →
      ∃ c ∈ V, SameEnd c.val b.val

theorem classMap_open (glue : ExactLift U) : IsOpenMap (classMap U) := by
  intro V hv
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨a,ha,rfl⟩
  filter_upwards [glue a V hv ha] with y hy
  obtain ⟨b,rfl⟩ := classMap_surjective U y
  obtain ⟨c,hc,hcb⟩ := hy b rfl
  exact ⟨c,hc,classMap_eq.mpr (sameEnd_sameTail hcb)⟩

abbrev ClassData (U : Set Data) (y : TailRange U) := Fiber (classMap U) y

theorem dense_sameEnd_in_class (glue : ExactLift U) (y : TailRange U)
    (b : ClassData U y) :
    Dense {a : ClassData U y | SameEnd a.val.val b.val.val} := by
  apply dense_iff_inter_open.mpr
  intro V hv hn
  obtain ⟨W,hw,rfl⟩ := isOpen_induced_iff.mp hv
  obtain ⟨a,ha⟩ := hn
  have hy := (glue a.val W hw ha).self_of_nhds
  obtain ⟨c,hc,hcb⟩ := hy b.val (b.property.trans a.property.symm)
  have hyc : classMap U c = y :=
    (classMap_eq.mpr (sameEnd_sameTail hcb)).trans b.property
  exact ⟨⟨c,hyc⟩,hc,hcb⟩

theorem tailRange_baire (hu : IsOpen U) (glue : ExactLift U) :
    BaireSpace (TailRange U) := by
  let _ := hu.baireSpace
  exact (IsOpenQuotientMap.mk (classMap_surjective U)
    (continuous_classMap U) (classMap_open glue)).baireSpace

theorem residual_iff_patch (hu : IsOpen U) (hd : Dense U) (S : Set Data) :
    S ∈ residual Data ↔ (Subtype.val : U → Data) ⁻¹' S ∈ residual U := by
  constructor
  · intro hs
    exact tendsto_residual_of_isOpenMap continuous_subtype_val
      hu.isOpenEmbedding_subtypeVal.isOpenMap hs
  · intro h
    let T := ((Subtype.val : U → Data) ⁻¹' S)ᶜ
    have ht : IsMeagre T := by
      unfold IsMeagre T
      rwa [compl_compl]
    have h' : (Subtype.val '' T)ᶜ ∈ residual Data := ht.image_val
    filter_upwards [residual_of_dense_open hu hd,h'] with x hx hx'
    by_contra hxs
    exact hx' ⟨⟨x,hx⟩,hxs,rfl⟩

theorem residual_iff_classes (hu : IsOpen U) (hd : Dense U) (glue : ExactLift U)
    {S : Set Data} (hS : BaireMeasurableSet ((Subtype.val : U → Data) ⁻¹' S)) :
    S ∈ residual Data ↔
      ∀ᶠ y in residual (TailRange U), {a : ClassData U y | a.val.val ∈ S} ∈
        residual (ClassData U y) := by
  let _ := tailRange_baire hu glue
  have hf (y : TailRange U) : SeparableSpace (ClassData U y) := by
    let _ := classMap_fiber_second y
    infer_instance
  have hb (y : TailRange U) : BaireSpace (ClassData U y) := by
    let _ := classMap_fiber_polish hu.isGδ y
    infer_instance
  exact (residual_iff_patch hu hd S).trans
    (residual_iff_fibers (continuous_classMap U) (classMap_open glue) hf hb hS)

theorem claim_iff_classes (hu : IsOpen U) (hd : Dense U) (glue : ExactLift U)
    (hS : BaireMeasurableSet {a : U | censored a.val}) :
    Claim.weakCosmicCensorship ↔
     ∀ᶠ y in residual (TailRange U), {a : ClassData U y | censored a.val.val} ∈
       residual (ClassData U y) :=
  claim_iff_residual.trans (residual_iff_classes hu hd glue hS)


open OpenTests

theorem success_baire (R : References) : BaireMeasurableSet (success (stableTrial R)) := by
  rw [show success (stableTrial R) = ⋃ i : ℕ, ⋂ n : ℕ, stableTrial R i n by
    ext x
    simp [success]]
  exact BaireMeasurableSet.iUnion fun i =>
    BaireMeasurableSet.iInter fun n => (stableTrial_open R i n).baireMeasurableSet

/-- For the sufficient menu version there is no Baire measurability premise
about the full censorship assertion. The finite tests use ambient interiors. -/
theorem claim_of_menu_on_classes (hu : IsOpen U) (hd : Dense U) (glue : ExactLift U)
    (R : References)
    (h : ∀ᶠ y in residual (TailRange U),
      Dense (covered (fun i n => {a : ClassData U y | a.val.val ∈ stableTrial R i n}))) :
    Claim.weakCosmicCensorship := by
  apply claim_iff_residual.mpr
  refine mem_of_superset ?_ (success_censored R)
  apply (residual_iff_classes hu hd glue
    (BaireMeasurableSet.preimage continuous_subtype_val
      hu.isOpenEmbedding_subtypeVal.isOpenMap (success_baire R))).mpr
  filter_upwards [h] with y hy
  apply residual_success _ _ hy
  intro i n
  exact ((stableTrial_open R i n).preimage continuous_subtype_val).preimage
    continuous_subtype_val

end Weighted
end TruthMines.Results.WeakCosmicCensorship
