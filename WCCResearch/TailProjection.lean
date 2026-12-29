module
public import WCCResearch.TailClass
public import Mathlib.Analysis.Normed.Group.Quotient
public import WCCResearch.FiberCategory

/-!
# The canonical leading-tail map on marked vacuum constraint data

At each derivative order take the two genuine weighted bounded fields modulo
the closed additive subgroup of fields vanishing at infinity. The image uses
its subspace topology. There is no openness assumption in this file.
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

open TopologicalSpace

section Factors

variable (F : Type) [NormedAddCommGroup F]

def vanishing : AddSubgroup (Space →ᵇ F) where
  carrier := {f | Tendsto f (cocompact Space) (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' := by
    intro f g hf hg
    change Tendsto f (cocompact Space) (𝓝 0) at hf
    change Tendsto g (cocompact Space) (𝓝 0) at hg
    have h := hf.add hg
    rw [zero_add] at h
    exact h
  neg_mem' := by
    intro f hf
    change Tendsto f (cocompact Space) (𝓝 0) at hf
    have h := hf.neg
    rw [neg_zero] at h
    exact h

instance vanishing_closed : IsClosed (vanishing F : Set (Space →ᵇ F)) :=
  small_closed F

abbrev Factor := (Space →ᵇ F) ⧸ vanishing F

theorem factor_eq (f g : Space →ᵇ F) :
    (vanishing F).normedMk f = (vanishing F).normedMk g ↔
      Tendsto (f - g : Space →ᵇ F) (cocompact Space) (𝓝 0) :=
  QuotientAddGroup.eq_iff_sub_mem (N := vanishing F)

end Factors

abbrev TailBlocks := ∀ n : ℕ, Factor (J n) × Factor (J n)

def tailMap (a : Data) : TailBlocks := fun n =>
  ((vanishing (J n)).normedMk (jet a n).1, (vanishing (J n)).normedMk (jet a n).2)

theorem continuous_tailMap : Continuous tailMap := by
  apply continuous_pi
  intro n
  have h : Continuous (fun a => jet a n) := (continuous_apply n).comp continuous_jet
  have hm := (vanishing (J n)).normedMk.continuous
  exact (hm.comp h.fst).prodMk (hm.comp h.snd)

theorem tailMap_eq {a b : Data} : tailMap a = tailMap b ↔ SameTail a b := by
  simp only [funext_iff,tailMap,Prod.mk.injEq,factor_eq,SameTail]

abbrev TailRange (U : Set Data) := Set.range (fun a : U => tailMap a.val)

def classMap (U : Set Data) (a : U) : TailRange U := ⟨tailMap a.val,a,rfl⟩

theorem continuous_classMap (U : Set Data) : Continuous (classMap U) :=
  (continuous_tailMap.comp continuous_subtype_val).subtype_mk _

theorem classMap_surjective (U : Set Data) : Function.Surjective (classMap U) := by
  rintro ⟨_,a,rfl⟩
  exact ⟨a,rfl⟩

theorem classMap_eq {U : Set Data} {a b : U} :
    classMap U a = classMap U b ↔ SameTail a.val b.val :=
  Subtype.ext_iff.trans tailMap_eq

theorem tailRange_metrizable (U : Set Data) : MetrizableSpace (TailRange U) := by
  infer_instance

theorem classMap_fiber_second {U : Set Data} (y : TailRange U) :
    SecondCountableTopology (Slices.Fiber (classMap U) y) := by
  obtain ⟨b,rfl⟩ := classMap_surjective U y
  let _ := tailClass_polish b.val
  let f : Slices.Fiber (classMap U) (classMap U b) → tailClass b.val :=
    fun a => ⟨a.val.val,classMap_eq.mp a.property⟩
  have he : IsEmbedding f := by
    apply IsEmbedding.subtypeVal.of_comp_iff.mp
    exact (IsEmbedding.subtypeVal (p := fun x : Data => x ∈ U)).comp
      (IsEmbedding.subtypeVal (p := fun a : U => classMap U a = classMap U b))
  exact he.secondCountableTopology

theorem classMap_fiber_polish {U : Set Data} (hu : IsGδ U) (y : TailRange U) :
    PolishSpace (Slices.Fiber (classMap U) y) := by
  have hU : IsCompletelyMetrizableSpace U := by
    apply complete_of_embedding_gdelta (IsEmbedding.subtypeVal (p := fun x => x ∈ U))
    simpa using hu
  let _ := classMap_fiber_second y
  have hc : IsClosed {a : U | classMap U a = y} :=
    isClosed_eq (continuous_classMap U) continuous_const
  let _ : IsCompletelyMetrizableSpace (Slices.Fiber (classMap U) y) :=
    hc.isCompletelyMetrizableSpace
  exact PolishSpace.mk


end Weighted
end TruthMines.Results.WeakCosmicCensorship
