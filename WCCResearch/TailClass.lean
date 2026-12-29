module
public import WCCResearch.TailSpaces

/-!
# Fixed leading tails of vacuum data

A tail is determined by the behavior of the actual weighted derivatives off compact sets.
Every such class is Polish and contains the closure of its exact exterior modifications.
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

open ZeroAtInfty ZeroAtInftyContinuousMap TopologicalSpace

def SameTail (a b : Data) : Prop := ∀ n : ℕ,
    Tendsto ((jet a n).1 - (jet b n).1 : Space →ᵇ J n) (cocompact Space) (𝓝 0) ∧
    Tendsto ((jet a n).2 - (jet b n).2 : Space →ᵇ J n) (cocompact Space) (𝓝 0)

def tailClass (b : Data) : Set Data := {a | SameTail a b}

def SameEnd (a b : Data) : Prop :=
  ∀ᶠ x in cocompact Space, firstField a.datum x = firstField b.datum x ∧
                     secondField a.datum x = secondField b.datum x

section Aux

variable {F : Type} [NormedAddCommGroup F]

private theorem diff_zero (f : Space →ᵇ F) :
    Tendsto (f - f : Space →ᵇ F) (cocompact Space) (𝓝 0) := by
  rw [sub_self]
  exact tendsto_const_nhds

private theorem diff_symm {f g : Space →ᵇ F}
    (h : Tendsto (f - g : Space →ᵇ F) (cocompact Space) (𝓝 0)) :
    Tendsto (g - f : Space →ᵇ F) (cocompact Space) (𝓝 0) := by
  rw [← neg_sub]
  have k := h.neg
  rw [neg_zero] at k
  exact k

private theorem diff_trans {f g k : Space →ᵇ F}
    (h : Tendsto (f - g : Space →ᵇ F) (cocompact Space) (𝓝 0))
    (l : Tendsto (g - k : Space →ᵇ F) (cocompact Space) (𝓝 0)) :
    Tendsto (f - k : Space →ᵇ F) (cocompact Space) (𝓝 0) := by
  rw [← sub_add_sub_cancel f g k]
  have p := h.add l
  rw [zero_add] at p
  exact p

private theorem diff_cont {X : Type} [TopologicalSpace X] {f : X → Space →ᵇ F}
    (h : Continuous f) (g : Space →ᵇ F) :
    Continuous (fun a => f a - g) := h.sub continuous_const

private theorem pair_shift (q : (Space →ᵇ F) × (Space →ᵇ F)) :
    IsEmbedding (fun p : (Space →ᵇ F) × (Space →ᵇ F) => (p.1 - q.1, p.2 - q.2)) :=
  (Homeomorph.subRight q.1).isEmbedding.prodMap (Homeomorph.subRight q.2).isEmbedding

end Aux

theorem sameTail_refl (a : Data) : SameTail a a := fun n =>
  ⟨diff_zero (jet a n).1,diff_zero (jet a n).2⟩

theorem sameTail_symm {a b : Data} (h : SameTail a b) : SameTail b a := fun n =>
  ⟨diff_symm (h n).1,diff_symm (h n).2⟩

theorem sameTail_trans {a b c : Data} (h : SameTail a b) (k : SameTail b c) :
    SameTail a c := fun n =>
  ⟨diff_trans (h n).1 (k n).1,diff_trans (h n).2 (k n).2⟩

theorem sameEnd_sameTail {a b : Data} (h : SameEnd a b) : SameTail a b := by
  obtain ⟨K,hK,hEq⟩ := mem_cocompact.mp h
  intro n
  have both : ∀ᶠ x in cocompact Space,
      (jet a n).1 x = (jet b n).1 x ∧ (jet a n).2 x = (jet b n).2 x := by
    refine mem_cocompact.mpr ⟨K,hK,?_⟩
    intro x hx
    have hf : deviation a =ᶠ[𝓝 x] deviation b := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact congrArg (· - flatField y) (hEq hy).1
    have hk : secondField a.datum =ᶠ[𝓝 x] secondField b.datum := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact (hEq hy).2
    change (jet a n).1 x = _ ∧ (jet a n).2 x = _
    rw [jet_fst,jet_fst,jet_snd,jet_snd,(hf.iteratedFDeriv ℝ n).eq_of_nhds,
        (hk.iteratedFDeriv ℝ n).eq_of_nhds]
    exact ⟨rfl,rfl⟩
  constructor
  · apply Filter.EventuallyEq.tendsto
    filter_upwards [both] with x hx
    exact sub_eq_zero.mpr hx.1
  · apply Filter.EventuallyEq.tendsto
    filter_upwards [both] with x hx
    exact sub_eq_zero.mpr hx.2

theorem closed_tailClass (b : Data) : IsClosed (tailClass b) := by
  let S : ℕ → Set Data := fun n =>
    {a | Tendsto ((jet a n).1 - (jet b n).1 : Space →ᵇ J n) (cocompact Space) (𝓝 0)} ∩
    {a | Tendsto ((jet a n).2 - (jet b n).2 : Space →ᵇ J n) (cocompact Space) (𝓝 0)}
  have eq : tailClass b = ⋂ n, S n := by
    ext a
    rw [mem_iInter]
    rfl
  rw [eq]
  apply isClosed_iInter
  intro n
  have hj : Continuous (fun a => jet a n) := (continuous_apply n).comp continuous_jet
  exact ((small_closed (J n)).preimage (diff_cont hj.fst (jet b n).1)).inter
    ((small_closed (J n)).preimage (diff_cont hj.snd (jet b n).2))

theorem closure_exact_subset (b : Data) :
    closure {a : Data | SameEnd a b} ⊆ tailClass b :=
  closure_minimal (fun _ h => sameEnd_sameTail h) (closed_tailClass b)

def smallJet (b : Data) (a : tailClass b) : SmallJets := fun n =>
  (⟨⟨(jet a.val n).1 - (jet b n).1,
     ((jet a.val n).1 - (jet b n).1).continuous⟩,(a.property n).1⟩,
   ⟨⟨(jet a.val n).2 - (jet b n).2,
     ((jet a.val n).2 - (jet b n).2).continuous⟩,(a.property n).2⟩)

theorem smallJet_embedding (b : Data) : IsEmbedding (smallJet b) := by
  apply includeJets_embedding.of_comp_iff.mp
  let sh : (n : ℕ) → Block n → Block n := fun n q =>
    (q.1 - (jet b n).1, q.2 - (jet b n).2)
  have he : IsEmbedding (Pi.map sh) :=
    IsEmbedding.piMap (f := sh) (fun n => pair_shift (jet b n))
  change IsEmbedding (Pi.map sh ∘ (jet ∘ (Subtype.val : tailClass b → Data)))
  exact he.comp (embedding_jet.comp .subtypeVal)

theorem tailClass_polish (b : Data) : PolishSpace (tailClass b) := by
  let _ := smallJets_second
  let _ := (smallJet_embedding b).secondCountableTopology
  let _ := (closed_tailClass b).isCompletelyMetrizableSpace
  exact PolishSpace.mk

theorem tailClass_baire (b : Data) : BaireSpace (tailClass b) := by
  let _ := tailClass_polish b
  infer_instance


end Weighted
end TruthMines.Results.WeakCosmicCensorship
