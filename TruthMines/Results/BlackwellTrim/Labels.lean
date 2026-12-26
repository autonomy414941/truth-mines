module

public import TruthMines.Results.BlackwellPayload.Budget

/-!
# Disclosing marks with side information

Opposite marks must lie in one's own silence set. This bounds
the label list before either party knows any marks of the other.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Payload.Trim

open Finset Real Feedback
open scoped Classical BigOperators
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {A B : Type} {D t n m j k : ℕ}

/-- Only labels in the actual image need to be sent. Represent
each such label by one of its preimages in the message alphabet. -/
private theorem disclose [Nonempty A] (hr : ResolveLabels A D t) (p : A → B)
    (s : A → Finset B) (hs : ∀ a, (s a).card ≤ D) :
    ∃ f g : A → A → B, Talk t f g ∧
      ∀ a b, p b ∈ s a → p a ∈ s b → f a b = p b ∧ g a b = p a := by
  let v := Function.invFun p
  have he (a : A) : p (v (p a)) = p a := Function.invFun_eq ⟨a,rfl⟩
  obtain ⟨f,g,ht,hh⟩ := hr (v ∘ p) (fun a ↦ (s a).image v)
    (fun a ↦ card_image_le.trans (hs a))
  refine ⟨_,_,ht.post (fun _ ↦ p) (fun _ ↦ p),fun a b hb ha ↦ ?_⟩
  obtain ⟨hf,hg⟩ := hh a b (mem_image_of_mem v hb) (mem_image_of_mem v ha)
  exact ⟨(congrArg p hf).trans (he b),(congrArg p hg).trans (he a)⟩

abbrev Label (n j k : ℕ) := SetOf n × Fin (count n j k)

def bound (n m j k : ℕ) := m.choose (j-k) * count n j k

variable (q : Slots n j k) (U : SetOf n)

def label (a : Msg n m) : Label n j k := (q.marks U a, q.index U a)

theorem inside {a b : Msg n m} (h : block a ∪ block b = U) :
    q.marks U b ⊆ block a := by
  apply (q.sub U b).trans
  rw [spare,← h,union_comm,union_sdiff_left]
  exact sdiff_subset

theorem exchange [Nonempty (Msg n m)] (hu : U.card = m+j)
    (hr : ResolveLabels (Msg n m) (bound n m j k) t) :
    ∃ f g : Msg n m → Msg n m → Label n j k, Talk t f g ∧
      ∀ a b, block a ∪ block b = U → f a b = label q U b ∧ g a b = label q U a := by
  let s (a : Msg n m) := (block a).powersetCard (j-k) ×ˢ (univ : Finset (Fin (count n j k)))
  have hs (a : Msg n m) : (s a).card ≤ bound n m j k := by
    simp [s,Payload.size,bound]
  have hp (a b : Msg n m) (h : block a ∪ block b = U) : label q U b ∈ s a := by
    have hb : block b ⊆ U := h ▸ subset_union_right
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inside q U h,q.mark_count U (amount hu hb)⟩,
      mem_univ _⟩
  obtain ⟨f,g,ht,hh⟩ := disclose hr (label q U) s hs
  exact ⟨f,g,ht,fun a b h ↦ hh a b (hp a b h) (hp b a ((union_comm ..).trans h))⟩

theorem unique {a b : Msg n m} (hs : (spare U a).card = j)
    (hb : block a = block b) (he : label q U a = label q U b) : a = b := by
  have hu : spare U a = spare U b := by rw [spare,spare,hb]
  have hm : q.marks U a = q.marks U b := congrArg Prod.fst he
  have hi : q.index U a = q.index U b := congrArg Prod.snd he
  refine Prod.ext (Subtype.ext hb) (q.unique _ hs _ _ ?_ ?_)
  · unfold Slots.marks Slots.rest at hm
    rw [← hu] at hm
    have hh := congrArg (fun S ↦ spare U a \ S) hm
    simpa only [Finset.sdiff_sdiff_eq_self (q.good _ hs a.2).1,
      Finset.sdiff_sdiff_eq_self (q.good _ hs b.2).1] using hh
  unfold Slots.index at hi
  rwa [← hu] at hi

end TruthMines.BMC.Payload.Trim
