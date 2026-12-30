module

public import TruthMines.Results.FourRendezvous.ShortOmissions

/-!
# A deadline for a set of states

Stop at the first preimage with more than three elements, or with
at most two elements and a common fast neighbor. This includes the
empty preimage. Any jointly fast set surviving the short omission
words is itself a preimage of a fixed unavoidable set. In particular
its deadline is much later.
-/

@[expose] public section

open Finset TruthMines.Core.Automata
open TruthMines.Core.Automata.SubsetReset

namespace TruthMines.Results.FourRendezvous.Cover

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {M H B R : ℕ} {u : Q → List α} {F G : Finset Q} {w : List α}

def Bad (A : Automaton Q α) (M : ℕ) (F : Finset Q) :=
  3 < F.card ∨ F.card ≤ 2 ∧ ∃ x, ∀ y ∈ F, y ∈ A.mergeNeighbors M x

noncomputable def due (A : Automaton Q α) (M : ℕ) (F : Finset Q) :=
  sInf {j | ∃ v : List α, v.length = j ∧ Bad A M (A.preimage F v)}

lemma due_le (hb : Bad A M (A.preimage F w)) : due A M F ≤ w.length :=
  Nat.sInf_le ⟨w,rfl,hb⟩

omit [DecidableEq Q] in
lemma bad_empty (x : Q) : Bad A M ∅ :=
  Or.inr ⟨by simp,x,by simp⟩

lemma on_time [Nonempty Q] (hl : w.length < due A M F) :
    (A.preimage F w).Nonempty ∧ (A.preimage F w).card ≤ 3 := by
  have hn : ¬ Bad A M (A.preimage F w) := fun he => hl.not_ge (due_le he)
  refine ⟨nonempty_iff_ne_empty.mpr fun h => ?_, le_of_not_gt (fun h => hn (.inl h))⟩
  exact hn (h ▸ bad_empty (Classical.arbitrary Q))

lemma witness (hs : A.IsSynchronizing) (hn : 4 ≤ Fintype.card Q)
    (M : ℕ) (F : Finset Q) :
    ∃ w : List α, w.length = due A M F ∧ Bad A M (A.preimage F w) := by
  obtain ⟨w,x,hw⟩ := hs
  apply Nat.sInf_mem (s := {j | ∃ v : List α, v.length = j ∧ Bad A M (A.preimage F v)})
  refine ⟨_,w,rfl,?_⟩
  by_cases hx : x ∈ F
  · have he : A.preimage F w = univ := by ext; simp [hw,hx]
    exact .inl (by rw [he,card_univ]; omega)
  · have he : A.preimage F w = ∅ := by ext; simp [hw,hx]
    rw [he]
    exact bad_empty x

lemma due_pull (hs : A.IsSynchronizing) (hn : 4 ≤ Fintype.card Q) (M : ℕ)
    (F : Finset Q) (v : List α) : due A M F ≤ due A M (A.preimage F v) + v.length := by
  obtain ⟨w,hw,hb⟩ := witness hs hn M (A.preimage F v)
  rw [← Automaton.preimage_append] at hb
  exact (due_le hb).trans (by rw [List.length_append,hw])

lemma empty_of_omitted (hm : ∀ x ∈ F, x ∉ A.image univ w) : A.preimage F w = ∅ := by
  apply eq_empty_of_forall_notMem
  intro z hz
  exact hm (A.eval z w) (A.mem_preimage.mp hz) (A.mem_image.mpr ⟨z,mem_univ _,rfl⟩)

lemma Mandatory.deadline (hm : Mandatory A H F) (hu : Omits A (4*Fintype.card Q) R u)
    (hs : A.IsSynchronizing) (hn : 4 ≤ Fintype.card Q)
    (hM : M ≤ R) (hH : w.length + B + 4*Fintype.card Q ≤ H) :
    B ≤ due A M (A.preimage F w) := by
  by_contra! he
  obtain ⟨r,hr,hb⟩ := witness hs hn M (A.preimage F w)
  rw [← Automaton.preimage_append] at hb
  rcases hb with h|⟨_,x,hx⟩
  · exact h.not_ge (hm _ (by rw [List.length_append]; omega)).2
  have hh := empty_of_omitted (fun y hy => ((hu.mono hM) x).2 y (hx y hy))
  rw [← Automaton.preimage_append] at hh
  exact (hm _ (by simp only [List.length_append]; have := (hu x).1; omega)).1.ne_empty hh

/-- Steer the common output into the mandatory set. An extra point
in the resulting preimage would let a short prefix avoid the whole
original set. -/
lemma Mandatory.identify (hm : Mandatory A H G) (hu : Omits A (4*Fintype.card Q) R u)
    (hs : A.IsSynchronizing) (hc : A.IsStronglyConnected)
    (hr : time A G + H ≤ R) (ht : time A F + Fintype.card Q ≤ H)
    (hp : ∀ r : List α, r.length ≤ 4*Fintype.card Q → (A.preimage F r).Nonempty) :
    ∃ w : List α, w.length ≤ time A F + Fintype.card Q ∧ A.preimage G w = F := by
  obtain ⟨v,x,hv,hx⟩ := realize hs F
  obtain ⟨y,hy⟩ := hm.nonempty
  obtain ⟨r,hr',he⟩ := A.exists_word_le_pred_card hc x y
  have hl : (v++r).length ≤ time A F + Fintype.card Q := by rw [List.length_append]; omega
  have hs' : F ⊆ A.preimage G (v++r) := by
    intro z hz
    exact A.mem_preimage.mpr (by rw [A.eval_append,hx z hz,he]; exact hy)
  refine ⟨_,hl,Subset.antisymm ?_ hs'⟩
  intro z hz
  by_contra hne
  have ht' : time A (A.preimage G (v++r)) ≤ R := (time_pull hs G _).trans (by omega)
  apply (hp (u z) (hu z).1).ne_empty
  exact empty_of_omitted (fun p h => (hu z).2 p
    (A.mem_mergeNeighbors.mpr (edge hs ht' hz (hs' h) (fun e => hne (e ▸ h)))))

lemma Mandatory.gap [Nonempty Q] (hm : Mandatory A H G)
    (hu : Omits A (4*Fintype.card Q) R u)
    (hs : A.IsSynchronizing) (hc : A.IsStronglyConnected) (hn : 4 ≤ Fintype.card Q)
    (hr : time A G + H ≤ R) (hM : M ≤ R)
    (ht : time A F + B + 5*Fintype.card Q ≤ H) (hd : 4*Fintype.card Q < due A M F) :
    B ≤ due A M F := by
  obtain ⟨w,hw,he⟩ := hm.identify hu hs hc hr (by omega : time A F + Fintype.card Q ≤ H)
    (fun r hr' => (on_time (hr'.trans_lt hd)).1)
  exact he ▸ hm.deadline hu hs hn hM (w := w) (B := B) (by omega)

end TruthMines.Results.FourRendezvous.Cover
