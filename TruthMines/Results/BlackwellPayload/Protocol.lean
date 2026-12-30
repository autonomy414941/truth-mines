module

public import TruthMines.Results.BlackwellPayload.Residual

/-!
# Two public unions followed by list decoding

Send the first silence sets on the whole ground set. Send the
new marks only inside the resulting union. The last stage
uses a bounded-list exchange whose available time depends
on the size of the first union. All branches have equal length.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Payload

open Finset Filter Real
open scoped Classical
open Feedback
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {A : Type} {n m t : ℕ}

theorem announce (E : A → A → Prop) (Z : SetOf n) (p : A → SetOf n)
    (hs : ∀ a, p a ⊆ Z)
    (h : ∀ U, On (fun a b ↦ E a b ∧ p a ∪ p b = U) t) :
    On E (Z.card+t) := by
  let e : ↥Z ≃ Fin Z.card := Z.equivFin
  let send (a : A) (j : Fin Z.card) := decide ((e.symm j).val ∉ p a)
  let read (w : Word Bool Z.card) :=
    Z.filter fun i ↦ ∃ hi : i ∈ Z, w (e ⟨i,hi⟩) = false
  have he (a b : A) : p a ∪ p b = read (output (send a) (send b)) := by
    ext i
    by_cases hi : i ∈ Z
    · by_cases ha : i ∈ p a <;> simp [read,hi,output,send,ha]
    have ha : i ∉ p a := fun h ↦ hi (hs _ h)
    have hb : i ∉ p b := fun h ↦ hi (hs _ h)
    simp [ha,hb,hi,read]
  choose f g ht hd using fun w ↦ h (read w)
  exact ⟨_,_,Talk.cascade send send f g ht,fun a b hab ↦ hd _ a b ⟨hab,he a b⟩⟩

private theorem easy {E : A → A → Prop} (ht : ∀ a b, ¬ E a b) (t : ℕ) :
    On E t :=
  ⟨_,_,Talk.extend (Talk.done (id : A → _) id) (Nat.zero_le _),
    fun a b ha ↦ (ht a b ha).elim⟩

/-- A worst-case list resolution budget for the given alphabet. -/
def Resolve (A : Type) (D t : ℕ) :=
  ∀ s : A → Finset A, (∀ a, (s a).card ≤ D) →
    On (fun a b ↦ b ∈ s a ∧ a ∈ s b) t

theorem two_rounds (n m t : ℕ)
    (h : ∀ j ≤ m, ∃ k ≤ j, ∃ l, m+j+l ≤ t ∧ Resolve (Msg n m) (degree n m j k) l) :
    Exact (Msg n m) (n+t) := by
  apply Exact.of_on
  rw [← show (univ : SetOf n).card+t = n+t by simp]
  refine announce (fun _ _ : Msg n m ↦ True) (univ : SetOf n) block (fun _ ↦ subset_univ _) ?_
  intro U
  by_cases hu : m ≤ U.card ∧ U.card ≤ m+m
  · let j := U.card-m
    have hj : j ≤ m := by unfold j; omega
    have hs : U.card = m+j := by unfold j; omega
    obtain ⟨k,hk,l,hl,hr⟩ := h j hj
    obtain ⟨q⟩ := slots_exist n hk
    refine On.mono (k := U.card+l) ?_ (by omega)
    refine announce _ U (q.marks U) (fun a ↦ (q.sub U a).trans sdiff_subset) ?_
    intro V
    obtain ⟨f,g,ht,he⟩ := hr (q.neighbors U V) (q.list_bound U V hs hj hk)
    refine ⟨f,g,ht,fun a b hab ↦ he a b ?_⟩
    have hd : q.Edge U V a b := ⟨hab.1.2,hab.2⟩
    exact ⟨(q.neighbor U V).mpr hd,(q.neighbor U V).mpr (q.flip U V hd)⟩
  apply easy
  intro a b hh
  apply hu
  rw [← hh.2]
  constructor
  · simpa only [size] using card_le_card (subset_union_left (s₁ := block a) (s₂ := block b))
  simpa only [size] using card_union_le (block a) (block b)


end TruthMines.BMC.Payload
