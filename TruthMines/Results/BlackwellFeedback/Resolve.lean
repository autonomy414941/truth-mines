module

public import TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Exact
public import TruthMines.Results.BlackwellFeedback.Lists
import Mathlib.Data.Finset.Filter

/-!
# Resolving the short lists with feedback

A receiver chooses one distinguishing coordinate per pair of possible
messages. Both sides exchange the coordinate requests and then the
answers. For bounded list size this needs only logarithmically many
uses even when the original messages are exponentially numerous.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Feedback

open Finset
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {A B C D X Y : Type} {k l m n : ℕ}

abbrev Request (n L : ℕ) := Fin L × Fin L → Fin n
abbrev Reply (L : ℕ) := Fin L × Fin L → Bool

def readAt (code : A → Word Bool n) (r : Request n l) (a : A) : Reply l :=
  fun i ↦ code a (r i)

theorem separate [Nonempty A] [NeZero n] (code : A → Word Bool n) (hc : Function.Injective code)
    (s : Finset A) (hs : s.card ≤ l) :
    ∃ (r : Request n l) (d : Reply l → A), ∀ a ∈ s, d (readAt code r a) = a := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥s) (β := Fin l) (by simpa)
  have he (p : Fin l × Fin l) : ∃ i : Fin n, ∀ a b : ↥s,
      e a = p.1 → e b = p.2 → code a.val i = code b.val i → a = b := by
    by_cases h : ∃ a b : ↥s, e a = p.1 ∧ e b = p.2 ∧ a ≠ b
    · obtain ⟨a,b,ha,hb,hab⟩ := h
      have hh : code a.val ≠ code b.val := fun he ↦ hab (Subtype.ext (hc he))
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hh
      refine ⟨i,fun x y hx hy hxy ↦ ?_⟩
      rw [e.injective (hx.trans ha.symm),e.injective (hy.trans hb.symm)] at hxy
      exact False.elim (hi hxy)
    · exact ⟨0,fun a b ha hb _ ↦ by_contra fun hn ↦ h ⟨a,b,ha,hb,hn⟩⟩
  choose r hr using he
  let d (v : Reply l) := if h : ∃ a ∈ s, readAt code r a = v then h.choose else Classical.arbitrary A
  refine ⟨r,d,fun a ha ↦ ?_⟩
  have hh : ∃ b ∈ s, readAt code r b = readAt code r a := ⟨a,ha,rfl⟩
  rw [show d (readAt code r a) = hh.choose by simp [d,hh]]
  let x : ↥s := ⟨_,hh.choose_spec.1⟩
  let y : ↥s := ⟨a,ha⟩
  exact congrArg Subtype.val
    (hr (e x,e y) x y rfl rfl (congrFun hh.choose_spec.2 (e x,e y)))

/-- The sender colors just its label. Each receiver uses its full
private input to determine the list in which to disambiguate. -/
theorem by_labels [Fintype A] [Nonempty A] [NeZero n] [Fintype C] [Nonempty C]
    (code : A → Word Bool n) (hc : Function.Injective code)
    (label : A → A) (s : A → Finset A) {L D t : ℕ} (hs : ∀ a, (s a).card ≤ D)
    (ht : Fintype.card A * D^(L+1) < Fintype.card C ^ L)
    (hx : Exact C k) (hreq : n^(L*L) ≤ 2^t) (hans : L*L ≤ t) :
    ∃ f g : A → A → A, Talk (k+4*t) f g ∧
      ∀ a b, label b ∈ s a → label a ∈ s b → f a b = label b ∧ g a b = label a := by
  obtain ⟨f,hf⟩ := coloring s hs ht
  let ctx (p : A × C) := (s p.1).filter (fun a ↦ f a = p.2)
  choose req dec hd using fun p ↦ separate code hc (ctx p) (hf p.1 p.2)
  have hr : Exact (Request n L) (2*t) := Exact.small (by simpa [Request])
  have ha : Exact (Reply L) (2*t) := Exact.small (by
    simp only [Reply,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    exact Nat.pow_le_pow_right (by decide) hans)
  let ans := fun p : (A × C) × Request n L ↦ readAt code p.2 (label p.1.1)
  have hh := ((hx.copy (f ∘ label) (f ∘ label)).thenDo (hr.copy req req)).thenDo (ha.copy ans ans)
  rw [show k+4*t=k+2*t+2*t by omega]
  refine ⟨_,_,hh.post (fun _ z ↦ dec z.1.1 z.2) (fun _ z ↦ dec z.1.1 z.2),fun a b hb ha ↦ ?_⟩
  exact ⟨hd (a,f (label b)) (label b) (mem_filter.mpr ⟨hb,rfl⟩),
    hd (b,f (label a)) (label a) (mem_filter.mpr ⟨ha,rfl⟩)⟩

theorem by_bins [Fintype A] [Nonempty A] [NeZero n] [Fintype C] [Nonempty C]
    (code : A → Word Bool n) (hc : Function.Injective code)
    (s : A → Finset A) {L D t : ℕ} (hs : ∀ a, (s a).card ≤ D)
    (ht : Fintype.card A * D^(L+1) < Fintype.card C ^ L)
    (hx : Exact C k) (hreq : n^(L*L) ≤ 2^t) (hans : L*L ≤ t) :
    On (fun a b ↦ b ∈ s a ∧ a ∈ s b) (k+4*t) := by
  obtain ⟨f,g,ht,he⟩ := by_labels code hc id s hs ht hx hreq hans
  exact ⟨f,g,ht,fun a b h ↦ he a b h.1 h.2⟩


end TruthMines.BMC.Feedback
