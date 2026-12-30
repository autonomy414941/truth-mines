module

public import TruthMines.Core.InformationTheory.BinaryMultiplyingChannel
public import TruthMines.Results.BlackwellFeedback.Statement

/-!
# Constant-weight silence sets

Each terminal first sends a word with m zeros in 3m positions.
The zero set of the public output is the union. Given this union
and one's own set, the intersection determines the opposite message.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Feedback

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

abbrev Source (m : ℕ) := ↥((univ : Finset (Fin (3*m))).powersetCard m)

theorem source_card (m : ℕ) : Fintype.card (Source m) = (3*m).choose m := by
  simp [Source]

theorem source_nonempty (m : ℕ) : Nonempty (Source m) :=
  Fintype.card_pos_iff.mp (by rw [source_card]; exact Nat.choose_pos (by omega))

variable {m : ℕ}

theorem size (a : Source m) : a.val.card = m := (mem_powersetCard.mp a.property).2

def silence (a : Source m) : Word Bool (3*m) := fun i ↦ decide (i ∉ a.val)

theorem silence_injective : Function.Injective (silence (m := m)) := by
  intro a b h
  apply Subtype.ext
  ext i
  simpa [silence] using congrFun h i

def zeros (w : Word Bool (3*m)) : Finset (Fin (3*m)) := univ.filter (fun i ↦ w i = false)

theorem zeros_output (a b : Source m) :
    zeros (output (silence a) (silence b)) = a.val ∪ b.val := by
  ext i
  by_cases ha : i ∈ a.val <;> by_cases hb : i ∈ b.val <;> simp [ha,hb,zeros,silence,output]

def neighbors (U : Finset (Fin (3*m))) (a : Source m) : Finset (Source m) :=
  univ.filter fun b ↦ a.val ∪ b.val = U

theorem mem_neighbors {U : Finset (Fin (3*m))} {a b : Source m} :
    b ∈ neighbors U a ↔ a.val ∪ b.val = U := by simp [neighbors]

theorem uniquely {a b c : Source m} (hu : a.val ∪ b.val = a.val ∪ c.val)
    (hi : a.val ∩ b.val = a.val ∩ c.val) : b = c := by
  apply Subtype.ext
  ext i
  have hh := Finset.ext_iff.mp hu i
  have hk := Finset.ext_iff.mp hi i
  by_cases ha : i ∈ a.val
  · simpa [ha] using hk
  · simpa [ha] using hh

theorem degree (U : Finset (Fin (3*m))) (a : Source m) :
    (neighbors U a).card ≤ m.choose (2*m-U.card) := by
  let f := fun b : Source m ↦ a.val ∩ b.val
  have hf : Set.MapsTo f (neighbors U a : Set (Source m))
      (a.val.powersetCard (2*m-U.card) : Set (Finset (Fin (3*m)))) := by
    intro b hb
    have hu := mem_neighbors.mp hb
    have he := card_union_add_card_inter a.val b.val
    rw [size,size,hu] at he
    exact mem_powersetCard.mpr ⟨inter_subset_left,by unfold f; omega⟩
  have hi : Set.InjOn f (neighbors U a : Set (Source m)) :=
    fun _ hb _ hc e ↦ uniquely ((mem_neighbors.mp hb).trans (mem_neighbors.mp hc).symm) e
  simpa [size] using card_le_card_of_injOn f hf hi


end TruthMines.BMC.Feedback
