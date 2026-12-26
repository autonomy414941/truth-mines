module

public import TruthMines.Results.BlackwellFeedback.Achieve

/-!
# Encoding data by the choice of unmarked positions

A message has an m-subset of n positions and a further n bits.
After the first transmission each terminal knows the j positions
in the public union that it did not silence. Leaving k of these
unmarked encodes part of the additional data.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Payload

open Finset Filter Real
open scoped Classical
open Feedback

abbrev SetOf (n : ℕ) := Finset (Fin n)
abbrev Data (n : ℕ) := Fin (2^n)
abbrev Msg (n m : ℕ) := ↥((univ : SetOf n).powersetCard m) × Data n

variable {n m j k : ℕ}

theorem messages (n m : ℕ) : Fintype.card (Msg n m) = n.choose m * 2^n := by
  simp [Msg,Data]

theorem inhabited (hm : m ≤ n) : Nonempty (Msg n m) := by
  apply Fintype.card_pos_iff.mp
  rw [messages]
  exact Nat.mul_pos (Nat.choose_pos hm) (by positivity)

theorem message_bound (n m : ℕ) : Fintype.card (Msg n m) ≤ 2^(2*n) := by
  rw [messages,two_mul,pow_add]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_two_pow ..)

def block (a : Msg n m) := a.1.val

theorem size (a : Msg n m) : (block a).card = m := (mem_powersetCard.mp a.1.property).2

def spare (U : SetOf n) (a : Msg n m) := U \ block a

theorem amount {U : SetOf n} {a : Msg n m} (hu : U.card = m+j) (ha : block a ⊆ U) :
    (spare U a).card = j := by rw [spare,card_sdiff_of_subset ha,hu,size]; omega

def count (n j k : ℕ) := 2^n / j.choose k + 1

structure Slots (n j k : ℕ) where
  keep : SetOf n → Data n → SetOf n
  tag : SetOf n → Data n → Fin (count n j k)
  good : ∀ s, s.card = j → ∀ p, keep s p ⊆ s ∧ (keep s p).card = k
  unique : ∀ s, s.card = j → ∀ a b, keep s a = keep s b → tag s a = tag s b → a = b

theorem slots_exist (n : ℕ) (hk : k ≤ j) : Nonempty (Slots n j k) := by
  have hh (s : SetOf n) :
      ∃ (f : Data n → SetOf n) (g : Data n → Fin (count n j k)),
        (s.card = j → ∀ p, f p ⊆ s ∧ (f p).card = k) ∧
        (s.card = j → ∀ a b, f a = f b → g a = g b → a = b) := by
    by_cases hs : s.card = j
    · have h₀ : 0 < j.choose k := Nat.choose_pos hk
      have h₁ : 2^n ≤ j.choose k * count n j k := by
        rw [count,mul_add,mul_one]
        have := Nat.mod_lt (2^n) h₀
        have := Nat.div_add_mod (2^n) (j.choose k)
        omega
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Data n)
        (β := ↥(s.powersetCard k) × Fin (count n j k)) (by
          simpa only [Data,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,
            card_powersetCard,hs] using h₁)
      refine ⟨fun p ↦ (e p).1.val,fun p ↦ (e p).2,fun _ p ↦ ?_,fun _ a b he he' ↦ ?_⟩
      · exact mem_powersetCard.mp (e p).1.property
      exact e.injective (Prod.ext (Subtype.ext he) he')
    exact ⟨fun _ ↦ ∅,fun _ ↦ ⟨0,Nat.succ_pos _⟩,fun h ↦ (hs h).elim,fun h ↦ (hs h).elim⟩
  choose f g h using hh
  exact ⟨⟨f,g,fun s ↦ (h s).1,fun s ↦ (h s).2⟩⟩

namespace Slots

variable (q : Slots n j k) (U : SetOf n)

def rest (a : Msg n m) := q.keep (spare U a) a.2
def marks (a : Msg n m) := spare U a \ q.rest U a
def index (a : Msg n m) := q.tag (spare U a) a.2

theorem sub (a : Msg n m) : q.marks U a ⊆ spare U a := sdiff_subset

theorem mark_count {a : Msg n m} (hs : (spare U a).card = j) :
    (q.marks U a).card = j-k := by
  obtain ⟨h₁,h₂⟩ := q.good _ hs a.2
  rw [marks,rest,card_sdiff_of_subset h₁,hs,h₂]

theorem recover {a : Msg n m} (hs : (spare U a).card = j) :
    q.rest U a ∪ q.marks U a = spare U a := by
  rw [marks,rest,union_comm,sdiff_union_of_subset (q.good _ hs a.2).1]

end Slots


end TruthMines.BMC.Payload
