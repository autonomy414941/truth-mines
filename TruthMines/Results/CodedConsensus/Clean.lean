module

public import TruthMines.Results.CodedConsensus.Observation

/-!
# Accuracy at the two flag tests

For a fixed reader, charge each error to a different process that
still owes it a notification. Its next data write cannot occur until
it has given that notification, which invalidates the current scan.
-/

@[expose] public section

namespace TruthMines.Results.CodedConsensus

open Finset Function

variable {n : ℕ} {X : Type} [Fintype X] [DecidableEq X]

variable {C : Code n X} {a : Input n} {c : Config n X} {i j v : Fin n}

def Phase.owes (i : Fin n) : Phase n X → Bool
  | .notify todo => decide (i ∈ todo)
  | _ => false

namespace Config

def pending (c : Config n X) (i : Fin n) : Finset (Fin n) :=
  univ.filter (fun j => (c.pc j).owes i)

omit [Fintype X] [DecidableEq X] in
@[simp] theorem mem_pending :
    j ∈ c.pending i ↔ (c.pc j).owes i = true := by simp [pending]

theorem pending_mono (hc : (c.step C a j).dirty i = false) :
    c.pending i ⊆ (c.step C a j).pending i := by
  intro k hk
  by_cases he : k = j
  · subst k
    rw [mem_pending] at hk ⊢
    unfold step at hc ⊢
    cases hp : c.pc j with
    | notify todo =>
      rw [hp] at hc hk
      cases todo with
      | nil => simp [Phase.owes] at hk
      | cons l ls =>
        by_cases e : i = l
        · simp [notify,e] at hc
        simpa [notify,set,Phase.owes, e] using
          (show i ∈ ls by simpa [Phase.owes,e] using hk)
    | _ => simp [hp,Phase.owes] at hk
  simpa only [mem_pending,other _ _ _ he] using hk

theorem pending_strict (hc : (c.step C a j).dirty i = false)
    (hd : (c.step C a j).data ≠ c.data) :
    (c.pending i).card < ((c.step C a j).pending i).card := by
  have H := pending_mono hc
  suffices j ∉ c.pending i ∧ j ∈ (c.step C a j).pending i from
    card_lt_card ⟨H,fun e => this.1 (e this.2)⟩
  unfold step at hd ⊢
  split at hd <;> try exact (hd rfl).elim
  rename_i hp
  simp [hp,Phase.owes,store,set]

theorem changed_once (c : Config n X) (C : Code n X) (a : Input n) (j : Fin n) :
    (c.step C a j).data = c.data ∨ ∃ x b, (c.step C a j).data = update c.data x b := by
  unfold step
  split <;> first | exact .inl rfl | exact .inr ⟨_,_,rfl⟩

theorem other_clean (he : i ≠ j) (hc : (c.step C a j).dirty i = false) :
    c.dirty i = false := by
  unfold step at hc
  split at hc <;> try exact hc
  · rename_i _ k ks _
    by_cases h : i = k
    · simp [notify,h] at hc
    simpa [notify,set,h] using hc
  simpa [clear,set,he] using hc

def Accurate (c : Config n X) (C : Code n X) :=
  ∀ i, c.CleanAt C i (c.pending i).card

theorem Accurate.step (h : c.Accurate C) (a : Input n) (j : Fin n) :
    (c.step C a j).Accurate C := by
  intro i hc
  have grow := card_le_card (pending_mono hc)
  by_cases he : i = j
  · subst i
    exact (own_clean (h j) a hc).trans grow
  have old := h i (other_clean he hc)
  rw [other _ _ _ he]
  by_cases hd : (c.step C a j).data = c.data
  · rw [hd]; exact old.trans grow
  obtain ⟨x,b,hx⟩ := (c.changed_once C a j).resolve_left hd
  rw [hx]
  exact ((c.pc i).slip_change C c.data x b).trans
    ((Nat.succ_le_succ old).trans (pending_strict hc hd))

theorem accurate (C : Code n X) (a : Input n) (w : List (Fin n)) :
    (play C a w).Accurate C := by
  induction w using List.reverseRecOn with
  | nil => intro i _; exact Nat.zero_le _
  | append_singleton w i ih => rw [append]; exact ih.step a i

theorem Accurate.bound (h : c.Accurate C) (hc : c.dirty i = false) :
    (c.pc i).slip C c.data ≤ n :=
  (h i hc).trans ((card_le_univ _).trans_eq (Fintype.card_fin n))

end Config

end TruthMines.Results.CodedConsensus
