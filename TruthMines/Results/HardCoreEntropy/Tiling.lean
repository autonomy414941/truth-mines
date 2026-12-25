module

public import TruthMines.Results.HardCoreEntropy.Boxes
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Tiling free lattice boxes

Restricting to disjoint subboxes is injective even when some terminal
blocks are incomplete. This gives existence of the entropy limit without
a regularity assumption on the sequence of counts.
-/

@[expose] public section

namespace TruthMines.Results.HardCoreEntropy
namespace Layer

variable {L M : Layer} {n : ℕ}

def read (f : (L.stack false n).State) (t : ℕ) : L.State :=
  if h : t < n+1 then f.val ⟨t,h⟩ else L.blank

theorem read_next (f : (L.stack false n).State) (t : ℕ) :
    L.ok (read f t) (read f (t+1)) := by
  by_cases h : t+1 < n+1
  · rw [read, read, dite_eq_left h, dite_eq_left (by omega)]
    exact f.property.1 ⟨t, by omega⟩
  · rw [read, read, dite_eq_right h]
    exact L.symm (L.safe _)

theorem read_ok {f g : (L.stack false n).State} (h : (L.stack false n).ok f g) (t : ℕ) :
    L.ok (read f t) (read g t) := by
  by_cases ht : t < n+1
  · rw [read, read, dite_eq_left ht, dite_eq_left ht]
    exact h _
  · rw [read, dite_eq_right ht]
    exact L.safe _

/-- Cut a state into an indexed family of smaller states. -/
structure Cut (L M : Layer) (α : Type) where
  map : L.State → α → M.State
  inj : Function.Injective map
  valid : ∀ {x y}, L.ok x y → ∀ i, M.ok (map x i) (map y i)

variable {α : Type}

theorem Cut.le [Fintype α] (c : Cut L M α) :
    L.count ≤ M.count ^ Fintype.card α := by
  classical
  rw [count, count, ← Fintype.card_fun]
  exact Fintype.card_le_of_injective c.map c.inj

def Cut.single (L : Layer) : Cut L L Unit :=
  ⟨fun x _ => x, fun _ _ h => congrFun h (), fun h _ => h⟩

/-- Group consecutive layers in chunks of size m+1, padding with blanks. -/
def Cut.chunks (c : Cut L M α) (n m : ℕ) :
    Cut (L.stack false n) (M.stack false m) (α × Fin (n/(m+1)+1)) where
  map f p := ⟨fun i => c.map (read f ((m+1)*p.2.val + i.val)) p.1,
    fun i => c.valid (read_next f ((m+1)*p.2.val + i.val)) p.1, by simp⟩
  inj := by
    intro f g h
    apply Subtype.ext
    funext i
    apply c.inj
    funext a
    let j : Fin (n/(m+1)+1) := ⟨i.val/(m+1),
      Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ i.isLt))⟩
    let u : Fin (m+1) := ⟨i.val%(m+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
    have e := congrArg (fun w : (M.stack false m).State => w.val u) (congrFun h (a,j))
    change c.map (read f ((m+1)*(i.val/(m+1)) + i.val%(m+1))) a =
      c.map (read g ((m+1)*(i.val/(m+1)) + i.val%(m+1))) a at e
    rw [Nat.div_add_mod, read, read, dite_eq_left i.isLt, dite_eq_left i.isLt] at e
    exact e
  valid h p i := c.valid (read_ok h _) p.1

end Layer

open Layer

theorem box_tiling (n m : ℕ) :
    (box false n).count ≤ (box false m).count ^ ((n/(m+1)+1)^4) := by
  have h := (((((Cut.single site).chunks n m).chunks n m).chunks n m).chunks n m).le
  simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul] at h
  rw [show (n/(m+1)+1)^4 = (n/(m+1)+1)*(n/(m+1)+1)*(n/(m+1)+1)*(n/(m+1)+1) by ring]
  exact h

end TruthMines.Results.HardCoreEntropy
