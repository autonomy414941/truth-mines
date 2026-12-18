module

public import TruthMines.EvenSums.Roots

/-!
# Signed tuples, prefix collisions and subset-sum designs
-/

@[expose] public section

noncomputable section

namespace TruthMines.EvenSums

open Finset Function Real
open scoped Classical

abbrev Slots (s : ℕ) := Bool × Fin s
abbrev Word (n : ℕ) := Fin n → Bool
abbrev Tuple (s : ℕ) (A : Type) := Slots s → A

variable {A : Type} {s a b : ℕ}

/-- Distinct 2s-element subsets of messages must have different integer sums.
An injective tuple lists such a subset in an arbitrary order. -/
def Design (s : ℕ) (f : A → Word a) : Prop :=
  ∀ u v : Tuple s A, Injective u → Injective v →
    (∀ i, ∑ j, (f (u j) i).toNat = ∑ j, (f (v j) i).toNat) → Set.range u = Set.range v

def row (f : A → Word a) (u : Tuple s A) (d : Bool) (i : Fin a) : ℕ :=
  ∑ j : Fin s, (f (u (d,j)) i).toNat

theorem row_le (f : A → Word a) (u : Tuple s A) (d : Bool) (i : Fin a) :
    row f u d i ≤ s := by
  refine le_trans (sum_le_sum (g := fun _ ↦ 1) (fun j _ ↦ ?_)) (by simp)
  cases f (u (d,j)) i <;> decide

def Match (f : A → Word a) (u : Tuple s A) : Prop :=
  ∀ i, row f u true i = row f u false i

def delta (g : A → Word b) (u : Tuple s A) (i : Fin b) : Grid s :=
  ⟨row g u true i + s - row g u false i, by have := row_le g u true i; omega⟩

theorem delta_val (g : A → Word b) (u : Tuple s A) (i : Fin b) :
    ((delta g u i).val : ℝ) - s = (row g u true i : ℝ) - row g u false i := by
  rw [delta, Nat.cast_sub (by have := row_le g u false i; omega), Nat.cast_add]
  ring

theorem delta_eq (g : A → Word b) {u v : Tuple s A} (h : delta g u = delta g v) (i : Fin b) :
    row g u true i + row g v false i = row g v true i + row g u false i := by
  have he := congrArg Fin.val (congrFun h i)
  simp only [delta] at he
  have := row_le g u false i
  have := row_le g v false i
  omega

variable [Fintype A]

def hits (s : ℕ) (f : A → Word a) : Finset (Tuple s A) :=
  univ.filter (Match f)

def energy (s : ℕ) (f : A → Word a) : ℝ := (hits s f).card

@[simp] theorem mem_hits {f : A → Word a} {u : Tuple s A} : u ∈ hits s f ↔ Match f u := by
  simp [hits]

@[simp] theorem card_slots (s : ℕ) : Fintype.card (Slots s) = 2*s := by
  simp [Slots]

abbrev Points (s a : ℕ) := Fin a → Grid s

def volume (s a : ℕ) : ℝ := (2*s+1:ℕ)^a

theorem volume_pos (s a : ℕ) : 0 < volume s a := by unfold volume; positivity

theorem card_points (s a : ℕ) : (Fintype.card (Points s a) : ℝ) = volume s a := by
  simp [Points, Grid, volume]

end TruthMines.EvenSums
