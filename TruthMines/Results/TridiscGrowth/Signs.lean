module

public import TruthMines.Results.TridiscGrowth.Orders
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Int.Basic

/-!
# Signed digits in the scalar construction

At a split in digit `b`, a monomial from earlier children supplies the
leading sign in order `b`, while the new child supplies the other two.
-/

@[expose] public section

namespace TruthMines.Results.TridiscGrowth

abbrev Code (m : ℕ) := Leaf m → ℤ
abbrev Signs := Axis → ℤ

def plus : Signs := fun _ => 1
def mixed (b : Axis) : Signs := fun a => if b = a then 1 else -1

variable {m : ℕ} {S T U : Set (Leaf m)} {σ τ : Signs} {x y : Code m}

def atom (j : Leaf m) : Code m := fun i => if i = j then 1 else 0
def IsAtom (x : Code m) : Prop := ∃ j, x = atom j

structure Fits (S : Set (Leaf m)) (σ : Signs) (x : Code m) : Prop where
  bound : ∀ j, -1 ≤ x j ∧ x j ≤ 1
  mem : ∀ j, x j ≠ 0 → j ∈ S
  lead : ∀ a : Axis, ∃ j, x j ≠ 0 ∧ x j = σ a ∧
    ∀ i, x i ≠ 0 → rank a i ≤ rank a j

lemma atom_fits {j : Leaf m} (h : j ∈ S) : Fits S plus (atom j) := by
  refine ⟨fun i => ?_, fun i hi => ?_, fun a => ?_⟩
  · unfold atom
    split <;> decide
  · have e : i = j := by simpa [atom] using hi
    exact e.symm ▸ h
  · refine ⟨j, by simp [atom], by simp [atom, plus], fun i hi => ?_⟩
    have e : i = j := by simpa [atom] using hi
    rw [e]

lemma Fits.weaken (hx : Fits S σ x) (h : S ⊆ U) : Fits U σ x :=
  ⟨hx.bound, fun i hi => h (hx.mem i hi), hx.lead⟩

lemma Fits.neg (hx : Fits S σ x) : Fits S (-σ) (-x) := by
  constructor
  · intro j
    have := hx.bound j
    simp only [Pi.neg_apply]
    omega
  · exact fun j h => hx.mem j (by simpa using h)
  · intro a
    obtain ⟨j, hj, he, hl⟩ := hx.lead a
    exact ⟨j, by simpa using hj, congrArg Neg.neg he, fun i hi => hl i (by simpa using hi)⟩

structure Split (b : Axis) (S T U : Set (Leaf m)) : Prop where
  left : S ⊆ U
  right : T ⊆ U
  order : ∀ i ∈ S, ∀ j ∈ T, ∀ a : Axis,
    if b = a then rank a j < rank a i else rank a i < rank a j

namespace Split

variable {b : Axis} (s : Split b S T U)

include s

lemma disjoint (i : Leaf m) (hi : i ∈ S) (hj : i ∈ T) : False := by
  have := s.order i hi i hj b
  simp at this

lemma left_zero (hx : Fits S σ x) {j : Leaf m} (hj : j ∈ T) : x j = 0 :=
  Classical.byContradiction fun hn => s.disjoint j (hx.mem j hn) hj

lemma right_zero (hy : Fits T τ y) {i : Leaf m} (hi : i ∈ S) : y i = 0 :=
  Classical.byContradiction fun hn => s.disjoint i hi (hy.mem i hn)

lemma merge (hx : Fits S σ x) (hy : Fits T τ y) :
    Fits U (fun a => if b = a then σ a else τ a) (x + y) := by
  constructor
  · intro j
    by_cases h : x j = 0
    · simpa only [Pi.add_apply, h, zero_add] using hy.bound j
    · have h' := s.right_zero hy (hx.mem j h)
      simpa only [Pi.add_apply, h', add_zero] using hx.bound j
  · intro i hi
    by_cases h : x i = 0
    · exact s.right (hy.mem i (by simpa [h] using hi))
    · exact s.left (hx.mem i h)
  · intro a
    by_cases h : b = a
    · obtain ⟨j, hj, he, hl⟩ := hx.lead a
      have hz := s.right_zero hy (hx.mem j hj)
      refine ⟨j, by simp [hz, hj], by simp [hz, he, h], fun i hi => ?_⟩
      by_cases g : x i = 0
      · have hy' := hy.mem i (by simpa [g] using hi)
        exact le_of_lt (by simpa [h] using s.order j (hx.mem j hj) i hy' a)
      · exact hl i g
    · obtain ⟨j, hj, he, hl⟩ := hy.lead a
      have hz := s.left_zero hx (hy.mem j hj)
      refine ⟨j, by simp [hz, hj], by simp [hz, he, h], fun i hi => ?_⟩
      by_cases g : y i = 0
      · have hx' := hx.mem i (by simpa [g] using hi)
        exact le_of_lt (by simpa [h] using s.order i hx' j (hy.mem j hj) a)
      · exact hl i g

lemma no_atom (hx : Fits S σ x) (hy : Fits T τ y) : ¬IsAtom (x + y) := by
  rintro ⟨k, h⟩
  obtain ⟨i, hi, _⟩ := hx.lead b
  obtain ⟨j, hj, _⟩ := hy.lead b
  have h₁ : atom k i ≠ 0 := by rw [← h]; simp [hi, s.right_zero hy (hx.mem i hi)]
  have h₂ : atom k j ≠ 0 := by rw [← h]; simp [hj, s.left_zero hx (hy.mem j hj)]
  have e : i = j := (show i = k by simpa [atom] using h₁).trans
    (show j = k by simpa [atom] using h₂).symm
  exact s.disjoint i (hx.mem i hi) (e.symm ▸ hy.mem j hj)

end Split

end TruthMines.Results.TridiscGrowth
