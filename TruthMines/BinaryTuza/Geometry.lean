module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Union
public import Mathlib.Data.Fintype.Pi

/-!
# Triangles of a binary representation

The ground elements are indices, so several elements can have the same column.
No two such elements can occur in a triangle together.
-/

@[expose] public section

namespace TruthMines.BinaryTuza

open Finset

abbrev Point (n : ℕ) := Fin n → ZMod 2

variable {n : ℕ} {α : Type}

/-- Exclude a restriction isomorphic to the Fano plane. In a set omitting zero,
membership of the seven nonempty sums already implies independence of the generators. -/
def FanoFree (E : Set (Point n)) : Prop :=
  ∀ a ∈ E, ∀ b ∈ E, ∀ c ∈ E, a + b ∈ E → a + c ∈ E → b + c ∈ E → a + b + c ∉ E

/-- A binary matrix without zero columns or a Fano restriction. -/
structure Geometry (n : ℕ) (α : Type) where
  col : α → Point n
  nz : ∀ i, col i ≠ 0
  free : FanoFree (Set.range col)

lemma twice_eq_zero (x : Point n) : x + x = 0 := by
  ext i
  exact (show ∀ a : ZMod 2, a + a = 0 by decide) (x i)

lemma cancel_twice (x y : Point n) : x + (x + y) = y := by
  rw [← add_assoc, twice_eq_zero, zero_add]

lemma cancel_pair (x y z : Point n) : x + y + (x + z) = y + z := by
  rw [add_add_add_comm, twice_eq_zero, zero_add]

namespace Geometry

variable (M : Geometry n α)

/-- The three (necessarily distinct) indices of a binary circuit of size three. -/
def Triple (x y z : α) : Prop := M.col x + M.col y = M.col z

variable {M} {a b c d e f : α}

namespace Triple

lemma swap (h : M.Triple a b c) : M.Triple b a c := (add_comm _ _).trans h

lemma flip (h : M.Triple a b c) : M.Triple a c b := by
  unfold Triple at *
  rw [← h, cancel_twice]

lemma rot (h : M.Triple a b c) : M.Triple b c a := h.swap.flip

lemma neCol (h : M.Triple a b c) : M.col a ≠ M.col b := by
  intro he
  apply M.nz c
  rw [← h, he, twice_eq_zero]

lemma ne (h : M.Triple a b c) : a ≠ b := fun he => h.neCol (congrArg _ he)

lemma opposite (hab : M.Triple a b c) (had : M.Triple a d e) (hbd : M.Triple b d f) :
    M.Triple c e f := by
  unfold Triple at *
  rw [← hab, ← had, cancel_pair, hbd]

lemma no_seventh (hab : M.Triple a b c) (had : M.Triple a d e) (hbd : M.Triple b d f)
    (g : α) : M.col a + M.col f ≠ M.col g := by
  intro hg
  refine M.free _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨d, rfl⟩ ⟨c, hab.symm⟩ ⟨e, had.symm⟩
    ⟨f, hbd.symm⟩ ⟨g, ?_⟩
  rw [add_assoc, hbd, hg]

end Triple

variable [DecidableEq α] (M)

/-- A triangle as a set of indices. -/
def Line (t : Finset α) : Prop := ∃ x y z, M.Triple x y z ∧ t = {x, y, z}

/-- The two other indices of a page with given spine. -/
def Pair (a : α) (s : Finset α) : Prop := ∃ x y, M.Triple a x y ∧ s = {x, y}

variable {M} {s t : Finset α}

lemma Triple.line (h : M.Triple a b c) : M.Line {a, b, c} := ⟨a, b, c, h, rfl⟩

lemma Line.card (h : M.Line t) : t.card = 3 := by
  obtain ⟨x, y, z, h, rfl⟩ := h
  exact card_eq_three.mpr ⟨_, _, _, h.ne, h.flip.ne, h.rot.ne, rfl⟩

lemma Line.at_point (h : M.Line t) (ha : a ∈ t) :
    ∃ b c, M.Triple a b c ∧ t = {a, b, c} := by
  obtain ⟨x, y, z, h, rfl⟩ := h
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · exact ⟨_, _, h, rfl⟩
  · exact ⟨_, _, h.swap, insert_comm ..⟩
  · exact ⟨_, _, h.flip.swap, by rw [pair_comm y a, insert_comm]⟩

lemma Line.at_two (h : M.Line t) (ha : a ∈ t) (hb : b ∈ t) (hne : a ≠ b) :
    ∃ c ∈ t, M.Triple a b c := by
  obtain ⟨x, y, hx, rfl⟩ := h.at_point ha
  simp only [mem_insert, mem_singleton, hne.symm, false_or] at hb
  rcases hb with rfl | rfl
  · exact ⟨_, by simp, hx⟩
  · exact ⟨_, by simp, hx.flip⟩

lemma Line.pair (h : M.Line t) (ha : a ∈ t) : M.Pair a (t.erase a) := by
  obtain ⟨x, y, hx, rfl⟩ := h.at_point ha
  exact ⟨_, _, hx, erase_insert (by simp [hx.ne, hx.flip.ne])⟩

namespace Pair

lemma at_point (h : M.Pair a s) (hb : b ∈ s) :
    ∃ c, M.Triple a b c ∧ s = {b, c} := by
  obtain ⟨x, y, h, rfl⟩ := h
  simp only [mem_insert, mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact ⟨_, h, rfl⟩
  · exact ⟨_, h.flip, pair_comm ..⟩

lemma line (h : M.Pair a s) : M.Line (insert a s) := by
  obtain ⟨x, y, h, rfl⟩ := h
  exact h.line

lemma card (h : M.Pair a s) : s.card = 2 := by
  obtain ⟨x, y, h, rfl⟩ := h
  exact card_eq_two.mpr ⟨_, _, h.rot.ne, rfl⟩

lemma notMem (h : M.Pair a s) : a ∉ s := by
  obtain ⟨x, y, h, rfl⟩ := h
  simp [h.ne, h.flip.ne]

lemma neCol (h : M.Pair a s) (hb : b ∈ s) (hc : c ∈ s) (hne : b ≠ c) :
    M.col b ≠ M.col c := by
  obtain ⟨x, hx, rfl⟩ := h.at_point hb
  simp only [mem_insert, mem_singleton, hne.symm, false_or] at hc
  subst c
  exact hx.rot.neCol

lemma complete (h : M.Pair a s) (hb : b ∈ s) (hc : c ∈ s) (hne : b ≠ c) :
    M.Triple b c a := by
  obtain ⟨x, hx, rfl⟩ := h.at_point hb
  simp only [mem_insert, mem_singleton, hne.symm, false_or] at hc
  subst c
  exact hx.rot

end Pair
end Geometry
end TruthMines.BinaryTuza
