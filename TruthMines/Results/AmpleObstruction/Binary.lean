module

public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option

/-!
# Binary classes and complementary cubes

Use Boolean functions both for points of the cube and for masks. An ample
class contains a cube for every shattered mask. The alternative in the
definition is a missing trace, expressed as a cube in the complement.
-/

@[expose] public section

namespace TruthMines.Results.AmpleObstruction

open Finset

abbrev Row (X : Type) := X → Bool
abbrev Family (X : Type) := Set (Row X)

variable {X : Type}

def flip (s : Row X) : Row X := fun i => !(s i)

/-- Compatibility of two rows on the indicated sites. -/
def Agree (s x y : Row X) : Prop := ∀ i, s i = true → x i = y i

/-- All patterns on the support of `s` occur. -/
def Sh (C : Family X) (s : Row X) : Prop :=
  ∀ y, ∃ x ∈ C, Agree s x y

/-- The subcube through `x` with free directions `s` lies in `C`. -/
def Cube (C : Family X) (s x : Row X) : Prop :=
  ∀ y, (∀ i, s i = false → x i = y i) → y ∈ C

/-- The trace of `x` on `s` is missing from `C`. -/
def Miss (C : Family X) (s x : Row X) : Prop :=
  ∀ y, Agree s x y → y ∉ C

def Ample (C : Family X) : Prop :=
  ∀ s, (∃ x, Cube C s x) ∨ ∃ x, Miss C s x

theorem Cube.mem {C : Family X} {s x : Row X} (h : Cube C s x) : x ∈ C :=
  h x fun _ _ => rfl

theorem Cube.sh {C : Family X} {s x : Row X} (h : Cube C s x) : Sh C s := by
  intro y
  refine ⟨fun i => if s i then y i else x i, h _ ?_, ?_⟩
  · intro i hi
    simp [hi]
  · intro i hi
    simp [hi]

theorem Miss.not_sh {C : Family X} {s x : Row X} (h : Miss C s x) : ¬Sh C s := by
  intro hs
  obtain ⟨y, hy, he⟩ := hs x
  exact h y (fun i hi => (he i hi).symm) hy

section

variable {A : Family X} {s : Row X}

theorem Ample.realize (ha : Ample A) (hs : Sh A s) : ∃ x, Cube A s x := by
  rcases ha s with h | ⟨_, hm⟩
  · exact h
  · exact (hm.not_sh hs).elim

theorem ample_of_realize (h : ∀ t, Sh A t → ∃ x, Cube A t x) : Ample A := by
  intro t
  by_cases ht : Sh A t
  · exact Or.inl (h t ht)
  · right
    unfold Sh at ht
    push Not at ht
    obtain ⟨x, hx⟩ := ht
    exact ⟨x, fun y hy hA => hx y hA fun i hi => (hy i hi).symm⟩

end

theorem Ample.compl {C : Family X} (h : Ample C) : Ample Cᶜ := by
  intro s
  rcases h (flip s) with ⟨x, hx⟩ | ⟨x, hx⟩
  · refine Or.inr ⟨x, fun y hy hn => hn (hx y ?_)⟩
    intro i hi
    exact hy i (by simpa [flip] using hi)
  · refine Or.inl ⟨x, fun y hy => hx y ?_⟩
    intro i hi
    exact hy i (by simpa [flip] using hi)

theorem Sh.mono {C D : Family X} {s : Row X} (h : Sh D s) (hsub : D ⊆ C) : Sh C s := by
  intro y
  obtain ⟨x, hx, he⟩ := h y
  exact ⟨x, hsub hx, he⟩

/-- Masks lost in passing from the larger class to the smaller one. -/
def Gap (A D : Family X) (s : Row X) : Prop := Sh A s ∧ ¬Sh D s

/-- Necessary local conditions for the inverse of a representation map. -/
structure Table (C : Family X) (p : Row X → Row X) : Prop where
  cube : ∀ s, Sh C s → Cube C s (p s)
  separate : ∀ s t, Sh C s → Sh C t → s ≠ t → ∃ i, s i ≠ t i ∧ p s i ≠ p t i

/-- We ask for even fewer conditions on a relative table. Only adjacent
masks have to disagree on the changed bit. -/
structure Relative (A D : Family X) (p : Row X → Row X) : Prop where
  cube : ∀ s, Gap A D s → Cube A s (p s)
  miss : ∀ s, Gap A D s → Miss D s (p s)
  edge : ∀ s t, Gap A D s → Gap A D t → ∀ i, s i ≠ t i →
    (∀ j, j ≠ i → s j = t j) → p s i ≠ p t i

end TruthMines.Results.AmpleObstruction
