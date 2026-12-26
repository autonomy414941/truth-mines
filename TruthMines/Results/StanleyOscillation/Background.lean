module

public import TruthMines.Results.StanleyOscillation.Cyclic

/-!
# Background spaces in the quotient

Clamp the first six coordinates individually. For a fixed clamped
tuple, the final three coordinates are either unrestricted or must
avoid their common origin because a plane has already claimed it.
-/

@[expose] public section

namespace TruthMines.Results.StanleyOscillation

open Finset V Core.Combinatorics

def last : Finset V := {p,q,r}

def box (k : ℕ) (w : Exp) (s : Shape) : Space V :=
  ⟨fun i => if i ∈ last then s.low i else w i,
    s.free ∪ (univ.filter fun i => i ∉ last ∧ w i = top k)⟩

private theorem stem_outer (k : ℕ) (x : Exp) (i : V) (hi : i ∉ last) :
    stem k x i = min (x i) (top k) := by
  cases i <;> first | rfl | exact False.elim (hi (by decide))

private theorem stem_inner (k : ℕ) (x : Exp) (i : V) (hi : i ∈ last) :
    stem k x i = 0 := by
  cases i <;> first | rfl | exact False.elim ((by decide : _ ∉ last) hi)

theorem box_iff (k : ℕ) (x y : Exp) (s : Shape) :
    (box k (stem k x) s).contains y ↔ stem k y = stem k x ∧ s.Fits y := by
  constructor
  · intro h
    constructor
    · funext i
      by_cases hi : i ∈ last
      · rw [stem_inner _ _ _ hi, stem_inner _ _ _ hi]
      have ht := (s.outside i hi).2
      have hh := h i
      simp only [box, hi, ↓reduceIte, mem_union, ht, mem_filter, mem_univ, true_and,
        not_false_eq_true, false_or, stem_outer k x i hi] at hh
      rw [stem_outer _ _ _ hi, stem_outer _ _ _ hi]
      omega
    intro i hi
    change i ∈ last at hi
    simpa [box, hi] using h i
  rintro ⟨he,hf⟩ i
  by_cases hi : i ∈ last
  · simpa [box, hi] using hf i hi
  have ht := (s.outside i hi).2
  have hh := congrFun he i
  rw [stem_outer _ _ _ hi, stem_outer _ _ _ hi] at hh
  simp [box, hi, ht, stem_outer k x i hi]
  omega

noncomputable def background (k : ℕ) (x : Exp) : Space V :=
  box k (stem k x) (shape k x)

theorem bg_self {k : ℕ} {x : Exp} (h : ¬extra k x) : (background k x).contains x :=
  (box_iff _ _ _ _).mpr ⟨rfl,shape_self h⟩

theorem bg_same {k : ℕ} {x y : Exp} (hx : ¬Quota k x) (hy : (background k x).contains y) :
    ¬Quota k y ∧ ¬extra k y ∧ background k y = background k x := by
  obtain ⟨he,hf⟩ := (box_iff _ _ _ _).mp hy
  have hs : side k y ↔ side k x := by rw [← stem_side k y, he, stem_side]
  obtain ⟨hn,hs'⟩ := shape_same hs hf
  exact ⟨fun h => hx (by rwa [← stem_quota k x, ← he, stem_quota]), hn,
    by rw [background, he, hs']; rfl⟩

theorem bg_two (k : ℕ) (x : Exp) : 2 ≤ (background k x).free.card :=
  (shape k x).two.trans (card_le_card subset_union_left)

theorem bg_bound (k : ℕ) (x : Exp) (i : V) : (background k x).base i ≤ top k := by
  change (if i ∈ last then (shape k x).low i else stem k x i) ≤ top k
  split
  · have h : (shape k x).low i ≤ 1 := by cases shape k x <;> cases i <;> decide
    exact h.trans (by unfold top; omega)
  exact stem_bound _ _ _

end TruthMines.Results.StanleyOscillation
