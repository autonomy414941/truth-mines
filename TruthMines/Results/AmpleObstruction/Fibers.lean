module

public import TruthMines.Results.AmpleObstruction.Binary

/-!
# A product with at most one exceptional factor

For nested ample classes, consider tuples from the larger class
with at most one row outside the smaller one. Shattering has the
same description, replacing the classes by their shattered masks.
-/

@[expose] public section

namespace TruthMines.Results.AmpleObstruction

open Finset

variable {I X : Type}

def rowAt (x : Row (I × X)) (i : I) : Row X := fun j => x (i, j)
def rows (x : I → Row X) : Row (I × X) := fun j => x j.1 j.2

@[simp] theorem rowAt_rows (x : I → Row X) (i : I) : rowAt (rows x) i = x i := rfl
@[simp] theorem rows_rowAt (x : Row (I × X)) : rows (rowAt x) = x := rfl

/-- All factors belong to `A` and at most one fails to belong to `D`. -/
def fan (I : Type) (A D : Family X) : Family (I × X) :=
  {x | (∀ i, rowAt x i ∈ A) ∧ ∀ i j, rowAt x i ∉ D → rowAt x j ∉ D → i = j}

variable {A D : Family X}

theorem sh_fan_iff (hsub : D ⊆ A) (s : Row (I × X)) :
    Sh (fan I A D) s ↔ (∀ i, Sh A (rowAt s i)) ∧
      ∀ i j, ¬Sh D (rowAt s i) → ¬Sh D (rowAt s j) → i = j := by
  constructor
  · intro hs
    constructor
    · intro i y
      obtain ⟨x, hx, he⟩ := hs (rows fun _ => y)
      exact ⟨rowAt x i, hx.1 i, fun j hj => he (i, j) hj⟩
    · intro i j hi hj
      have witness (k : I) : ∃ y, ¬Sh D (rowAt s k) →
          ∀ x, Agree (rowAt s k) x y → x ∉ D := by
        by_cases hk : Sh D (rowAt s k)
        · exact ⟨fun _ => false, fun hn => (hn hk).elim⟩
        · unfold Sh at hk
          push Not at hk
          obtain ⟨y, hy⟩ := hk
          exact ⟨y, fun _ x he hx => hy x hx he⟩
      choose y hy using witness
      obtain ⟨x, hx, he⟩ := hs (rows y)
      exact hx.2 i j (hy i hi _ fun t ht => he (i, t) ht)
        (hy j hj _ fun t ht => he (j, t) ht)
  · rintro ⟨ha, hd⟩ y
    have pick (i : I) : ∃ x, x ∈ A ∧ Agree (rowAt s i) x (rowAt y i) ∧
        (Sh D (rowAt s i) → x ∈ D) := by
      by_cases h : Sh D (rowAt s i)
      · obtain ⟨x, hx, he⟩ := h (rowAt y i)
        exact ⟨x, hsub hx, he, fun _ => hx⟩
      · obtain ⟨x, hx, he⟩ := ha i (rowAt y i)
        exact ⟨x, hx, he, fun hh => (h hh).elim⟩
    choose x hx using pick
    refine ⟨rows x, ⟨fun i => (hx i).1, ?_⟩, ?_⟩
    · exact fun i j hi hj => hd i j (fun h => hi ((hx i).2.2 h)) (fun h => hj ((hx j).2.2 h))
    · exact fun k hk => (hx k.1).2.1 k.2 hk

theorem fan_ample (I : Type) (ha : Ample A) (hd : Ample D) (hsub : D ⊆ A) :
    Ample (fan I A D) := by
  apply ample_of_realize
  intro s hs
  obtain ⟨hsA, hsD⟩ := (sh_fan_iff hsub s).mp hs
  have pick (i : I) : ∃ x, Cube A (rowAt s i) x ∧
      (Sh D (rowAt s i) → Cube D (rowAt s i) x) := by
    by_cases h : Sh D (rowAt s i)
    · obtain ⟨x, hx⟩ := hd.realize h
      exact ⟨x, fun y hy => hsub (hx y hy), fun _ => hx⟩
    · obtain ⟨x, hx⟩ := ha.realize (hsA i)
      exact ⟨x, hx, fun hf => (h hf).elim⟩
  choose x hx using pick
  refine ⟨rows x, ?_⟩
  intro y hy
  have he (i : I) : ∀ j, rowAt s i j = false → x i j = rowAt y i j :=
    fun j hj => hy (i, j) hj
  exact ⟨fun i => (hx i).1 _ (he i), fun i j hi hj => hsD i j
    (fun h => hi ((hx i).2 h _ (he i))) (fun h => hj ((hx j).2 h _ (he j)))⟩

end TruthMines.Results.AmpleObstruction
