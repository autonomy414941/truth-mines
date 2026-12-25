module

public import TruthMines.Results.BooleanMinors.Degree
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.Push

@[expose] public noncomputable section

namespace TruthMines.Results.BooleanMinors
open Finset
variable {I J : Type} [Fintype I] [Fintype J] {d : ℕ}

def supp (x : I → Bit) := univ.filter (fun i => x i ≠ 0)

@[simp] theorem mem_supp (x : I → Bit) (i : I) : i ∈ supp x ↔ x i ≠ 0 := by
  simp [supp]

theorem Low.sparse {f : Op I} (h : Low d f) (hn : ∃ x, f x ≠ 0) :
    ∃ x, f x ≠ 0 ∧ (supp x).card ≤ d := by
  classical
  induction d generalizing f with
  | zero =>
    obtain ⟨x, hx⟩ := hn
    exact (hx (h x)).elim
  | succ d ih =>
    let T := univ.filter fun x => f x ≠ 0
    have ht : T.Nonempty := by simpa [T, Finset.Nonempty] using hn
    obtain ⟨x, hx, hmin⟩ := exists_min_image T (fun x => (supp x).card) ht
    have hx' := (mem_filter.mp hx).2
    by_cases hz : (supp x).card ≤ d+1
    · exact ⟨x,hx',hz⟩
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (supp x).card by omega)
    let e : I → Bit := fun j => if j = i then x j else 0
    have hx0 : f (x+e) = 0 := by
      by_contra hb
      have hh := hmin (x+e) (mem_filter.mpr ⟨mem_univ _, hb⟩)
      refine (not_lt.mpr hh) (card_lt_card ?_)
      refine ⟨?_,fun h' => ?_⟩
      · intro j hj
        by_cases q : j = i
        · subst j; simp [e] at hj
        · simpa [e,q] using hj
      · have := h' hi; simp [e] at this
    obtain ⟨y,hy,hs⟩ := ih (h e) ⟨x,by simp [diff,hx0,hx']⟩
    by_cases a : f y = 0
    · refine ⟨y+e, by simpa [diff,a] using hy, ?_⟩
      refine (card_le_card (show supp (y+e) ⊆ insert i (supp y) from ?_)).trans
        ((card_insert_le _ _).trans (by omega))
      intro j hj
      by_cases q : j = i
      · simp [q]
      · simp [e,q] at hj ⊢
        exact hj
    exact ⟨y,a,by omega⟩

omit [Fintype I] [Fintype J] in
theorem test_product (s : Finset J) (g : J → Op I) (h : ∀ i, Low d (g i)) :
    Low (1+s.card*d) (fun x => ∏ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using low_const (V := I → Bit) 1
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.add_mul, one_mul, show 1+(s.card*d+d) = d+(1+s.card*d) by omega]
    simpa [prod_insert hi] using (h i).mul ih

/-- Compress a whole finite observation table using one vanishing test. -/
theorem squeeze (g : J → Op I) (h : ∀ i, Low (d+1) (g i)) (x : I → Bit) :
    ∃ y, (∀ i, g i y = g i x) ∧ (supp y).card ≤ 1 + Fintype.card J * (d+1) := by
  let a : J → Op I := fun i z => g i z + (g i x + 1)
  have he (i) : Low (d+1) (a i) := (h i).add ((low_const _).le (by omega))
  obtain ⟨y,hy,hs⟩ := (test_product univ a he).sparse
    ⟨x,by simp [a, xorFlip]⟩
  refine ⟨y,fun i => ?_,by simpa using hs⟩
  by_contra hb
  have ha : a i y = 0 := by
    unfold a
    generalize g i y = c, g i x = b at *
    revert hb; revert c b; decide
  exact hy (prod_eq_zero (mem_univ i) ha)

end TruthMines.Results.BooleanMinors
