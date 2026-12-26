module

public import TruthMines.Results.StanleyDeficit.Spaces

/-!
# Intervals cut out on a single line

Fix all but one squarefree monomial in the tensor product. If the
intersections of the Stanley spaces with this line all have facet tops,
they give an interval partition with facet tops in the original complex.
-/

@[expose] public section

namespace TruthMines.Results.StanleyDeficit

open Finset Core.Combinatorics Function

variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
  {K : Set (Finset V)} {P : Finset (Space (I × V))}

private theorem Space.move {p : Space (I × V)} {w : I → K} {i : I} (x y : K)
    (h : p.contains (square (update w i x))) (hl : Space.bottom p i ⊆ y.val)
    (hu : y.val ⊆ Space.top p i) : p.contains (square (update w i y)) := by
  rintro ⟨j, v⟩
  have hh := h (j, v)
  by_cases hj : j = i
  · subst j
    have hc : p.base (i, v) ≤ 1 := by
      refine hh.1.trans ?_
      unfold square
      split <;> decide
    by_cases hv : v ∈ y.val
    · simp only [square, update_self, hv, ite_true]
      refine ⟨hc, fun hn => ?_⟩
      rcases mem_union.mp (hu hv) with he | he
      · have hb := (mem_filter.mp he).2
        omega
      exact (hn (mem_prodRow.mp he)).elim
    have hz : p.base (i, v) = 0 := Nat.eq_zero_of_not_pos
      (fun hp => hv (hl (mem_filter.mpr ⟨mem_univ _, hp⟩)))
    simp [square, hv, hz]
  simpa only [square, update_of_ne hj] using hh

/-- Assign the unique space covering the monomial of each grid point. -/
noncomputable def Decomposition.owner (h : Decomposition K P) (w : I → K) :=
  (h.partition _ (square_standard w)).choose

omit [DecidableEq I] in
theorem Decomposition.owned (h : Decomposition K P) (w : I → K) :
    h.owner w ∈ P ∧ (h.owner w).contains (square w) :=
  (h.partition _ (square_standard w)).choose_spec.1

theorem Decomposition.line (h : Decomposition K P) (w : I → K) (i : I)
    (ht : ∀ x : K, Facet K (Space.top (h.owner (update w i x)) i)) :
    Partitionable K := by
  classical
  let q := fun x => h.owner (update w i x)
  let b := fun f => if hf : f ∈ K then Space.bottom (q ⟨f, hf⟩) i else ∅
  have covers (x : K) : (q x).contains (square (update w i x)) :=
    (h.owned _).2
  have fixed (x : K) : Space.bottom (q x) i ⊆ x.val ∧ x.val ⊆ Space.top (q x) i := by
    simpa only [update_self] using Space.sandwich (q x) (covers x) i
  have same (x y : K) (hl : Space.bottom (q x) i ⊆ y.val) (hu : y.val ⊆ Space.top (q x) i) :
      q x = q y :=
    (h.partition _ (square_standard (update w i y))).unique
      ⟨(h.owned _).1, Space.move x y (covers x) hl hu⟩ (h.owned _)
  refine ⟨b, ?_, ?_⟩
  · intro f hf
    simpa only [b, dite_eq_left hf.1] using (fixed ⟨f, hf.1⟩).1
  intro s hs
  let x : K := ⟨s, hs⟩
  let u := Space.top (q x) i
  have htu : Facet K u := ht x
  have hqu : q x = q ⟨u, htu.1⟩ := same x _ subset_union_left Subset.rfl
  refine ⟨u, ⟨htu, ?_, (fixed x).2⟩, ?_⟩
  · simp only [b, dite_eq_left htu.1, ← hqu]
    exact (fixed x).1
  rintro f ⟨hf, hl, hu⟩
  let y : K := ⟨f, hf.1⟩
  have hty : Space.top (q y) i = f := hf.2 _ (ht y).1 (fixed y).2
  have he : q y = q x := by
    apply same
    · simpa only [b, dite_eq_left hf.1] using hl
    · rw [hty]
      exact hu
  rw [← hty, he]

end TruthMines.Results.StanleyDeficit
