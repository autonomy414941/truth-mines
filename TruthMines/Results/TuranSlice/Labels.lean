module

public import TruthMines.Results.TuranSlice.Ordinary

@[expose] public section

noncomputable section

namespace TruthMines.Results.TuranSlice

open SimpleGraph Finset
open scoped Classical

variable {V I : Type} [LinearOrder V] {G : SimpleGraph V} {L : Finset V}
  {f : V → I} {J a b c t : ℕ} {w : V → V → ℕ}

lemma in_freq {i v j : V} :
    j ∈ L.filter (fun j => ¬G.Adj i j ∧ posted G L J j v) ↔
    j ∈ L ∧ ¬G.Adj i j ∧ posted G L J j v := mem_filter

lemma foreign_popularity (few : ∀ x ∈ L, (holes G L f x).card ≤ 3*b)
    {i v : V} (hi : i ∈ L) (hv : v ∈ L) (ne : f i ≠ f v) :
    freq G L J i v ≤ 6*b := by
  have sub : L.filter (fun j => ¬G.Adj i j ∧ posted G L J j v) ⊆
      holes G L f i ∪ holes G L f v := by
    intro j hj
    obtain ⟨jl, no, _, no', _⟩ := in_freq.mp hj
    by_cases e : f i = f j
    · exact mem_union_right _ (in_holes.mpr
        ⟨jl, fun u => ne (e.trans u.symm), fun u => no' u.symm⟩)
    · exact mem_union_left _ (in_holes.mpr ⟨jl, e, no⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add (few i hi) (few v hv)).trans (by omega)))

lemma own_popularity (clean : ∀ u ∈ L, ∀ v ∈ L, f u = f v → ¬G.Adj u v)
    (cost : across G L f ≤ 4*t) (ct : t ≤ c*a)
    {i v : V} (hi : i ∈ L) (hv : v ∈ cell L f (f i))
    (least : ∀ j ∈ cell L f (f i), v ≤ j) :
    16 * (cell L f (f i)).card ≤ 16 * freq G L (64 * (c+1)) i v + a := by
  let S := cell L f (f i)
  let J := 64 * (c+1)
  let E := S.filter (fun j => ¬ posted G L J j v)
  let P := L.filter (fun j => ¬G.Adj i j ∧ posted G L J j v)
  have coverage : S ⊆ E ∪ P := by
    intro j hj
    obtain ⟨jl, eq⟩ := in_cell.mp hj
    by_cases no : posted G L J j v
    · exact mem_union_right _ (in_freq.mpr ⟨jl, clean _ hi _ jl eq.symm, no⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hj, no⟩)
  have omission (j : V) (hj : j ∈ E) : J ≤ (holes G L f j).card := by
    obtain ⟨m, absentPost⟩ := mem_filter.mp hj
    obtain ⟨jl, eq⟩ := in_cell.mp m
    obtain ⟨vl, ev⟩ := in_cell.mp hv
    have many : J ≤ (L.filter (fun u => ¬G.Adj j u ∧ u < v)).card :=
      le_of_not_gt fun lt => absentPost ⟨vl, clean _ jl _ vl (eq.trans ev.symm), lt⟩
    apply many.trans
    apply card_le_card
    intro u hu
    obtain ⟨ul, nou, lt⟩ := mem_filter.mp hu
    exact in_holes.mpr ⟨ul, (fun e => lt.not_ge
      (least _ (in_cell.mpr ⟨ul,e.symm.trans eq⟩))), nou⟩
  have sub : E ⊆ L := fun _ he => (in_cell.mp (mem_filter.mp he).1).1
  have total : E.card * J ≤ 4*t := by
    rw [← sum_const_nat (s := E) (f := fun _ => J) (fun _ _ => rfl)]
    rw [across_sum] at cost
    exact (sum_le_sum omission).trans ((sum_le_sum_of_subset sub).trans cost)
  have ee : 16 * E.card ≤ a := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 4*(c+1) by omega)
    unfold J at total
    nlinarith
  have ne := (card_le_card coverage).trans (card_union_le _ _)
  change 16 * S.card ≤ 16 * P.card + a
  omega

lemma decoded (clean : ∀ u ∈ L, ∀ v ∈ L, f u = f v → ¬G.Adj u v)
    (cost : across G L f ≤ 4*t) (ct : t ≤ c*a)
    (few : ∀ x ∈ L, (holes G L f x).card ≤ 3*b)
    (large : ∀ i, a ≤ (cell L f i).card + b)
    (hgap : 32*b ≤ a) (ha : 0 < a)
    (acc : Accurate G L (64 * (c+1)) a w) (i : V) (hi : i ∈ L) :
    decode L a w i ∈ cell L f (f i) ∧
    ∀ y ∈ cell L f (f i), decode L a w i ≤ y := by
  have ne : (cell L f (f i)).Nonempty := ⟨i,in_cell.mpr ⟨hi,rfl⟩⟩
  let v := (cell L f (f i)).min' ne
  have hv : v ∈ cell L f (f i) := min'_mem _ _
  have least : ∀ j ∈ cell L f (f i), v ≤ j := fun j hj => min'_le _ j hj
  have pop := own_popularity clean cost ct hi hv least
  have err := (acc _ hi v (in_cell.mp hv).1).2
  have size := large (f i)
  have mv : v ∈ winners L a w i := mem_filter.mpr ⟨(in_cell.mp hv).1, by omega⟩
  have win : (winners L a w i).Nonempty := ⟨v,mv⟩
  have x := min'_mem _ win
  have le := min'_le _ _ mv
  unfold decode
  rw [dite_eq_left win]
  refine ⟨?_, fun y hy => le.trans (least y hy)⟩
  obtain ⟨yl,wt⟩ := mem_filter.mp x
  apply in_cell.mpr
  refine ⟨yl, ?_⟩
  by_contra h
  have cap := foreign_popularity (J := 64*(c+1)) few hi yl (Ne.symm h)
  have under := (acc i hi _ yl).1
  omega

end TruthMines.Results.TuranSlice
