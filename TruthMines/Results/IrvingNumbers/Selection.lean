module

public import TruthMines.Results.IrvingNumbers.Sparsity

/-! # Two selections from a graph of exceptional pairs -/

@[expose] public section


namespace TruthMines.Results.IrvingNumbers
open Finset
open scoped Classical

variable {ι : Type} {χ : ℕ → ι} {S T : Finset ℕ} {a D : ℕ}
  {C : Finset ι} {d : ℕ → ℕ}

theorem Sparse.density (h : Sparse χ a S C d) (hd : ∀ x ∈ S, d x ≤ D)
    (ht : T ⊆ S) : edges T (old χ C) ≤ T.card * (1 + 2*a*D) := by
  refine (h T ht).trans ?_
  rw [← sum_const_nat (s := T) (f := fun _ => 1 + 2*a*D) (fun _ _ => rfl)]
  refine sum_le_sum fun x hx => Nat.add_le_add ?_ (Nat.mul_le_mul_left _ (hd x (ht hx)))
  unfold bonus; split <;> omega

/-- Deleting a low-degree vertex and its neighbours gives a large subset
without old edges. The edge estimate is needed on every induced subgraph. -/
theorem independent {R : ℕ → ℕ → Prop} (irr : ∀ x, ¬ R x x)
    (hd : ∀ T ⊆ S, edges T R ≤ T.card * D) :
    ∃ U ⊆ S, (∀ x ∈ U, ∀ y ∈ U, ¬ R x y) ∧ S.card ≤ U.card * (2*D+1) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, by simp⟩
    have hsum : ∑ x ∈ S, (deg S R x + deg S (fun u v => R v u) x) ≤
        ∑ _x ∈ S, 2*D := by
      rw [sum_add_distrib, sum_const_nat (m := 2*D) (fun _ _ => rfl)]
      change edges S R + edges S (fun u v => R v u) ≤ _
      rw [← edges_flip S R]
      have := hd S (Subset.refl _)
      rw [← Nat.mul_assoc, Nat.mul_comm S.card 2, Nat.mul_assoc]
      omega
    obtain ⟨x,hx,hdeg⟩ := exists_le_of_sum_le hs hsum
    let A := S.filter (R x)
    let B := S.filter (fun y => R y x)
    let W := insert x (A ∪ B)
    have hw : W ⊆ S := insert_subset hx (union_subset (filter_subset _ _) (filter_subset _ _))
    have hwc : W.card ≤ 2*D+1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans hdeg) 1)
    have hxw : x ∈ W := mem_insert_self _ _
    have hss : S \ W ⊂ S :=
      ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hx)).2 hxw⟩
    obtain ⟨U,hu,hfree,hcard⟩ := ih _ hss (fun T ht => hd _ (ht.trans sdiff_subset))
    have hxu : x ∉ U := fun h => (mem_sdiff.mp (hu h)).2 hxw
    refine ⟨insert x U, insert_subset hx (hu.trans sdiff_subset), ?_, ?_⟩
    · intro u hu' v hv'
      rcases mem_insert.mp hu' with rfl | h₁ <;> rcases mem_insert.mp hv' with rfl | h₂
      · exact irr _
      · intro hr
        obtain ⟨hv,hn⟩ := mem_sdiff.mp (hu h₂)
        exact hn (mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hv,hr⟩)))
      · intro hr
        obtain ⟨hv,hn⟩ := mem_sdiff.mp (hu h₁)
        exact hn (mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hv,hr⟩)))
      · exact hfree _ h₁ _ h₂
    · rw [card_insert_of_notMem hxu, Nat.succ_mul, ← card_sdiff_add_card_eq_card hw]
      exact Nat.add_le_add hcard hwc

private theorem initial {n : ℕ} (h : n ≤ S.card) :
    ∃ P ⊆ S, P.card = n ∧ ∀ x ∈ P, ∀ y ∈ S, y ≤ x → y ∈ P := by
  induction n generalizing S with
  | zero => exact ⟨∅, by simp⟩
  | succ n ih =>
    have hs : S.Nonempty := card_pos.mp (by omega)
    let x := S.min' hs
    have hx : x ∈ S := S.min'_mem hs
    obtain ⟨P,hp,hc,hinit⟩ := ih (S := S.erase x) (by rw [card_erase_of_mem hx]; omega)
    have hxp : x ∉ P := fun e => notMem_erase _ _ (hp e)
    refine ⟨insert x P, insert_subset hx (hp.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem hxp, hc], ?_⟩
    intro u hu v hv hle
    rcases mem_insert.mp hu with rfl | hu
    · exact mem_insert.mpr (.inl (le_antisymm hle (S.min'_le v hv)))
    by_cases e : v = x
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (hinit u hu v (mem_erase.mpr ⟨e,hv⟩) hle)

theorem early_pivot {R : ℕ → ℕ → Prop} {q : ℕ} (hq : 0 < q)
    (hd : edges S R ≤ S.card * D) (hD : 0 < D) (h : q*D ≤ S.card) :
    ∃ p ∈ S, (S.filter (· ≤ p)).card ≤ q*D ∧ q * deg S R p ≤ S.card := by
  obtain ⟨P,hp,hc,hi⟩ := initial h
  have hn : P.Nonempty := card_pos.mp (hc.symm ▸ Nat.mul_pos hq hD)
  have hsum : ∑ x ∈ P, q * deg S R x ≤ ∑ _x ∈ P, S.card := by
    rw [← mul_sum, sum_const_nat (m := S.card) (fun _ _ => rfl), hc,
      Nat.mul_assoc, Nat.mul_comm D]
    exact Nat.mul_le_mul_left _ ((sum_le_sum_of_subset hp).trans hd)
  obtain ⟨p,hp',hle⟩ := exists_le_of_sum_le hn hsum
  refine ⟨p,hp hp', ?_,hle⟩
  rw [← hc]
  exact card_le_card fun y hy => hi p hp' y (mem_filter.mp hy).1 (mem_filter.mp hy).2

end TruthMines.Results.IrvingNumbers
