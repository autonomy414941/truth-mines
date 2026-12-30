module

public import TruthMines.Results.TripleRendezvous.CellCovers

/-!
# Bounding the increases in cell prices

Read a word from right to left, pulling back every cell at each letter.
The sum of all positive price increments must pay for any decreases,
since the initial cover minimizes cost. At a cell where an increment is
possible, choose an endpoint. Each of its many neighbors gives a short
prefix that makes the cell lose at least its entire surcharge. Summing
over those choices bounds the next increment using slightly longer words.
-/

@[expose] public section

open TruthMines.Core.Automata Finset

open TruthMines.Core.Automata.SubsetReset

namespace TruthMines.Results.TripleRendezvous.Pricing

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {B D b T : ℕ} {C : Finset (Finset Q)}

namespace Prices

variable (p : Prices A B D b)

/-- Increase and decrease refer to the current cell, which may already
be the preimage of a cell in the original cover. -/
noncomputable def rise (F : Finset Q) (a : α) : ℚ :=
  max (p.cost (A.preimage F [a]) - p.cost F) 0

noncomputable def drop (F : Finset Q) (u : List α) : ℚ :=
  max (p.cost F - p.cost (A.preimage F u)) 0

lemma drop_nonneg (F : Finset Q) (u : List α) : 0 ≤ p.drop F u := le_max_right _ _

/-- Gross increases for one initial cell, counting each letter separately. -/
noncomputable def gains (F : Finset Q) : List α → ℚ
  | [] => 0
  | a :: w => gains F w + p.rise (A.preimage F w) a

noncomputable def gross (C : Finset (Finset Q)) (w : List α) : ℚ :=
  ∑ F ∈ C, p.gains F w

@[simp] lemma gross_nil (C : Finset (Finset Q)) : p.gross C [] = 0 := by
  simp [gross, gains]

lemma gross_cons (C : Finset (Finset Q)) (a : α) (w : List α) :
    p.gross C (a :: w) = p.gross C w + ∑ F ∈ C, p.rise (A.preimage F w) a := by
  simp [gross, gains, sum_add_distrib]

private lemma cost_le_gains (F : Finset Q) (w : List α) :
    p.cost (A.preimage F w) ≤ p.cost F + p.gains F w := by
  induction w with
  | nil => simp [gains]
  | cons a w ih =>
    rw [gains, ← List.singleton_append, Automaton.preimage_append]
    unfold rise
    linarith [le_max_left (p.cost (A.preimage (A.preimage F w) [a]) - p.cost (A.preimage F w)) 0]

private lemma gains_mono (F : Finset Q) (u w : List α) :
    p.gains F w ≤ p.gains F (u ++ w) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [List.cons_append, gains]
    exact ih.trans (le_add_of_nonneg_right (le_max_right _ _))

/-- The sum of the final cost and the drop from any intermediate point
is the larger of the two costs. Both are bounded by initial cost plus gains. -/
lemma account (F : Finset Q) (u w : List α) :
    p.cost (A.preimage F (u ++ w)) + p.drop (A.preimage F w) u ≤
      p.cost F + p.gains F (u ++ w) := by
  have h₁ := p.cost_le_gains F (u ++ w)
  have h₂ := (p.cost_le_gains F w).trans (add_le_add le_rfl (p.gains_mono F u w))
  unfold drop
  rw [← Automaton.preimage_append, add_max]
  exact max_le (by linarith) (by linarith)

/-- A positive increment is possible only at a high-degree pair. -/
private lemma payer (hs : A.IsSynchronizing) {F : Finset Q} (hF : F.card ≤ 2)
    {a : α} (ha : 0 < p.rise F a) :
    (b : ℚ) * p.rise F a ≤ 1 + p.fee (time A F) ∧
    ∃ x ∈ F, D ≤ A.mergeDeg B x := by
  have hi : p.cost F < p.cost (A.preimage F [a]) := by
    exact sub_pos.mp (lt_of_not_ge (fun h => ha.not_ge (max_le h le_rfl)))
  have hnew : (A.preimage F [a]).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro he
    rw [he, cost_empty] at hi
    exact hi.not_ge (p.cost_nonneg _)
  obtain ⟨z, hz⟩ := hnew
  have hne : F.Nonempty := ⟨_, A.mem_preimage.mp hz⟩
  have hne' : (A.preimage F [a]).Nonempty := ⟨z, hz⟩
  rw [p.cost_of_nonempty hne, p.cost_of_nonempty hne'] at hi
  have hfee := lt_of_add_lt_add_left hi
  obtain ⟨hstep, hdeg⟩ := p.step (time_pull hs F [a]) hfee
  constructor
  · rw [rise, p.cost_of_nonempty hne', p.cost_of_nonempty hne,
      add_sub_add_left_eq_sub, max_eq_left (sub_pos.mpr hfee).le]
    exact hstep
  · have hpos := card_pos.mpr hne
    rcases (show F.card = 1 ∨ F.card = 2 by omega) with h1 | h2
    · obtain ⟨x, rfl⟩ := card_eq_one.mp h1
      have htime := time_pull hs {x} [a]
      rw [time_singleton, List.length_singleton, zero_add] at htime
      have hn : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr ⟨x⟩
      rw [p.cheap (htime.trans hn)] at hfee
      exact (hfee.not_ge (p.nonneg _)).elim
    · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp h2
      exact ⟨x, by simp, hdeg x y hxy rfl⟩

/-- Steering a double to each neighbor pays for the surcharge with
multiplicity at least `D`. The words `u y` are common to all cells. -/
lemma charge (hs : A.IsSynchronizing) {F : Finset Q} (hF : F.card ≤ 2) (a : α)
    (u : Q → List α) (hu : ∀ y, (u y).length ≤ Fintype.card Q ∧
      ∀ x ∈ A.mergeNeighbors B y, x ∉ A.image univ (u y)) :
    (D : ℚ) * b * p.rise F a ≤ D + ∑ y, p.drop F (u y) := by
  by_cases hr : 0 < p.rise F a
  · obtain ⟨hstep, x, hx, hd⟩ := p.payer hs hF hr
    have pay (y) (hy : y ∈ A.mergeNeighbors B x) :
        p.fee (time A F) ≤ p.drop F (u y) := by
      have hm := (hu y).2 x (A.mem_mergeNeighbors_symm.mp hy)
      have ht := (time_of_miss hF hx hm).trans (hu y).1
      refine le_trans ?_ (le_max_left _ _)
      rw [p.cost_of_nonempty ⟨x, hx⟩]
      by_cases he : A.preimage F (u y) = ∅
      · rw [he, cost_empty]
        linarith [Nat.cast_nonneg (α := ℚ) (Fintype.card Q)]
      · rw [p.cost_of_nonempty (nonempty_iff_ne_empty.mpr he), p.cheap ht]
        linarith
    have hsum : (D : ℚ) * p.fee (time A F) ≤ ∑ y, p.drop F (u y) := by
      have h := (sum_le_sum pay).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun y _ _ => p.drop_nonneg F (u y)))
      rw [sum_const, nsmul_eq_mul] at h
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (p.nonneg _)).trans h
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℚ) ≤ D)).trans
      (by rw [mul_add, mul_one]; exact add_le_add le_rfl hsum)
  · have hz : p.rise F a = 0 := le_antisymm (le_of_not_gt hr) (le_max_right _ _)
    rw [hz, mul_zero]
    exact add_nonneg (by positivity) (sum_nonneg fun y _ => p.drop_nonneg _ _)

end Prices

namespace Optimal

variable {p : Prices A B D b} (opt : Optimal p C)
include opt

/-- The initial cost was minimal, so gross increases also pay for
decreases measured from any intermediate partition of the word. -/
lemma drops (hs : A.IsSynchronizing) (h : NoTriple A T)
    {u w : List α} (hw : B + (u ++ w).length ≤ T) :
    ∑ F ∈ C, p.drop (A.preimage F w) u ≤ p.gross C (u ++ w) := by
  have ha := sum_le_sum (s := C) (fun F _ => p.account F u w)
  rw [sum_add_distrib, sum_add_distrib] at ha
  unfold Prices.gross
  linarith [opt.pull_cost hs h hw]

/-- At least one short word has large gross increases, because it can
erase a whole cell of the minimizing cover. -/
lemma large_gross (hs : A.IsSynchronizing) (hc : A.IsStronglyConnected)
    (hn : 3 ≤ Fintype.card Q) (h : NoTriple A T) (ht : B + 2 * Fintype.card Q ≤ T) :
    ∃ w : List α, w.length ≤ 2 * Fintype.card Q ∧
      64 * (Fintype.card Q : ℚ) ≤ p.gross C w := by
  obtain ⟨x⟩ : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨F, hF, _⟩ := opt.covers x
  obtain ⟨u, hu, he⟩ := avoid_cell hs hc hn h ht (opt.valid _ hF).2
  have hdrop := opt.drops hs h (u := u) (w := []) (by simp; omega)
  simp only [Automaton.preimage_nil, List.append_nil] at hdrop
  have hsingle := single_le_sum (f := fun S => p.drop S u)
    (fun S _ => p.drop_nonneg S u) hF
  refine ⟨u, hu, le_trans ?_ (hsingle.trans hdrop)⟩
  rw [Prices.drop, he, Prices.cost_empty, sub_zero]
  exact (p.cost_base (opt.valid _ hF).1).trans (le_max_left _ _)

/-- The next increment is controlled by the bound on gross increases
for words extended on the left by at most `n` letters. -/
lemma step (hs : A.IsSynchronizing) (hc : A.IsStronglyConnected)
    (hn : 3 ≤ Fintype.card Q) (h : NoTriple A T)
    (w : List α) (hw : B + w.length + Fintype.card Q ≤ T)
    (a : α) {M : ℚ}
    (hm : ∀ u : List α, u.length ≤ Fintype.card Q → p.gross C (u ++ w) ≤ M) :
    (D : ℚ) * b * (p.gross C (a :: w) - p.gross C w) ≤
      Fintype.card Q * (D + M : ℚ) := by
  choose u hu using omit_neighbors hs hc hn h (show B + Fintype.card Q ≤ T by omega)
  have hsum := sum_le_sum (s := C) fun F hF =>
    p.charge hs (opt.small_pull hs h (w := w) (by omega) hF) a u hu
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm] at hsum
  have hbound (y : Q) : ∑ F ∈ C, p.drop (A.preimage F w) (u y) ≤ M :=
    (opt.drops hs h (by rw [List.length_append]; have := (hu y).1; omega)).trans (hm _ (hu y).1)
  have hall := sum_le_sum (s := univ) (fun y _ => hbound y)
  rw [sum_const, card_univ, nsmul_eq_mul] at hall
  rw [Prices.gross_cons, add_sub_cancel_left, mul_add]
  exact hsum.trans (add_le_add
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (opt.card (by omega))) (by positivity)) hall)

/-- A starting estimate for the induction on the length budget. -/
lemma crude (hn : 0 < Fintype.card Q) (w : List α) (a : α) :
    p.gross C (a :: w) - p.gross C w ≤ 128 * (Fintype.card Q : ℚ)^2 := by
  rw [Prices.gross_cons, add_sub_cancel_left]
  refine (sum_le_sum (s := C) (g := fun _ => 128 * (Fintype.card Q : ℚ))
    (fun F _ => max_le ((sub_le_self _ (p.cost_nonneg _)).trans (p.cost_le _)) (by positivity))).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hc : (C.card : ℚ) ≤ Fintype.card Q := Nat.cast_le.mpr (opt.card hn)
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (by linarith)

end Optimal

end TruthMines.Results.TripleRendezvous.Pricing
