import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# The `n`-Queens Completion Problem and Completion Threshold `qc(n)`

On an `n × n` chessboard `{0, ..., n - 1} × {0, ..., n - 1}`, two squares `(r, c)` and `(r', c')`
attack each other as chess queens if they share a row (`r = r'`), column (`c = c'`), diagonal
(`c - r = c' - r'`), or anti-diagonal (`r + c = r' + c'`).

* A **partial `n`-queens configuration** is a finite subset `Q' ⊆ {0, ..., n - 1}²` of pairwise
  non-attacking squares.
* A **full `n`-queens configuration** is a partial `n`-queens configuration of cardinality `n`.
* A partial `n`-queens configuration `Q'` is **completable** if there exists a full `n`-queens
  configuration `Q` with `Q' ⊆ Q` (equivalently, a disjoint set `U` such that `Q' ∪ U` is a full
  `n`-queens configuration).
* Following Glock, Munhá Correia, Sudakov, and Vukadinović (2022) and Nielsen (`arXiv:2606.24400`,
  June 2026), the **`n`-queens completion threshold** `queensCompletionThreshold n` (`qc(n)`) is
  the largest integer `k < n` such that every partial `n`-queens configuration of cardinality at
  most `k` is completable.

This module formalizes these core definitions, proves the disjoint-extension equivalence and the
unconditional uncompletable-witness upper bound `queensCompletionThreshold n < Q'.card`, and
certifies small-board sanity checks (`queensCompletionThreshold 4 = 0` and
`1 ≤ queensCompletionThreshold 5`).
-/

set_option autoImplicit false

namespace TruthMines.QueensCompletionThreshold

/-- Two board positions `u, v ∈ ℕ × ℕ` attack each other as chess queens if they lie on the same
row, column, diagonal (`c - r`), or anti-diagonal (`r + c`). -/
def QueensAttack (u v : ℕ × ℕ) : Prop :=
  u.1 = v.1 ∨ u.2 = v.2 ∨
    (u.2 : ℤ) - (u.1 : ℤ) = (v.2 : ℤ) - (v.1 : ℤ) ∨
    u.1 + u.2 = v.1 + v.2

instance instDecidableQueensAttack (u v : ℕ × ℕ) : Decidable (QueensAttack u v) := by
  unfold QueensAttack
  infer_instance

theorem queensAttack_symm {u v : ℕ × ℕ} (h : QueensAttack u v) : QueensAttack v u := by
  rcases h with h | h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inr (Or.inr h.symm))

/-- A finite set `Q` of board squares is a partial `n`-queens configuration if every square lies
in `{0, ..., n - 1} × {0, ..., n - 1}` and distinct squares do not attack each other. -/
def IsPartialQueensConfig (n : ℕ) (Q : Finset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ Q, p.1 < n ∧ p.2 < n) ∧
    ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → ¬ QueensAttack p q

instance instDecidableIsPartialQueensConfig (n : ℕ) (Q : Finset (ℕ × ℕ)) :
    Decidable (IsPartialQueensConfig n Q) := by
  unfold IsPartialQueensConfig
  infer_instance

/-- A full `n`-queens configuration is a partial `n`-queens configuration of size `n`. -/
def IsFullQueensConfig (n : ℕ) (Q : Finset (ℕ × ℕ)) : Prop :=
  IsPartialQueensConfig n Q ∧ Q.card = n

instance instDecidableIsFullQueensConfig (n : ℕ) (Q : Finset (ℕ × ℕ)) :
    Decidable (IsFullQueensConfig n Q) := by
  unfold IsFullQueensConfig
  infer_instance

theorem isPartialQueensConfig_empty (n : ℕ) : IsPartialQueensConfig n ∅ := by
  refine ⟨?_, ?_⟩
  · intro p hp
    exact False.elim (Finset.notMem_empty p hp)
  · intro p hp
    exact False.elim (Finset.notMem_empty p hp)

theorem isPartialQueensConfig_subset {n : ℕ} {Q' Q : Finset (ℕ × ℕ)}
    (hQ : IsPartialQueensConfig n Q) (hsub : Q' ⊆ Q) :
    IsPartialQueensConfig n Q' := by
  refine ⟨fun p hp => hQ.1 p (hsub hp), ?_⟩
  intro p hp q hq hpq
  exact hQ.2 p (hsub hp) q (hsub hq) hpq

theorem card_le_of_isPartialQueensConfig {n : ℕ} {Q : Finset (ℕ × ℕ)}
    (hQ : IsPartialQueensConfig n Q) : Q.card ≤ n := by
  have hinj : Set.InjOn Prod.fst (Q : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    by_contra hne
    exact hQ.2 p hp q hq hne (Or.inl heq)
  have himg : Q.image Prod.fst ⊆ Finset.range n := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
    exact Finset.mem_range.mpr (hQ.1 p hp).1
  calc
    Q.card = (Q.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range n).card := Finset.card_le_card himg
    _ = n := Finset.card_range n

/-- A partial configuration `Q'` is completable on an `n × n` board if it extends to a full
`n`-queens configuration `Q`. -/
def IsCompletableQueensConfig (n : ℕ) (Q' : Finset (ℕ × ℕ)) : Prop :=
  ∃ Q : Finset (ℕ × ℕ), Q' ⊆ Q ∧ IsFullQueensConfig n Q

/-- Equivalently, `Q'` is completable if and only if there exists a disjoint set `U` of additional
queens such that `Q' ∪ U` is a full `n`-queens configuration. -/
theorem isCompletableQueensConfig_iff_exists_disjoint (n : ℕ) (Q' : Finset (ℕ × ℕ)) :
    IsCompletableQueensConfig n Q' ↔
      ∃ U : Finset (ℕ × ℕ), Disjoint Q' U ∧ IsFullQueensConfig n (Q' ∪ U) := by
  constructor
  · rintro ⟨Q, hsub, hfull⟩
    refine ⟨Q \ Q', Finset.disjoint_sdiff, ?_⟩
    simpa [Finset.union_sdiff_of_subset hsub] using hfull
  · rintro ⟨U, _, hfull⟩
    exact ⟨Q' ∪ U, Finset.subset_union_left, hfull⟩

/-- Every partial `n`-queens configuration of cardinality at most `k` is completable. -/
def AllPartialConfigsCompletableUpTo (n k : ℕ) : Prop :=
  ∀ Q' : Finset (ℕ × ℕ), IsPartialQueensConfig n Q' → Q'.card ≤ k →
    IsCompletableQueensConfig n Q'

/-- The **`n`-queens completion threshold** `qc(n)`: the supremum (maximum for `n ≥ 4`) of all
integers `k < n` such that every partial `n`-queens configuration of size `≤ k` can be completed
to a full `n`-queens configuration. -/
noncomputable def queensCompletionThreshold (n : ℕ) : ℕ :=
  sSup { k : ℕ | k < n ∧ AllPartialConfigsCompletableUpTo n k }

theorem bddAbove_completionThresholdSet (n : ℕ) :
    BddAbove { k : ℕ | k < n ∧ AllPartialConfigsCompletableUpTo n k } :=
  ⟨n, fun _ hk => Nat.le_of_lt hk.1⟩

/-- Fundamental witness principle: any uncompletable partial `n`-queens configuration `Q'` of
positive cardinality strictly bounds `queensCompletionThreshold n < Q'.card`. -/
theorem queensCompletionThreshold_lt_of_not_completable {n : ℕ} {Q' : Finset (ℕ × ℕ)}
    (hpart : IsPartialQueensConfig n Q') (hpos : 0 < Q'.card)
    (hnot : ¬ IsCompletableQueensConfig n Q') :
    queensCompletionThreshold n < Q'.card := by
  have hub : ∀ k ∈ { k : ℕ | k < n ∧ AllPartialConfigsCompletableUpTo n k },
      k ≤ Q'.card - 1 := by
    intro k hk
    by_contra hgt
    have hle : Q'.card ≤ k := by omega
    exact hnot (hk.2 Q' hpart hle)
  have hsup : queensCompletionThreshold n ≤ Q'.card - 1 := by
    unfold queensCompletionThreshold
    rcases Set.eq_empty_or_nonempty
        { k : ℕ | k < n ∧ AllPartialConfigsCompletableUpTo n k } with hemp | hne
    · simp [hemp]
    · exact csSup_le hne hub
  omega

/-- Dual lower-bound principle: if `k < n` and every partial `n`-queens configuration of size
at most `k` is completable, then `k ≤ queensCompletionThreshold n`. -/
theorem le_queensCompletionThreshold {n k : ℕ} (hkn : k < n)
    (hall : AllPartialConfigsCompletableUpTo n k) :
    k ≤ queensCompletionThreshold n :=
  le_csSup (bddAbove_completionThresholdSet n) ⟨hkn, hall⟩

/-! ### Small-board sanity checks (`n = 4` and `n = 5`) -/

/-- Standard full `4`-queens configuration `{(0, 1), (1, 3), (2, 0), (3, 2)}`. -/
def standardFourQueens : Finset (ℕ × ℕ) :=
  {(0, 1), (1, 3), (2, 0), (3, 2)}

theorem isFullQueensConfig_standardFourQueens :
    IsFullQueensConfig 4 standardFourQueens := by
  decide

/-- On the `4 × 4` board, placing a single queen in the corner `(0, 0)` is uncompletable, while
`standardFourQueens` completes the empty configuration; hence `qc(4) = 0`. -/
theorem not_completable_corner_four :
    ¬ IsCompletableQueensConfig 4 {(0, 0)} := by
  rintro ⟨Q, hsub, hpart, hcard⟩
  have hzero : (0, 0) ∈ Q := hsub (Finset.mem_singleton_self _)
  have hinj : Set.InjOn Prod.fst (Q : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    by_contra hne
    exact hpart.2 p hp q hq hne (Or.inl heq)
  have himg_sub : Q.image Prod.fst ⊆ Finset.range 4 := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
    exact Finset.mem_range.mpr (hpart.1 p hp).1
  have himg_eq : Q.image Prod.fst = Finset.range 4 :=
    Finset.eq_of_subset_of_card_le himg_sub (by
      rw [Finset.card_image_of_injOn hinj, hcard, Finset.card_range])
  have hrow : ∀ r < 4, ∃ c < 4, (r, c) ∈ Q := by
    intro r hr
    have hrmem : r ∈ Q.image Prod.fst := by rw [himg_eq]; exact Finset.mem_range.mpr hr
    rcases Finset.mem_image.mp hrmem with ⟨⟨r', c⟩, hmem, hr'⟩
    dsimp at hr'
    rw [hr'] at hmem
    exact ⟨c, (hpart.1 (r, c) hmem).2, hmem⟩
  rcases hrow 1 (by omega) with ⟨c_one, hc_one_lt, hm_one⟩
  rcases hrow 2 (by omega) with ⟨c_two, hc_two_lt, hm_two⟩
  rcases hrow 3 (by omega) with ⟨c_three, hc_three_lt, hm_three⟩
  have h_zero_one := hpart.2 (0, 0) hzero (1, c_one) hm_one (by simp)
  have h_zero_two := hpart.2 (0, 0) hzero (2, c_two) hm_two (by simp)
  have h_zero_three := hpart.2 (0, 0) hzero (3, c_three) hm_three (by simp)
  have h_one_two := hpart.2 (1, c_one) hm_one (2, c_two) hm_two (by simp)
  have h_one_three := hpart.2 (1, c_one) hm_one (3, c_three) hm_three (by simp)
  have h_two_three := hpart.2 (2, c_two) hm_two (3, c_three) hm_three (by simp)
  unfold QueensAttack at h_zero_one h_zero_two h_zero_three h_one_two h_one_three h_two_three
  dsimp at h_zero_one h_zero_two h_zero_three h_one_two h_one_three h_two_three
  omega

theorem queensCompletionThreshold_four : queensCompletionThreshold 4 = 0 := by
  have hlt : queensCompletionThreshold 4 < ({(0, 0)} : Finset (ℕ × ℕ)).card :=
    queensCompletionThreshold_lt_of_not_completable (by decide) (by decide)
      not_completable_corner_four
  simpa using Nat.lt_one_iff.mp hlt

/-- On the `5 × 5` board, every single-queen placement `(r, c)` can be completed to a full
`5`-queens configuration (e.g., via a cyclic modular knight solution `{((r + i) % 5, (c + 2*i) % 5)}`),
certifying `1 ≤ qc(5)`. -/
private def fiveKnightCompletion (r c : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range 5).image (fun i => ((r + i) % 5, (c + 2 * i) % 5))

private theorem five_single_square_completable :
    ∀ r < 5, ∀ c < 5,
      {(r, c)} ⊆ fiveKnightCompletion r c ∧ IsFullQueensConfig 5 (fiveKnightCompletion r c) := by
  decide

theorem one_le_queensCompletionThreshold_five : 1 ≤ queensCompletionThreshold 5 := by
  apply le_queensCompletionThreshold (by omega)
  intro Q' hpart hcard
  rcases Nat.eq_zero_or_pos Q'.card with hzero | hpos
  · rw [Finset.card_eq_zero.mp hzero]
    exact ⟨fiveKnightCompletion 0 0, Finset.empty_subset _,
      (five_single_square_completable 0 (by omega) 0 (by omega)).2⟩
  · have hcard_one : Q'.card = 1 := by omega
    rcases Finset.card_eq_one.mp hcard_one with ⟨⟨r, c⟩, rfl⟩
    have hrc := hpart.1 (r, c) (Finset.mem_singleton_self _)
    rcases five_single_square_completable r hrc.1 c hrc.2 with ⟨hsub, hfull⟩
    exact ⟨fiveKnightCompletion r c, hsub, hfull⟩

end TruthMines.QueensCompletionThreshold
