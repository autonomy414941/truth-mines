import TruthMines.TripleRendezvous.Discount
import TruthMines.TripleRendezvous.OneTwelfth

/-!
# A subquadratic upper bound for triple rendezvous

Every synchronizing deterministic automaton on `n ≥ 3` states has a word
sending three distinct states to the same state in `O(n √(n log n))` letters.
The alphabet is arbitrary. The finite bound in `triple_rendezvous_subquadratic`
uses a square to express the estimate entirely in natural numbers.
-/

open TruthMines.CernyCubicResetBound Finset

namespace TruthMines.TripleRendezvous

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {T m a : ℕ}

private lemma strong_bound (hs : A.IsSynchronizing) (hc : A.IsStronglyConnected)
    (hn : 3 ≤ Fintype.card Q) (h : NoTriple A T)
    (ha : 0 < a) (hm : 0 < m) (hlog : Fintype.card Q ≤ 2 ^ m)
    (hsize : Fintype.card Q ≤ a^2 * m) :
    T < 37 * Fintype.card Q * a * m := by
  let n := Fintype.card Q
  let D := 16 * a * m
  let b := n * a
  let B := n + n * D + b * (m + 7)
  have hn0 : 0 < n := by unfold n; omega
  have hb : n ≤ b := Nat.le_mul_of_pos_right _ ha
  have hD : 0 < D := by unfold D; positivity
  have hprod : 16 * n^2 ≤ D * b := by
    calc
      _ = 16 * n * n := by ring
      _ ≤ 16 * n * (a^2 * m) := Nat.mul_le_mul_left _ hsize
      _ = D * b := by unfold D b; ring
  obtain ⟨p⟩ := Pricing.prices_exist (D := D) (B := B) hs (hn0.trans_le hb) hlog le_rfl
  obtain ⟨C, opt⟩ := Pricing.exists_optimal p
  by_contra! hbig
  apply opt.obstruction hs hc hn h hlog hb hD hprod
  refine le_trans ?_ hbig
  change B + (2*m+10)*n ≤ 37*n*a*m
  have h1 : n*a ≤ n*a*m := Nat.le_mul_of_pos_right _ hm
  have h2 : n*m ≤ n*a*m := Nat.mul_le_mul_right _ hb
  unfold B D b at *
  linarith

private lemma finite_bound (hs : A.IsSynchronizing) (hn : 3 ≤ Fintype.card Q)
    (ha : 0 < a) (hm : 0 < m) (hlog : Fintype.card Q ≤ 2 ^ m)
    (hsize : Fintype.card Q ≤ a^2 * m) :
    ∃ (w : List α) (y : Q), 3 ≤ #{x | A.eval x w = y} ∧
      w.length ≤ 37 * Fintype.card Q * a * m := by
  have ht : ¬ NoTriple A (37 * Fintype.card Q * a * m) := by
    intro h
    by_cases hsize' : 3 ≤ Fintype.card A.SinkState
    · have hle : Fintype.card A.SinkState ≤ Fintype.card Q :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      have hbound := strong_bound (A.sinkAutomaton_isSynchronizing hs)
        A.sinkAutomaton_isStronglyConnected hsize' h.sink ha hm (hle.trans hlog) (hle.trans hsize)
      exact hbound.not_ge (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ hle)))
    · have hlt := h.small_sink hs hn (by omega)
      exact hlt.not_ge ((show 4 * Fintype.card Q ≤ 37 * Fintype.card Q by omega).trans
        ((Nat.le_mul_of_pos_right _ ha).trans (Nat.le_mul_of_pos_right _ hm)))
  unfold NoTriple at ht
  push Not at ht
  obtain ⟨w, hw, y, hy⟩ := ht
  exact ⟨w, y, hy, hw⟩

private lemma choose_scale {n m : ℕ} (hm : 0 < m) (hle : m ≤ n) :
    ∃ a : ℕ, 0 < a ∧ n ≤ a^2 * m ∧ a^2 * m ≤ 4 * n := by
  have hex : ∃ a : ℕ, n ≤ a^2 * m := by
    refine ⟨n, le_trans ?_ (Nat.le_mul_of_pos_right _ hm)⟩
    rw [sq]
    exact Nat.le_mul_of_pos_right _ (hm.trans_le hle)
  let a := Nat.find hex
  have ha : n ≤ a^2 * m := Nat.find_spec hex
  have hpos : 0 < a := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at ha
    simp at ha
    omega
  refine ⟨a, hpos, ha, ?_⟩
  by_cases he : a = 1
  · rw [he, one_pow, one_mul]
    omega
  have hmin : (a-1)^2 * m < n :=
    lt_of_not_ge (Nat.find_min hex (show a-1 < a by omega))
  calc
    _ ≤ (2 * (a-1))^2 * m :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = 4 * ((a-1)^2 * m) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hmin.le

/-- **Subquadratic triple rendezvous.** In any synchronizing automaton with
`n ≥ 3` states there is a word of length at most `74 n √(n (1 + ⌊log₂ n⌋))`
that sends three distinct states to the same state. -/
theorem triple_rendezvous_subquadratic (A : Automaton Q α)
    (hs : A.IsSynchronizing) (hn : 3 ≤ Fintype.card Q) :
    ∃ (w : List α) (y : Q), 3 ≤ #{x | A.eval x w = y} ∧
      w.length ^ 2 ≤ 74^2 * Fintype.card Q ^ 3 * (Nat.log 2 (Fintype.card Q) + 1) := by
  let n := Fintype.card Q
  let m := Nat.log 2 n + 1
  have hm : 0 < m := Nat.succ_pos _
  have hlog : n ≤ 2 ^ m := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  obtain ⟨a, ha, hsize, hle⟩ := choose_scale hm
    (show m ≤ n from Nat.log_lt_self 2 (show n ≠ 0 by unfold n; omega))
  obtain ⟨w, y, hy, hw⟩ := finite_bound hs hn ha hm hlog hsize
  refine ⟨w, y, hy, (Nat.pow_le_pow_left hw 2).trans ?_⟩
  calc
    (37 * n * a * m)^2 = 37^2 * n^2 * m * (a^2 * m) := by ring
    _ ≤ 37^2 * n^2 * m * (4 * n) := Nat.mul_le_mul_left _ hle
    _ = 74^2 * n^3 * m := by ring

end TruthMines.TripleRendezvous
