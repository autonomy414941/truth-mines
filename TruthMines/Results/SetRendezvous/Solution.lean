module

public import TruthMines.Results.SetRendezvous.Statement
import TruthMines.Core.Automata.Compression
import TruthMines.Results.SetRendezvous.ColumnGrowth
import TruthMines.Results.SetRendezvous.General
import TruthMines.Results.TripleRendezvous.Solution

/-!
# Solutions for k-set rendezvous bounds
-/

open TruthMines.Core.Automata TruthMines.Results.TripleRendezvous Finset

namespace TruthMines.Results.SetRendezvous

public theorem set_rendezvous.{u, v} :
    Claim.set_rendezvous.{u, v} := by
  intro Q α _ _ A hsync k hk hkn
  let n := Fintype.card Q
  let m := Fintype.card A.SinkState
  have hmn : m ≤ n := Fintype.card_subtype_le _
  have hs := A.sinkAutomaton_isSynchronizing hsync
  by_cases hm : k ≤ m
  · obtain ⟨w, x, hw, hx⟩ := connected hs A.sinkAutomaton_isStronglyConnected hk hm
    refine ⟨w, x.val, hw.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hmn) ?_), hx.trans ?_⟩
    · exact Nat.add_le_add_right (Nat.add_le_add_right hmn _) _
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro q hq
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [← A.sinkAutomaton_eval_val, (mem_filter.mp hq).2]
  obtain ⟨w, x, hw, hx⟩ := small_sink hsync hkn hm
  exact ⟨w, x, hw.trans (Nat.mul_le_mul_left _ (by omega)), hx⟩

namespace Column

private def allowance (n r : ℕ) := r*n*(49*n + 50*r + 3550)

private lemma allowance_mono {m n j k : ℕ} (hm : m ≤ n) (hj : j ≤ k) :
    allowance m j ≤ allowance n k :=
  Nat.mul_le_mul (Nat.mul_le_mul hj hm) (by omega)

private lemma charge (n r : ℕ) {i d : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 4)
    (hd : d ≤ i * price n (r+3)) :
    allowance n r + 300*d ≤ allowance n (r+i) := by
  have hp : 300 * price n (r+3) ≤ 49*(n*n) + 100*(n*(r+3)) + 3300*n := by
    unfold price
    omega
  unfold allowance
  interval_cases i <;> linarith

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}

private lemma from_triple (hsync : A.IsSynchronizing) (hsc : A.IsStronglyConnected)
    {k : ℕ} (hk : 3 ≤ k) (hn : 300 ≤ Fintype.card Q)
    (hsmall : 3*k ≤ 2*Fintype.card Q)
    {v : List α} {x : Q} (hx : 3 ≤ #(fiber A v x)) :
    ∃ (w : List α) (y : Q), k ≤ #(fiber A w y) ∧
      300*w.length ≤ allowance (Fintype.card Q) k + 300*v.length := by
  let n := Fintype.card Q
  let good := fun r => ∃ (w : List α) (y : Q), r+3 ≤ #(fiber A w y) ∧
    300*w.length ≤ allowance n r + 300*v.length
  have hg : good 0 := ⟨v, x, hx, by simp [allowance]⟩
  classical
  let S := (range (k+1)).filter good
  have hS : S.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), hg⟩⟩
  let r := S.max' hS
  have hr : r ≤ k := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (S.max'_mem hS)).1)
  obtain ⟨w, y, hy, hw⟩ := (mem_filter.mp (S.max'_mem hS)).2
  change r+3 ≤ #(fiber A w y) at hy
  change 300*w.length ≤ allowance n r + 300*v.length at hw
  by_cases he : k ≤ r+3
  · exact ⟨w, y, he.trans hy, hw.trans (Nat.add_le_add_right (allowance_mono le_rfl hr) _)⟩
  obtain ⟨i, u, p, hi, hi', hu, hp⟩ := grow_four hsync hsc hn (by omega) hy
  have hc := charge n r hi hi' hu
  have hg' : good (r+i) := by
    refine ⟨w ++ u, p, by omega, ?_⟩
    rw [List.length_append]
    omega
  have hle : r+i ≤ k := by omega
  have hm := S.le_max' (r+i) (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), hg'⟩)
  change r+i ≤ r at hm
  omega

private lemma connected (hsync : A.IsSynchronizing) (hsc : A.IsStronglyConnected)
    {k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ Fintype.card Q) :
    ∃ (w : List α) (y : Q) (b : ℕ), k ≤ #(fiber A w y) ∧
      300*w.length ≤ allowance (Fintype.card Q) k + 300*b ∧
      b^2 ≤ 74^2 * Fintype.card Q ^ 3 * (Nat.log 2 (Fintype.card Q) + 1) := by
  let n := Fintype.card Q
  have hn : 3 ≤ n := hk.trans hkn
  let : Nonempty Q := Fintype.card_pos_iff.mp (by change 0 < n; omega)
  by_cases hsize : 300 ≤ n
  · by_cases hs : 3*k ≤ 2*n
    · obtain ⟨v, x, hx, hv⟩ := triple_rendezvous_subquadratic A hsync (hk.trans hkn)
      obtain ⟨w, y, hy, hw⟩ := from_triple hsync hsc hk hsize hs (v := v) (x := x) hx
      exact ⟨w, y, v.length, hy, hw, hv⟩
    obtain ⟨w, hw, y, hy⟩ := A.exists_resetWord_of_isSynchronizing hsync
    refine ⟨w, y, 0, by simpa [fiber, hy] using hkn, ?_, by simp⟩
    have hr : 6*w.length ≤ n^3 := by
      rw [hw]
      exact (A.six_mul_resetThreshold_le_cube_sub hsync).trans (Nat.sub_le _ _)
    have h₁ := Nat.mul_le_mul_left n (le_of_not_ge hs)
    have h₂ := Nat.mul_le_mul_left k (le_of_not_ge hs)
    have h₃ : 50*n*n ≤ k*(49*n+50*k+3550) := by
      linarith only [h₁, h₂, Nat.zero_le (k*n), Nat.zero_le k]
    change 300*w.length ≤ allowance n k + _
    unfold allowance
    linarith only [hr, Nat.mul_le_mul_left n h₃]
  obtain ⟨w, y, hw, hy⟩ := set_rendezvous hsync hk hkn
  refine ⟨w, y, 0, hy, ?_, by simp⟩
  change 6*w.length ≤ k*n*(n+k+5) at hw
  change 300*w.length ≤ allowance n k + _
  unfold allowance
  have := Nat.mul_le_mul_left (k*n) (show 50*(n+k+5) ≤ 49*n+50*k+3550 by omega)
  linarith only [hw, this]

end Column

public theorem set_rendezvous_below_one_sixth.{u, v} :
    Claim.set_rendezvous_below_one_sixth.{u, v} := by
  intro Q α _ _ A hsync k hk hkn
  have hm : Fintype.card A.SinkState ≤ Fintype.card Q := Fintype.card_subtype_le _
  by_cases h : k ≤ Fintype.card A.SinkState
  · obtain ⟨w, y, b, hy, hw, hb⟩ := Column.connected (A.sinkAutomaton_isSynchronizing hsync)
      A.sinkAutomaton_isStronglyConnected hk h
    refine ⟨w, y.val, b, hy.trans ?_,
      hw.trans (Nat.add_le_add_right (Column.allowance_mono hm le_rfl) _), hb.trans ?_⟩
    · apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro q hq
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [← A.sinkAutomaton_eval_val, Column.mem_fiber.mp hq]
    · exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _))
        (Nat.add_le_add_right (Nat.log_mono_right hm) _)
  obtain ⟨w, y, hw, hy⟩ := small_sink hsync hkn h
  refine ⟨w, y, 0, hy, ?_, by simp⟩
  have := Nat.mul_le_mul_left (k * Fintype.card Q)
    (show 50*(k+6) ≤ 49*Fintype.card Q + 50*k + 3550 by omega)
  linarith only [hw, this]

end TruthMines.Results.SetRendezvous
