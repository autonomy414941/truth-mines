import TruthMines.Core.Automata.Compression
import TruthMines.SetRendezvous.Capacity

/-!
# An unconditional bound for synchronizing some k states

We charge for each unit of growth, with the charge increasing linearly
in the current fiber size. Starting with a pair pays for up to two units
of overshoot. For general automata the argument runs inside the sink
component when it has room for `k` states.
-/

open TruthMines.Core.Automata Finset

namespace TruthMines.SetRendezvous

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}

private lemma first_pair (hsync : A.IsSynchronizing) (hn : 2 ≤ Fintype.card Q) :
    ∃ (w : List α) (x : Q), w.length = 1 ∧ 2 ≤ #{q | A.eval q w = x} := by
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp (show 1 < #(univ : Finset Q) by simpa)
  obtain ⟨w, _, hw⟩ := hsync
  have he := (hw p).trans (hw q).symm
  clear hw hp hq
  induction w generalizing p q with
  | nil => exact absurd he hpq
  | cons a w ih =>
    by_cases h : A.step p a = A.step q a
    · refine ⟨[a], A.step q a, rfl, ?_⟩
      rw [← card_pair hpq]
      apply card_le_card
      intro z hz
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_insert.mp hz with rfl | hz
      · exact h
      · rw [mem_singleton.mp hz]
        rfl
    · exact ih _ _ h he

/-- At fiber size `r+2`, the budget after steering is a multiple of this unit. -/
private def unitCost (n r : ℕ) := n * (n + 2*r) / 6 + 1

private lemma enough (n r : ℕ) (hr : r+2 < n) :
    n*(r+2) + (n*(n-1) - 2*unitCost n r) + (n*(n-1) - 4*unitCost n r) < n*n := by
  have hlo : n*(n+2*r) < 6*unitCost n r := by unfold unitCost; omega
  have hu : n*(n-1) + n = n*n := by
    rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel (by nlinarith : n ≤ n*n)]
  have h₁ : n*n + n*r < 6*unitCost n r := by nlinarith
  have h₂ : n*(r+1) < 2*unitCost n r := by
    have := Nat.mul_le_mul_left n (show 3*(r+1) ≤ n+2*r by omega)
    nlinarith
  have h₃ := Nat.mul_lt_mul_of_pos_left hr (show 0 < n by omega)
  rw [mul_add n r 2, mul_two] at h₃ ⊢
  rw [mul_add n r 1, mul_one] at h₂
  omega

private def budget (n r : ℕ) := r * n * (n + r + 5)

/-- The last jump may pass the goal by two. Only a jump of size three can
use the entire budget, and it has enough slack to cover the first letter. -/
private lemma charge {n r i d : ℕ} (hn : 3 ≤ n) (hi : 1 ≤ i) (hi' : i ≤ 3)
    (hd : d ≤ n-1 + i * unitCost n r) :
    budget n r + 6*d + (if i = 3 then 6 else 0) ≤ budget n (r+i) := by
  have ht : 6*unitCost n r ≤ n*(n+2*r) + 6 := by unfold unitCost; omega
  have hsub : n-1 + 1 = n := by omega
  unfold budget
  interval_cases i <;> norm_num <;> linarith

private lemma connected (hsync : A.IsSynchronizing) (hsc : A.IsStronglyConnected)
    {k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ Fintype.card Q) :
    ∃ (w : List α) (x : Q), 6*w.length ≤ budget (Fintype.card Q) k ∧
      k ≤ #{q | A.eval q w = x} := by
  let n := Fintype.card Q
  have hn : 3 ≤ n := hk.trans hkn
  -- Maximize the paid-for gain beyond the initial pair.
  let good (r : ℕ) := ∃ (w : List α) (x : Q), 6*w.length ≤ budget n r + 6 ∧
    r+2 ≤ #{q | A.eval q w = x}
  have hg : good 0 := by
    obtain ⟨w, x, hw, hx⟩ := first_pair hsync (by omega)
    exact ⟨w, x, by simp [hw, budget], hx⟩
  classical
  let S := (range (k-2)).filter good
  have hS : S.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), hg⟩⟩
  let r := S.max' hS
  have hr : r < k-2 := mem_range.mp (mem_filter.mp (S.max'_mem hS)).1
  obtain ⟨w, x, hw, hx⟩ := (mem_filter.mp (S.max'_mem hS)).2
  change 6*w.length ≤ budget n r + 6 at hw
  change r+2 ≤ _ at hx
  have hrn : r+2 < n := by omega
  have h3 : n*(n-1) ≤ 2*(3*unitCost n r) := by
    have h := Nat.mul_le_mul_left n (show n-1 ≤ n+2*r by omega)
    unfold unitCost
    omega
  obtain ⟨i, u, p, hi, hi', hu, hp⟩ := grow (t := fun i => i*unitCost n r)
    hsync hsc hx h3 (by simpa [← mul_assoc] using enough n r hrn)
  have hc := charge hn hi hi' hu
  by_cases hj : r+i < k-2
  · have hnext : good (r+i) := by
      refine ⟨w ++ u, p, ?_, by omega⟩
      rw [List.length_append]
      omega
    have := S.le_max' (r+i) (mem_filter.mpr ⟨mem_range.mpr hj, hnext⟩)
    change r+i ≤ r at this
    omega
  refine ⟨w ++ u, p, ?_, by omega⟩
  change 6*(w ++ u).length ≤ budget n k
  rw [List.length_append]
  by_cases he : i = 3
  · rw [ite_eq_left he] at hc
    have hle : r+i ≤ k := by omega
    have hb : budget n (r+i) ≤ budget n k :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hle) (by omega)
    omega
  have hle : r+i+1 ≤ k := by omega
  have hb : budget n (r+i+1) ≤ budget n k :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ hle) (by omega)
  have hgap : budget n (r+i) + 6 ≤ budget n (r+i+1) := by
    unfold budget
    nlinarith
  omega

/-- A sink smaller than the target can first absorb a k-set. Resetting
inside the sink then costs at most one sixth of the cube of its size. -/
lemma small_sink (hsync : A.IsSynchronizing) {k : ℕ} (hkn : k ≤ Fintype.card Q)
    (hm : ¬ k ≤ Fintype.card A.SinkState) :
    ∃ (w : List α) (x : Q), 6*w.length ≤ k * Fintype.card Q * (k + 6) ∧
      k ≤ #{q | A.eval q w = x} := by
  let n := Fintype.card Q
  let m := Fintype.card A.SinkState
  have hmn : m ≤ n := Fintype.card_subtype_le _
  have hs := A.sinkAutomaton_isSynchronizing hsync
  obtain ⟨x, hx⟩ := A.sinkFinset_nonempty_of_isSynchronizing hsync
  have : Nonempty A.SinkState := ⟨⟨x, hx⟩⟩
  obtain ⟨S, _, hS⟩ := exists_subset_card_eq (show k ≤ #(univ : Finset Q) by simpa)
  obtain ⟨u, hu, habs⟩ := A.exists_word_absorb_into_sinkFinset hsync S
  have hu' : u.length ≤ k * n := hu.trans (Nat.mul_le_mul
    ((card_le_card sdiff_subset).trans hS.le) (Nat.sub_le _ _))
  obtain ⟨v, hv, y, he⟩ := A.sinkAutomaton.exists_resetWord_of_isSynchronizing hs
  have hv' : 6*v.length ≤ k*n*k := by
    rw [hv]
    refine (A.sinkAutomaton.six_mul_resetThreshold_le_cube_sub hs).trans ((Nat.sub_le _ _).trans ?_)
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) hmn) (by omega)
  refine ⟨u ++ v, y.val, ?_, ?_⟩
  · change 6*(u ++ v).length ≤ k*n*(k+6)
    rw [List.length_append]
    linarith only [hu', hv']
  · rw [← hS]
    apply card_le_card
    intro q hq
    have hq' := habs (A.mem_image.mpr ⟨q, hq, rfl⟩)
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simpa [A.eval_append] using congrArg Subtype.val (he ⟨A.eval q u, hq'⟩)

/-- Every synchronizing automaton on `n` states has a word of length at most
`k n (n + k + 5) / 6` sending at least `k` distinct states to the same state. -/
theorem set_rendezvous (hsync : A.IsSynchronizing) {k : ℕ}
    (hk : 3 ≤ k) (hkn : k ≤ Fintype.card Q) :
    ∃ (w : List α) (x : Q), 6*w.length ≤ k * Fintype.card Q * (Fintype.card Q + k + 5) ∧
      k ≤ #{q | A.eval q w = x} := by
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

end TruthMines.SetRendezvous
