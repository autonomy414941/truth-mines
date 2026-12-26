module

public import TruthMines.Results.OddCycleCapacity.Prune
public import TruthMines.Results.OddCycleCapacity.Estimate

/-! Simultaneous construction of ordinary and signal-carrying families.
The width is exactly the number of leaves of Zhu's binary tree in both cases. -/

@[expose] public noncomputable section

open scoped Classical
namespace TruthMines.Results.OddCycleCapacity

theorem Block.bound_length {k m d : ℕ} (A : Block k m d) : A.Bound d := by
  intro x hx
  unfold Family.cost
  calc
    _ ≤ 2 * ∑ i, ((A.table x).pat i).weight * (d : ℝ) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast ((A.table x).pat i).fixed_le)
        ((A.table x).pat i).weight_pos.le
    _ = _ := by
      rw [← Finset.sum_mul]
      change 2 * ((A.table x).mass * _) = _
      rw [A.half _ hx]
      ring

private def Built (k m : ℕ) :=
  (∃ A : Block k m (width k m), A.Bound (budget k m)) ∧
  ∃ G : Block k m (width k m), Signals G ∧ Frequent G ∧ G.Bound (premium * budget k m)

variable {k m : ℕ}

private theorem budget_premium (hk : 0 < k) (hm : 0 < m) :
    budget k m ≤ premium * budget k m :=
  le_mul_of_one_le_left (budget_pos hk hm).le (by norm_num [premium])

private theorem terminal (hk : 0 < k) (h : k ≤ m) : 1 ≤ budget k m := by
  have he := budget_large hk (show 0 < m by omega) (by omega)
  simpa only [size, width_stop h, Nat.cast_one] using he

private theorem built (hk : 5 ≤ k) (hm : 0 < m) : Built k m := by
  have h0 : 0 < k := by omega
  generalize he : k - m = n
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    by_cases h : k ≤ m
    · have h₁ := (Block.bound_leaf h0 h).mono (terminal h0 h)
      unfold Built
      rw [width_stop h]
      exact ⟨⟨_,h₁⟩, _, Signals.leaf h0 h, Frequent.leaf h0 h,
        h₁.mono (budget_premium h0 hm)⟩
    have later (j : ℕ) (hj : m < j) : Built k j :=
      ih (k-j) (by omega) (by omega : 0 < j) rfl
    obtain ⟨_,G,sg,pg,hg⟩ := later (m+1) (by omega)
    obtain ⟨B,hb,sb⟩ : ∃ B : Block k (2*m) (width k (2*m)),
        B.Bound (budget k (2*m)) ∧ Source m B := by
      by_cases h' : k ≤ 2*m
      · rw [width_stop h']
        exact ⟨_, (Block.bound_leaf h0 h').mono (terminal h0 h'), Source.leaf h0 h'⟩
      obtain ⟨B,hb⟩ := (later (2*m) (by omega)).1
      exact ⟨B,hb,Source.early B (by omega)⟩
    have withSignals : ∃ H : Block k m (width k m), Signals H ∧ Frequent H ∧
        H.Bound (premium * budget k m) := by
      rw [width_step hm (by omega)]
      exact ⟨_,sg.extend sb, Frequent.extend G B pg,
        (Block.bound_split hg hb _ _).mono (budget_signal h0 hm (by omega))⟩
    refine ⟨?_,withSignals⟩
    by_cases h' : 2*m+3 ≤ k
    · obtain ⟨P,sp,pp,hp⟩ := (later (2*m) (by omega)).2
      obtain ⟨A,ha⟩ := (later (m+2) (by omega)).1
      obtain ⟨C,hc⟩ := (later (2*(m+1)) (by omega)).1
      rw [width_step hm (by omega), add_comm, width_step (show 0 < m+1 by omega) (by omega)]
      exact ⟨_,(Block.bound_prune P A C sp pp hp ha hc (budget_pos h0 (by omega)).le h').mono
        (budget_prune hm h')⟩
    · obtain ⟨H,_⟩ := withSignals
      exact ⟨H,H.bound_length.mono (budget_large h0 hm (by omega))⟩

/-- At the root, normalized expected cost is at most 2r / k^(1/320). -/
theorem construct (hk : 5 ≤ k) :
    ∃ A : Block k 1 (width k 1), A.Bound (2 * size k 1 / root k) := by
  rw [← budget_one]
  exact (built hk Nat.one_pos).1

end TruthMines.Results.OddCycleCapacity
