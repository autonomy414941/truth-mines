module

public import TruthMines.Results.LargeAlphabetDeletion.Boundary
public import TruthMines.Results.LargeAlphabetDeletion.MarkovRows

/-!
# Markov achievability with an explicit second-order error

The log cylinder weight pays exactly the adjacent-pair reward. The
boundary estimate permits the same bound at every positive blocklength,
before taking the infimum in the capacity formula.
-/

@[expose] public section

namespace TruthMines.Results.LargeAlphabetDeletion

noncomputable section

open TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real

variable {q n : ℕ} {d : ℝ}

lemma log_traceK (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) (a b : Fin q) (y : Word q) :
    log (traceK d (some a) b) = swapPrice d * hit a 0 (b::y) - log (q+tilt d) := by
  have ht := tilt_pos hd hd'
  simp only [traceK, kernel, one_mul, hit, List.getElem?_cons_zero, Option.some.injEq]
  by_cases h : a = b
  · subst b
    rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, log_div (by positivity) (by positivity),
      show 1+tilt d = exp (swapPrice d) by unfold tilt; ring, log_exp]
  simp [h, Ne.symm h]

lemma log_cylinder (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) (a : Fin q) (y : Word q) :
    log (cylinder d (some a) y) = swapPrice d * (hit a 0 y + adjacentPairs y) -
      y.length * log (q+tilt d) := by
  induction y generalizing a with
  | nil => simp [hit, cylinder, adjacentPairs]
  | cons b y ih =>
    rw [cylinder, log_mul (traceK_pos hq hd hd' _ _).ne' (cylinder_pos hq hd hd' _ _).ne',
      log_traceK hq hd hd' a b y, ih, adjacentPairs, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

lemma log_emitted (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) (hf : fits q d)
    (n : ℕ) {y : Word q} (hy : 0 < emitted d none (n+1) y) :
    log (emitted d none (n+1) y) ≤ swapPrice d * adjacentPairs y - y.length*log (q+tilt d) := by
  apply (log_le_log hy (emitted_le hq hd hd' hf none n y)).trans
  cases y with
  | nil =>
    simp only [cylinder, mul_one, adjacentPairs, List.length_nil, Nat.cast_zero, mul_zero,
      zero_mul, sub_zero]
    exact log_nonpos (boundary_pos hq hd hd').le (boundary_le hq hd hd')
  | cons a y =>
    have ht := tilt_pos hd hd'
    have h : boundary q d * traceK d none a = 1/(q+tilt d) := by
      simp only [boundary, traceK, kernel]
      field_simp
    rw [cylinder, ← mul_assoc, h, log_mul (by positivity) (cylinder_pos hq hd hd' _ _).ne',
      log_cylinder hq hd hd', one_div, log_inv, List.length_cons, Nat.cast_add,
      Nat.cast_one, adjacentPairs]
    exact le_of_eq (by ring)

lemma markov_log (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) (hf : fits q d)
    {x : Word q} (hx : x ∈ words q (n+1)) :
    avg d x (fun y => log (marginal d (markovLaw hq hd hd' (n+1)) y)) ≤
      swapPrice d * avg d x adjacentPairs - (1-d)*x.length*log (q+tilt d) := by
  let P := markovLaw hq hd hd' (n+1)
  have part (y : Word q) :
      channel d x y * log (marginal d P y) ≤
        channel d x y * (swapPrice d * adjacentPairs y - y.length*log (q+tilt d)) := by
    rcases (channel_nonneg hd hd' x y).eq_or_lt with h|h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left (log_emitted hq hd hd' hf n
      (marginal_pos_of_pos hd hd' P hx (weight_pos hq hd hd' none x) h)) h.le
  apply (sum_le_sum (s := traces q x.length) (fun y _ => part y)).trans
  rw [← avg_length x, ← avg_mul]
  simp only [avg, mul_sub, sum_sub_distrib, sum_mul, mul_assoc]
  exact le_refl _

theorem information_markov (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) (hf : fits q d)
    (n : ℕ) :
    ((n:ℝ)+1)*(noise d+(1-d)*log (q+tilt d) - swapPrice d * peak q d ^ 2) ≤
      information d (markovLaw hq hd hd' (n+1)) := by
  let P := markovLaw hq hd hd' (n+1)
  have point (x : Word q) (hx : x ∈ words q (n+1)) :
      P.p x * (netRow d x + (1-d)*((n:ℝ)+1)*log (q+tilt d)) ≤
        P.p x * (row d x - avg d x (fun y => log (marginal d P y))) := by
    apply mul_le_mul_of_nonneg_left _ (P.nonneg x hx)
    have h := markov_log hq hd hd' hf hx
    rw [(mem_words x _).mp hx, Nat.cast_add, Nat.cast_one] at h
    unfold netRow
    linarith only [h]
  apply le_trans _ (sum_le_sum (s := words q (n+1)) point)
  simp only [mul_add, sum_add_distrib, ← sum_mul, P.total, one_mul]
  have h := netRow_ge hq hd hd' (n+1) none
  rw [Nat.cast_add, Nat.cast_one] at h
  change _ ≤ sourceAvg d (none : State q) (n+1) (netRow d) + _
  linarith only [h]

theorem capacity_markov (hq : 2 ≤ q) (hd : 0 < d) (hd' : d < 1) (hf : fits q d) :
    noise d+(1-d)*log (q+tilt d) - swapPrice d * peak q d ^ 2 ≤ capacity q d := by
  have hq' : 0 < q := by omega
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨n, rfl⟩
  let P := markovLaw hq' hd hd' (n+1)
  apply le_trans _ (le_csSup (rate_bddAbove hq' hd hd' n)
    (Set.mem_range_self (f := fun P : Law q (n+1) => information d P / (↑(n+1 : ℕ) : ℝ)) P))
  rw [Nat.cast_add, Nat.cast_one, le_div_iff₀ (by positivity), mul_comm]
  exact information_markov hq' hd hd' hf n

end

end TruthMines.Results.LargeAlphabetDeletion
