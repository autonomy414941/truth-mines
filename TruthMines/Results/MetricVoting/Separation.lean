module

public import TruthMines.Results.MetricVoting.Costs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A lower bound of 17/8 for randomized rules given both kinds of information

For fixed k and n a single information state defeats all lotteries. Even the
hidden completion can be fixed before asking how closely the adversary must
approach the lower bound. No step depends on the outcome of the rule's random bits.
-/

@[expose] public section

namespace TruthMines.MetricVoting

open Finset

variable {k n : ℕ}

private theorem pair_total : ∀ i : Block,
    (∑ r : Block, if hidden r i then 6 else 16 : ℕ) = 60 := by decide +kernel

/-- All candidates have the same total cost in this weighted list of adversarial scenarios. -/
private theorem balanced (hk : 0 < k) (c : Candidate k n) :
    ((n : ℝ) + 5) * (∑ r : Block, (pairCut n hk r).sumCost c) +
    5 * (∑ j : Fin n, (singleCut k 0 j).sumCost c) = 170 * n + 300 := by
  rcases c with ⟨i,a⟩ | t
  · have h : (∑ r : Block, if hidden r i then 6 else 16 : ℝ) = 60 := by
      exact_mod_cast pair_total i
    simp only [pair_head, single_head, h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · simp [pair_tail, single_tail, Block, sum_sub_distrib]
    ring

private theorem average (hk : 0 < k) (p : Lottery (Candidate k n)) :
    ((n : ℝ) + 5) * (∑ r : Block, ∑ c, p.prob c * (pairCut n hk r).sumCost c) +
    5 * (∑ j : Fin n, ∑ c, p.prob c * (singleCut k 0 j).sumCost c) = 170 * n + 300 := by
  rw [sum_comm (s := (univ : Finset Block)), sum_comm (s := (univ : Finset (Fin n)))]
  simp only [← mul_sum]
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  calc
    _ = ∑ c, p.prob c * (170 * n + 300) := by
      refine sum_congr rfl fun c _ => ?_
      rw [← balanced hk c]
      ring
    _ = _ := by rw [← sum_mul, p.total, one_mul]

private theorem lift_bound {P : Profile (Candidate k n)} (h : Valid P) (s : Cut P)
    (p : Lottery (Candidate k n)) (a : Candidate k n) {R : ℝ} (hR : 0 < R)
    (ha : 0 < s.sumCost a) (he : R * s.sumCost a ≤ ∑ c, p.prob c * s.sumCost c) :
    ∀ D < R, Beats P p D := by
  intro D hD
  exact s.beats h p a ((mul_lt_mul_of_pos_right (max_lt hD hR) ha).trans_le he)

/-- With 5k+n candidates and ten voters, even the complete pairwise matrix together
with the first k entries of every ballot has worst-case distortion at least
2+n/(8n+15). Taking n to infinity with n/k tending to zero gives 17/8 while
revealing a fraction approaching one fifth. The finite bound already exceeds
the published full-ranking guarantee of 2.1248 at n = 1171. -/
theorem prefix_pairwise_lower_bound (k n : ℕ) (hk : 0 < k) (hn : 0 < n) :
    ∃ P : Profile (Candidate k n), Valid P ∧
      ∀ p : Lottery (Candidate k n), ∃ Q : Profile (Candidate k n),
        Valid Q ∧ Agree k P Q ∧ ∀ D < 2 + (n : ℝ) / (8 * n + 15), Beats Q p D := by
  refine ⟨ballot k n 0, ballot_valid _ _ _, fun p => ?_⟩
  let R : ℝ := 2 + (n : ℝ) / (8 * n + 15)
  have hp : 0 < R := by unfold R; positivity
  by_cases h : ∃ r : Block, R * 6 ≤ ∑ c, p.prob c * (pairCut n hk r).sumCost c
  · obtain ⟨r, hr⟩ := h
    refine ⟨ballot k n r, ballot_valid _ _ _, ballot_agree _ _ _ _,
      lift_bound (ballot_valid _ _ _) (pairCut n hk r) p (.inl (r,⟨0,hk⟩)) hp ?_ ?_⟩
    · norm_num [pair_head, hidden]
    · simpa [pair_head, hidden] using hr
  by_cases g : ∃ j : Fin n, R * 10 ≤ ∑ c, p.prob c * (singleCut k 0 j).sumCost c
  · obtain ⟨j, hj⟩ := g
    refine ⟨ballot k n 0, ballot_valid _ _ _, ballot_agree _ _ _ _,
      lift_bound (ballot_valid _ _ _) (singleCut k 0 j) p (.inr j) hp ?_ ?_⟩
    · norm_num [single_tail]
    · rw [single_tail, ite_eq_left rfl, show (20 : ℝ) - 10 = 10 by norm_num]
      exact hj
  exfalso
  have ha := sum_lt_sum_of_nonempty (s := (univ : Finset Block)) univ_nonempty
    (fun r _ => lt_of_not_ge (fun hr => h ⟨r, hr⟩))
  have hb := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin n))) ⟨⟨0,hn⟩, mem_univ _⟩
    (fun j _ => lt_of_not_ge (fun hj => g ⟨j, hj⟩))
  have hlt := add_lt_add (mul_lt_mul_of_pos_left ha (show 0 < (n : ℝ) + 5 by positivity))
    (mul_lt_mul_of_pos_left hb (show (0 : ℝ) < 5 by norm_num))
  rw [average hk p] at hlt
  simp only [sum_const, card_univ, Block, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hlt
  have he : (R - 2) * (8 * n + 15) = n := by
    rw [show R - 2 = (n : ℝ) / (8 * n + 15) by unfold R; ring]
    exact div_mul_cancel₀ _ (by positivity)
  linarith

end TruthMines.MetricVoting
