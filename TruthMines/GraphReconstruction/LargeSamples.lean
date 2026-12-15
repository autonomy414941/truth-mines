import TruthMines.GraphReconstruction.Overwrites
import TruthMines.GraphReconstruction.Independent

/-!
# Explicit large samples in the semi-random reconstruction problem

Here the graph is sampled with independent, possibly nonidentical edge
probabilities. The adversary gets a list of order n² log n independent
draws or a uniform subset missing only order n^(7/4) locations. The two
bounds specialize the same finite survival criterion.
-/

open SimpleGraph Finset
open scoped Classical

noncomputable section

namespace GraphReconstruction

/-- Effective odds for the two explicit sample sizes. -/
def largeSampleOdds (n q : ℕ) := 4 * q * 2 ^ (bits n / 2)

private theorem sample_size {n q : ℕ} (hn : 2 ^ 84 ≤ n) (hq : q ≤ bits n) :
    262144 * largeSampleOdds n q * bits n ^ 2 ≤ n := by
  have he (t : ℕ) (ht : 42 ≤ t) : 2097152 * (2 * t + 1) ^ 3 ≤ 2 ^ t := by
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ t ht ih =>
      rw [pow_succ 2]
      nlinarith only [ih, ht, Nat.mul_le_mul_right t ht, Nat.mul_le_mul_right (t ^ 2) ht]
  let t := bits n / 2
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hl : 42 ≤ t := by unfold t bits; omega
  have hc : 2097152 * (q * bits n ^ 2) ≤ 2 ^ t := by
    apply le_trans _ (he _ hl)
    have h : bits n ≤ 2 * t + 1 := by unfold t; omega
    rw [pow_succ' (2 * t + 1) 2]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (hq.trans h) (Nat.pow_le_pow_left h _))
  apply le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ = 2097152 * (q * bits n ^ 2) * 2 ^ t := by unfold largeSampleOdds t; ring
    _ ≤ 2 ^ t * 2 ^ t := Nat.mul_le_mul_right _ hc
    _ ≤ 2 ^ bits n := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by unfold t; omega)
    _ ≤ 2 * n := by
      rw [bits, pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))

private theorem blocks {M k t : ℕ} (hM : 2 ≤ M) (hk : k ≤ M / 4 * t) :
    1 ≤ (2 : ℝ) ^ t * (1 - 2 / (M : ℝ)) ^ k := by
  have hm : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hp : (0 : ℝ) < M := by linarith
  have hd : (2 : ℝ) / M ≤ 1 := div_le_one_of_le₀ hm hp.le
  have hb : (1 : ℝ) ≤ 2 * (1 - 2 / (M : ℝ)) ^ (M / 4) := by
    have hu : ((M / 4 : ℕ) : ℝ) * 4 ≤ M := by exact_mod_cast Nat.div_mul_le_self M 4
    have he : ((M / 4 : ℕ) : ℝ) * (2 / M) ≤ 1 / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hp]
      linarith
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(2 / (M : ℝ)) by linarith) (M / 4)
    rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
    linarith
  calc
    _ ≤ (2 * (1 - 2 / (M : ℝ)) ^ (M / 4)) ^ t := one_le_pow₀ hb
    _ ≤ _ := by
      rw [mul_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
        (sub_nonneg.mpr hd) (sub_le_self _ (by positivity)) hk) (by positivity)

private theorem spared {M k s : ℕ} (hm : k + 2 ≤ M) (hs : M ≤ s * (M - k)) :
    1 ≤ 2 * (s : ℝ) ^ 2 * pairSurvival M k := by
  have hm' : (k : ℝ) + 2 ≤ M := by exact_mod_cast hm
  have hn := Nat.cast_nonneg (α := ℝ) k
  have h : (M : ℝ) ≤ s * ((M : ℝ) - k) := by
    rw [← Nat.cast_sub (by omega : k ≤ M)]
    exact_mod_cast hs
  have h' : (M : ℝ) - 1 ≤ 2 * s * ((M : ℝ) - k - 1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) s]
  unfold pairSurvival
  rw [← mul_div_assoc, le_div_iff₀ (mul_pos (by linarith) (by linarith)), one_mul]
  exact (mul_le_mul h h' (by linarith) (by linarith)).trans_eq (by ring)

variable {n q : ℕ}

private theorem sufficient_survival (hq : 1 ≤ q) {p : ℝ}
    (hp : 1 ≤ 2 * (2 : ℝ) ^ (bits n / 2) * p) :
    4 * (q : ℝ) + 1 ≤ (4 * (largeSampleOdds n q : ℝ) + 1) * p := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp' : 0 ≤ p := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ 2 * (2 : ℝ) ^ (bits n / 2) * p)
    (by positivity)
  have he := mul_le_mul_of_nonneg_left hp (show 0 ≤ 4 * (q : ℝ) + 1 by positivity)
  unfold largeSampleOdds
  push_cast
  refine le_trans (le_trans ?_ he) ?_
  · simp
  · apply le_of_eq_of_le (mul_assoc _ _ _).symm
    apply mul_le_mul_of_nonneg_right _ hp'
    nlinarith [mul_le_mul_of_nonneg_right hq' (show 0 ≤ (2 : ℝ) ^ (bits n / 2) by positivity)]

variable {V : Type*} [Fintype V] {k : ℕ} {p : Sym2 V → ℝ}

/-- Up to floor(M/4) floor(L/2) independent draws with replacement, where
M = binom(n,2) and L is the number of binary digits of n. The graph and the
list are independent, and the adversary also has r unrestricted edits. -/
theorem reconstruction_logarithmic_draws
    (hn : 2 ^ 84 ≤ Fintype.card V) (hq : 1 ≤ q) (hl : q ≤ bits (Fintype.card V))
    (hp : ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset,
      1 / ((q : ℝ) + 1) ≤ p e ∧ p e ≤ 1 - 1 / ((q : ℝ) + 1))
    (hk : k ≤ (slots V).card / 4 * (bits (Fintype.card V) / 2)) :
    let r := radius (Fintype.card V) (largeSampleOdds (Fintype.card V) q)
    (2 : ℝ) ^ r * (∑ a : (Fin k → slots V) × SimpleGraph V with
        exposed a.2 (drawn a.1) r, independentMass p a.2) ≤ ((slots V).card : ℝ) ^ k := by
  have hsize := sample_size hn hl
  have hQ : 1 ≤ largeSampleOdds (Fintype.card V) q := by
    unfold largeSampleOdds
    exact Nat.succ_le_of_lt (by positivity)
  have he := blocks (slots_lower hQ hsize) hk
  have hs : 1 ≤ 2 * (2 : ℝ) ^ (bits (Fintype.card V) / 2) * (1 - 2 / (slots V).card) ^ k := by
    rw [mul_assoc]
    linarith
  have ht := reconstruction_after_draws (independentMass_odds hp) hq hQ hsize
    (sufficient_survival hq hs)
  rwa [independentMass_sum, mul_one] at ht

/-- Uniform k-subsets of the M eligible locations, including samples that
miss only ceil(M / 2^floor(L/4)) locations. Here L is the number of binary
digits of n. The adversary also has r unrestricted edits. -/
theorem reconstruction_almost_all_locations
    (hn : 2 ^ 84 ≤ Fintype.card V) (hq : 1 ≤ q) (hl : q ≤ bits (Fintype.card V))
    (hp : ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset,
      1 / ((q : ℝ) + 1) ≤ p e ∧ p e ≤ 1 - 1 / ((q : ℝ) + 1))
    (hk : k + 2 ≤ (slots V).card)
    (hs : (slots V).card ≤ 2 ^ (bits (Fintype.card V) / 4) * ((slots V).card - k)) :
    let r := radius (Fintype.card V) (largeSampleOdds (Fintype.card V) q)
    (2 : ℝ) ^ r * (∑ a : ↥((slots V).powersetCard k) × SimpleGraph V with
        exposed a.2 a.1.val r, independentMass p a.2) ≤ ((slots V).card.choose k : ℝ) := by
  have hsize := sample_size hn hl
  have hQ : 1 ≤ largeSampleOdds (Fintype.card V) q := by
    unfold largeSampleOdds
    exact Nat.succ_le_of_lt (by positivity)
  have he := spared hk hs
  push_cast at he
  rw [← pow_mul] at he
  have hsurv : 1 ≤ 2 * (2 : ℝ) ^ (bits (Fintype.card V) / 2) * pairSurvival (slots V).card k := by
    refine he.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
    · exact nonneg_of_mul_nonneg_right (le_trans zero_le_one he) (by positivity)
  have ht := reconstruction_after_subset (independentMass_odds hp) hq hQ hsize
    (by omega : k < (slots V).card) (sufficient_survival hq hsurv)
  rwa [independentMass_sum, mul_one] at ht

end GraphReconstruction
