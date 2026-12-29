/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.FrameDecay
public import TruthMines.Results.TripleProductBasic.LogBound

/-!
# Uniformity with respect to the residue field

Polynomials in log S can be absorbed into S beyond a threshold
depending only on the chosen degree. At fixed S ordinary geometric
decay absorbs the degree of the shell polynomial.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open Filter Topology

namespace HC

@[expose] public def cost (D : ℕ) (S : ℝ) : ℝ :=
  profileConstant * 961 ^ (46+D) * (1 + 2 * Real.log S) ^ D

private lemma large_places (D : ℕ) :
    ∀ᶠ S in atTop, cost D S * 2 ^ (46+D) ≤ S := by
  have hpos := zero_lt_one.trans_le constant_one
  let A : ℝ := profileConstant * 961 ^ (46+D) * 3 ^ D * 2 ^ (46+D)
  have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 D one_ne_zero).const_mul A
  simp only [one_mul,add_zero,mul_zero] at ht
  filter_upwards [ht.eventually_le_const zero_lt_one,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1), eventually_gt_atTop 0]
    with S hs hl hS
  have he : A * Real.log S ^ D ≤ S := by
    rwa [← mul_div_assoc,div_le_iff₀ hS,one_mul] at hs
  apply le_trans _ he
  calc
    _ ≤ profileConstant * (961 : ℝ) ^ (46+D) * (3 * Real.log S) ^ D * 2 ^ (46+D) := by
      have hlog : 0 ≤ Real.log S := zero_le_one.trans hl
      unfold cost
      gcongr
      linarith
    _ = _ := by
      unfold A
      rw [mul_pow,← mul_assoc,mul_assoc _ (Real.log S ^ D),mul_comm (Real.log S ^ D),← mul_assoc]

private lemma all_large (D : ℕ) {S : ℝ} (hS : 1 < S)
    (hc : cost D S * 2 ^ (46+D) ≤ S) (n : ℕ) (hn : 1 ≤ n) :
    cost D S * (n : ℝ) ^ (46+D) ≤ S ^ n := by
  have hl := Real.log_nonneg hS.le
  have hp : 1 ≤ cost D S := by
    unfold cost
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le constant_one (one_le_pow₀ (by norm_num)))
      (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  have h₂ : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (@Nat.lt_two_pow_self n).le
  have hw : cost D S ≤ cost D S ^ n := by
    simpa only [pow_one] using pow_le_pow_right₀ hp hn
  calc
    _ ≤ cost D S ^ n * ((2 : ℝ) ^ n) ^ (46+D) := by gcongr
    _ = (cost D S * 2 ^ (46+D)) ^ n := by rw [mul_pow,← pow_mul,← pow_mul,mul_comm n]
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hp) (by positivity)) hc _

public lemma uniform_cost :
    ∃ cutoff : ℕ → ℝ, ∀ D : ℕ, ∀ S : ℝ, 1 < S →
      ∃ C : ℝ, 1 ≤ C ∧ (cutoff D ≤ S → C = 1) ∧
        ∀ n : ℕ, 1 ≤ n → cost D S * (n : ℝ) ^ (46+D) ≤ C * S ^ n := by
  choose cutoff hcut using fun D => eventually_atTop.mp (large_places D)
  refine ⟨cutoff,?_⟩
  intro D S hS
  by_cases h : cutoff D ≤ S
  · exact ⟨1,le_rfl,fun _ => rfl,fun n hn => by
      rw [one_mul]; exact all_large D hS (hcut D S h) n hn⟩
  have hp := zero_lt_one.trans hS
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one (46+D)
    (inv_pos.mpr hp).le (inv_lt_one_of_one_lt₀ hS)).const_mul (cost D S)
  obtain ⟨C,hC⟩ := ht.bddAbove_range
  refine ⟨max 1 C,le_max_left _ _,fun hn => (h hn).elim,?_⟩
  intro n _
  have hb : cost D S * ((n : ℝ) ^ (46+D) * S⁻¹ ^ n) ≤ C := hC ⟨n,rfl⟩
  rw [inv_pow,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (pow_pos hp n)] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_pos hp _).le)

end HC

end TruthMines.Results.TripleProductBasic
