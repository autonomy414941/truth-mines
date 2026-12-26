module

public import TruthMines.Results.CompressionRate.Statement
import TruthMines.Results.CompressionRate.Rate

/-!
# A finite-dimensional polynomial test for the asymptotic cost

Pálvölgyi and Tardos, arXiv:1811.12471, pp. 5 and 8, ask how the
unlabeled compression cost grows under taking repeated joins. The
comparison with any rational rate needs only real polynomial inequalities
indexed by one copy of the input class. In particular a positive linear
excess over VC dimension is equivalent to a single finite witness.
-/

namespace TruthMines.Results.CompressionRate

open Finset Real Filter Topology

/-- Test for any proposed real upper bound, with no reference to joins
in the right-hand side. -/
public theorem rate_le_iff.{u} : Claim.rate_le_iff.{u} := by
  intro X _ _ F hF r
  refine ⟨fun h => ⟨(vc_le_rate hF).trans h, ?_⟩, fun h => csInf_le ⟨_, fun _ g => g.1⟩ h⟩
  intro t ht w hw
  obtain ⟨D, hd⟩ := test_rate hF t ht w hw
  exact ⟨D, le_trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.2 (mul_le_mul_of_nonpos_left h (neg_nonpos.2 ht)))
    (sum_nonneg fun _ _ => hw _)) hd⟩

private theorem price_powers (t : ℝ) (a b : ℕ) (hb : 0 < b) :
    let z := exp (-t / b)
    z ^ a = exp (-t * (a / (b : ℝ))) ∧
    ∀ k : ℕ, z ^ (b * k) = exp (-t * k) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  dsimp only
  constructor
  · rw [← exp_nat_mul]
    congr 1
    ring
  · intro k
    rw [← exp_nat_mul, Nat.cast_mul]
    congr 1
    field_simp

private theorem test_ratio_iff {X : Type*} [Fintype X] [DecidableEq X] {F : Finset (Finset X)}
    (a b : ℕ) (hb : 0 < b) :
    Test F (a / (b : ℝ)) ↔ ¬Witness F a b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  constructor
  · rintro ht ⟨z, w, p, hz, hz1, hw, hp, hbad⟩
    let t := -(b : ℝ) * log z
    have ht0 : 0 ≤ t := mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.2 hb'.le) (log_nonpos hz.le hz1)
    have he : exp (-t / b) = z := by
      rw [show -t / b = log z by unfold t; field_simp, exp_log hz]
    have hpow := price_powers t a b hb
    dsimp only at hpow
    rw [he] at hpow
    obtain ⟨D, hd⟩ := ht t ht0 w hw
    apply hbad.not_ge
    rw [hpow.1]
    apply hd.trans
    apply sum_le_sum
    intro T _
    rw [hpow.2]
    exact mul_le_mul_of_nonneg_left (hp _ _) (exp_pos _).le
  · intro h t ht w hw
    obtain ⟨D, hD⟩ := best_response w
    refine ⟨D, le_of_not_gt fun hbad => h ?_⟩
    refine ⟨exp (-t / b), w, fun T => load w T (D T), exp_pos _,
      exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ht) hb'.le), hw, hD, ?_⟩
    obtain ⟨ha, hk⟩ := price_powers t a b hb
    rw [ha]
    have hsum : (∑ T : Finset X, (exp (-t / ↑b)) ^ (b * T.card) * load w T (D T)) =
        ∑ T : Finset X, exp (-t * ↑T.card) * load w T (D T) :=
      sum_congr rfl fun T _ => by rw [hk T.card]
    rw [hsum]
    exact hbad

/-- Single-copy formula for the limiting rate, in a form allowing
comparisons to rational thresholds by polynomial inequalities alone. -/
public theorem repeated_join_rate.{u} : Claim.repeated_join_rate.{u} := by
  intro X _ _ F hF
  refine ⟨limit_eq hF, fun a b hb => ?_⟩
  rw [rate_le_iff hF, test_ratio_iff a b hb, le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b),
    mul_comm, ← Nat.cast_mul, Nat.cast_le]

/-- Exact criterion for a linear excess in the amplification question
on page 5. A witness lower-bounds the cost at every positive power. -/
public theorem linear_excess_iff.{u} : Claim.linear_excess_iff.{u} := by
  intro X _ _ F hF
  obtain ⟨hl, hr⟩ := repeated_join_rate hF
  have he : rate F ≤ F.vcDim ↔ ¬Witness F F.vcDim 1 := by
    have h1 := hr F.vcDim 1 Nat.one_pos
    rw [Nat.cast_one, div_one, one_mul] at h1
    exact h1.trans (and_iff_right le_rfl)
  constructor
  · rintro ⟨ε, hε, h⟩
    have hh : (F.vcDim : ℝ) + ε ≤ rate F := by
      apply ge_of_tendsto hl
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [le_div_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ)), mul_comm]
      exact h n hn
    by_contra hw
    exact (not_lt.2 (he.2 hw)) ((lt_add_of_pos_right _ hε).trans_le hh)
  · intro hw
    have hlt : (F.vcDim : ℝ) < rate F := lt_of_not_ge fun h => he.1 h hw
    refine ⟨rate F - F.vcDim, sub_pos.2 hlt, fun n hn => ?_⟩
    rw [add_sub_cancel, mul_comm]
    exact (le_div_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))).1 (rate_le_size_div hF hn)

end TruthMines.Results.CompressionRate
