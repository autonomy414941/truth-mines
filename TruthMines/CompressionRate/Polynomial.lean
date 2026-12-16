module

public import TruthMines.CompressionRate.Rate

/-!
# A finite-dimensional polynomial test for the asymptotic cost

Pálvölgyi and Tardos, arXiv:1811.12471, pp. 5 and 8, ask how the
unlabeled compression cost grows under taking repeated joins. The
comparison with any rational rate needs only real polynomial inequalities
indexed by one copy of the input class. In particular a positive linear
excess over VC dimension is equivalent to a single finite witness.
-/

@[expose] public section

namespace TruthMines.CompressionRate

open Finset Real

open Filter Topology

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] {F : Finset (Finset X)}

/-- A certificate that the weighted bound fails at the rational rate a/b.
For each local message T, the number p(T) bounds from above the weight of
samples it could serve, whatever the decoder's output. -/
def Witness (F : Finset (Finset X)) (a b : ℕ) : Prop :=
  ∃ (z : ℝ) (w : Obs F → ℝ) (p : Finset X → ℝ),
    0 < z ∧ z ≤ 1 ∧ (∀ s, 0 ≤ w s) ∧ (∀ T g, load w T g ≤ p T) ∧
      (∑ T, z ^ (b * T.card) * p T) < z ^ a * ∑ s, w s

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

theorem test_ratio_iff (a b : ℕ) (hb : 0 < b) :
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
    simp only [ha, hk]
    exact hbad

/-- Single-copy formula for the limiting rate, in a form allowing
comparisons to rational thresholds by polynomial inequalities alone. -/
theorem repeated_join_rate (hF : F.Nonempty) :
    Tendsto (fun n : ℕ => size F n / (n : ℝ)) atTop (𝓝 (rate F)) ∧
    ∀ a b : ℕ, 0 < b → (rate F ≤ a / (b : ℝ) ↔ b * F.vcDim ≤ a ∧ ¬Witness F a b) := by
  refine ⟨limit_eq hF, fun a b hb => ?_⟩
  rw [rate_le_iff hF, test_ratio_iff a b hb, le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b),
    mul_comm]
  norm_cast

/-- Exact criterion for a linear excess in the amplification question
on page 5. A witness lower-bounds the cost at every positive power. -/
theorem linear_excess_iff (hF : F.Nonempty) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, 0 < n → (n : ℝ) * (F.vcDim + ε) ≤ size F n) ↔
      Witness F F.vcDim 1 := by
  obtain ⟨hl, hr⟩ := repeated_join_rate hF
  have he : rate F ≤ F.vcDim ↔ ¬Witness F F.vcDim 1 := by
    simpa using hr F.vcDim 1 (by decide)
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

end

end TruthMines.CompressionRate
