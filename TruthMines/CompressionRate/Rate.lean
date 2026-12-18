module

public import TruthMines.CompressionRate.Upper

/-!
# The rate of unlabeled compression under repeated joins

The limit is the least real number at least the VC dimension passing the
weighted test on a single copy. At the endpoint, choose one optimal
response per local message before passing to the limit.
-/

@[expose] public section

namespace TruthMines.CompressionRate

open Finset Real

open Filter Topology

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} {F : Finset (Finset X)}

/-- A quantity computed from the single input class. -/
def rate (F : Finset (Finset X)) : ℝ :=
  sInf {r : ℝ | (F.vcDim : ℝ) ≤ r ∧ Test F r}

private theorem normalized (hF : F.Nonempty) (hn : 0 < n) :
    (F.vcDim : ℝ) ≤ size F n / (n : ℝ) ∧ Test F (size F n / (n : ℝ)) := by
  refine ⟨?_, test_size_div F hn⟩
  rw [le_div_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ)), mul_comm]
  exact_mod_cast vc_le_size hF n

private theorem rates_nonempty (hF : F.Nonempty) :
    {r : ℝ | (F.vcDim : ℝ) ≤ r ∧ Test F r}.Nonempty :=
  ⟨_, normalized hF (show 0 < 1 by decide)⟩

theorem vc_le_rate (hF : F.Nonempty) : (F.vcDim : ℝ) ≤ rate F :=
  le_csInf (rates_nonempty hF) fun _ h => h.1

theorem rate_le_size_div (hF : F.Nonempty) (hn : 0 < n) :
    rate F ≤ size F n / (n : ℝ) :=
  csInf_le ⟨_, fun _ h => h.1⟩ (normalized hF hn)

/-- The normalized optimum for the n-fold join converges to the
single-copy expression. -/
theorem limit_eq (hF : F.Nonempty) :
    Tendsto (fun n : ℕ => size F n / (n : ℝ)) atTop (𝓝 (rate F)) := by
  apply tendsto_order.2
  constructor
  · intro l hl
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact hl.trans_le (rate_le_size_div hF hn)
  · intro u hu
    obtain ⟨r, ⟨hr, ht⟩, hru⟩ := exists_lt_of_csInf_lt (rates_nonempty hF) hu
    obtain ⟨v, hrv, hv⟩ := exists_between hru
    filter_upwards [ht.eventually_size_le hF hr hrv, eventually_gt_atTop 0] with n hs hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    exact ((div_le_iff₀ hn').2 (by rw [mul_comm]; exact hs)).trans_lt hv

/-- The infimum in the formula is attained. -/
theorem test_rate (hF : F.Nonempty) : Test F (rate F) := by
  intro t ht w hw
  obtain ⟨D, hD⟩ := best_response w
  refine ⟨D, ?_⟩
  apply le_of_tendsto (((limit_eq hF).const_mul (-t)).rexp.mul_const (∑ s, w s))
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨A, ha⟩ := test_size_div F hn t ht w hw
  exact ha.trans (sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hD T (A T)) (exp_pos _).le)

/-- Test for any proposed real upper bound, with no reference to joins
in the right-hand side. -/
theorem rate_le_iff (hF : F.Nonempty) (r : ℝ) :
    rate F ≤ r ↔ (F.vcDim : ℝ) ≤ r ∧ Test F r := by
  refine ⟨fun h => ⟨(vc_le_rate hF).trans h, ?_⟩, fun h => csInf_le ⟨_, fun _ g => g.1⟩ h⟩
  intro t ht w hw
  obtain ⟨D, hd⟩ := test_rate hF t ht w hw
  exact ⟨D, le_trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.2 (mul_le_mul_of_nonpos_left h (neg_nonpos.2 ht)))
    (sum_nonneg fun _ _ => hw _)) hd⟩

end

end TruthMines.CompressionRate
