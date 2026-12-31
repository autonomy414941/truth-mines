module

public import TruthMines.Results.SyncTrace.Coupling

/-!
# Exponential control of all discarded blocks
-/

@[expose] public section

namespace TruthMines.Results.SyncTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped ComplexConjugate

variable {x y w : Bits} {j k l m n N r : ℕ}
variable {a b c t u δ ε E H B L K M A : ℝ} {σ τ : Sym}
variable {f g h : Test}

namespace BlockChannel

open Filter

variable {D : BlockChannel}

lemma tail_bound (D : BlockChannel) (hc : 0 < c)
    (hm : Summable (fun k => D.p k * exp (c*k))) (n : ℕ) :
    D.tail n ≤ (∑' k, D.p k * exp (c*k))*exp (-(c*n)) := by
  have ht := D.total.summable.sum_add_tsum_nat_add n
  rw [D.total.tsum_eq] at ht
  have hh : D.tail n = ∑' k, D.p (k+n) := by unfold tail; linarith only [ht]
  rw [hh,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),
    ← tsum_mul_right]
  have hs := (summable_nat_add_iff n).mpr hm
  have hu := (summable_nat_add_iff n).mpr D.total.summable
  refine ((hu.mul_right (exp (c*n))).tsum_le_tsum (fun k => ?_) hs).trans ?_
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by push_cast; simp) hc.le)) (D.nonneg _)
  rw [← hm.sum_add_tsum_nat_add n]
  exact le_add_of_nonneg_left (sum_nonneg fun k _ => mul_nonneg (D.nonneg _) (exp_pos _).le)

lemma Light.exponential (h : D.Light) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ n : ℕ, D.tail n ≤ K*exp (-(c*n)) := by
  obtain ⟨c,hc,hm⟩ := h
  exact ⟨c,_,hc,tsum_nonneg (fun k => mul_nonneg (D.nonneg k) (exp_pos _).le),
    D.tail_bound hc hm⟩

lemma log_power_small (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 13*(log n)^131 ≤ c*n/2 := by
  have hh := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := (tendsto_exp_div_pow_atTop 131).comp hh
  filter_upwards [eventually_gt_atTop 0,hh.eventually (eventually_gt_atTop 0),
    he.eventually (eventually_ge_atTop (26/c))] with n hn hl ht
  change 0 < log n at hl
  change 26/c ≤ exp (log n)/(log n)^131 at ht
  rw [exp_log (by exact_mod_cast hn),div_le_div_iff₀ hc (by positivity)] at ht
  linarith

lemma discard_le (hn : 0 < (n:ℝ)) (hl : 1 ≤ log n)
    (hs : 13*(log n)^131 ≤ c*n/2) (hk : (k:ℝ) ≤ exp (11*(log n)^131))
    (hK' : K ≤ n) (ht : D.tail n ≤ K*exp (-(c*n))) :
    k*n*D.tail n ≤ exp (-(c*n/2)) := by
  have hh : log n ≤ (log n)^131 := by
    simpa using pow_le_pow_right₀ hl (show 1 ≤ 131 by decide)
  have he : (n:ℝ) ≤ exp (log n) := (exp_log hn).ge
  refine (mul_le_mul (mul_le_mul hk he hn.le (exp_pos _).le)
    (ht.trans (mul_le_mul_of_nonneg_right (hK'.trans he) (exp_pos _).le))
      (D.tail_nonneg n) (by positivity)).trans ?_
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith

lemma exponential_sum (hc : 0 < c) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop,
      exp (-(n:ℝ)) + exp (-(c*n/2)) ≤ exp (-(a*n)) := by
  let a := min (1/2) (c/4)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a,ha,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (1/a))] with n hn
  have h₁ := mul_le_mul_of_nonneg_right (show a ≤ 1/2 from min_le_left _ _)
    (Nat.cast_nonneg (α := ℝ) n)
  have h₂ := mul_le_mul_of_nonneg_right (show a ≤ c/4 from min_le_right _ _)
    (Nat.cast_nonneg (α := ℝ) n)
  refine le_trans ?_ (times_exp (a := -(2*a*n)) (L := 2)
    (by linarith [(div_le_iff₀ ha).mp hn]))
  rw [two_mul (exp _)]
  exact add_le_add (exp_le_exp.mpr (by linarith)) (exp_le_exp.mpr (by linarith))

end BlockChannel

end

end TruthMines.Results.SyncTrace
