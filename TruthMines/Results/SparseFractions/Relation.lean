module

public import TruthMines.Results.SparseFractions.Rapid
public import TruthMines.Results.SparseFractions.Approximation

/-!
# Passing polynomial relations to the quadratic prefixes
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseFractions

open TruthMines.Core.NumberTheory.ContinuedFractions
open Filter Finset Real
open TruthMines.Core.NumberTheory.Arith
open scoped Classical Topology

variable {K I : Type} [Field K] [NumberField K] {a : ℤ} {u : ℕ → ℕ}

theorem Grid.accuracy (hu : Grid u) (C : ℝ) :
    Tendsto (fun n => exp (C * ((u n : ℝ)+1)) * (2 / 2^((u (n+1))/2))) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => (u n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hu.strict.tendsto_atTop
  have hbot : Tendsto (fun n => -((u n : ℝ)+1)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) ht)
  have hl : 0 < log 2 := log_pos (by norm_num)
  refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ (tendsto_exp_atBot.comp hbot)
  filter_upwards [hu.gap (2*(C+1+2*log 2) / log 2)] with n hn
  have hq : ((u (n+1)-u n : ℕ) : ℝ) ≤ 2*((u (n+1)/2 : ℕ) : ℝ)+1 := by
    exact_mod_cast (show u (n+1)-u n ≤ 2*(u (n+1)/2)+1 by omega)
  rw [div_mul_eq_mul_div, div_lt_iff₀ hl] at hn
  have hp := mul_le_mul_of_nonneg_right hq hl.le
  change _ ≤ exp _
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_mul (exp_pos _).ne' (by positivity),
    log_div (by norm_num) (by positivity), log_pow, log_exp, log_exp]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (u n)) hl.le]

namespace Root

variable (r : Root a K)

omit [NumberField K] in
theorem rapid {d : ℕ → ℤ} (hu : Grid u) (hd : Sparse u a d) :
    Rapid u (fun n => r.σ (r.slope d (u n+1))) (value d) := by
  obtain ⟨b,hb⟩ := hd.bounded
  intro C
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) (hu.accuracy C)
  simp only [Function.comp_apply,abs_mul,abs_of_pos (exp_pos _)]
  rw [← r.constant hu hd n]
  exact mul_le_mul_of_nonneg_left (r.close hb _) (exp_pos _).le

open MvPolynomial

theorem on_prefixes {d : I → ℕ → ℤ} (hu : Grid u) (hd : ∀ i, Sparse u a (d i))
    (P : MvPolynomial I ℚ) (hp : aeval (fun i => value (d i)) P = 0) :
    ∀ᶠ n in atTop, eval (fun i => r.slope (d i) (u n+1)) (P.map (algebraMap ℚ K)) = 0 := by
  have hf i : Fits u (fun n => r.slope (d i) (u n+1)) :=
    (r.state_fits (hd i) 1 0).div (r.state_fits (hd i) 0 0)
  filter_upwards [Rapid.relation r.σ (v := fun n i => r.slope (d i) (u n+1)) hf
    (fun i => r.rapid hu (hd i)) P hp] with n hn
  rw [eval_map]
  exact hn

end Root

end TruthMines.SparseFractions
