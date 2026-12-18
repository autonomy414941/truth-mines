module

public import TruthMines.RoundAverage.Budget

/-!
# Subpolynomial average-case circular trace reconstruction

This resolves question 3 in Section 6 of Narayanan and Ren,
"Circular trace reconstruction" (arXiv:2009.01346). Each trace is an
independent deletion read followed by a uniform cyclic rotation. Recovery
is up to cyclic rotation. The source is uniform on length-n binary strings.
The result concerns sample complexity, with no bound on running time.

* `Root` transfers uniform output cuts to uniform source cuts.
* `Stopping` and `Inversion` expose and test mixtures of suffixes without
  assuming a known starting point or a shift law.
* `Bridge` uses agreement on short-word probabilities to force one long
  common segment. Only the reference region needs unique local contexts.
* `Comparison` and `Late` use the linear reconstruction argument after
  moving the first mismatch into the interior of a short block.
* `Trials` and `Budget` bound all failures for a single set of samples.
-/

@[expose] public section

namespace TruthMines.RoundAverage

noncomputable section

open LargeAlphabetDeletion hiding prob
open Finset Real RepeatChannel MultiTrace AverageTrace CircularTrace
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {P Q : Experiment Bits} {f g : Test} {σ τ : Sym}

open Filter

lemma rounded_samples (p : Parameter) (hm : 192 ≤ (m:ℝ)) :
    (samples p m:ℝ) ≤ exp (5*logCost p m) := by
  have hh : 1 ≤ logCost p m := by linarith [cost_lower p m]
  refine (Nat.ceil_lt_add_one (exp_pos (4*logCost p m)).le).le.trans ?_
  rw [show 5*logCost p m = 4*logCost p m + logCost p m by ring,exp_add]
  have h₁ : 1 ≤ exp (4*logCost p m) := one_le_exp_iff.mpr (by linarith)
  have h₂ : 2 ≤ exp (logCost p m) := by linarith [add_one_le_exp (logCost p m)]
  nlinarith

lemma sample_bound (p : Parameter) (hn : 1 ≤ log n) (ht : 1 ≤ log (log n))
    (hs : s = ⌈log n⌉₊) (hm : 192 ≤ (depth s:ℝ)) :
    (samples p (depth s):ℝ) ≤ exp (10^47/(1-p.d)^2 * log (log n)^131) := by
  obtain ⟨hh,hlog⟩ := log_rounding hn hs ht
  have h₀ := log_nonneg hh
  have hd : (depth s:ℝ) ≤ 2^131*log (log n)^131+1 := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ (log s)^131)).le.trans ?_
    rw [← mul_pow]
    gcongr
  refine (rounded_samples p hm).trans (exp_le_exp.mpr ?_)
  rw [logCost,magnitude,inv_pow,div_eq_mul_inv]
  have hb : 5*10^6*(depth s:ℝ) ≤ 10^47 * log (log n)^131 := by
    linarith only [hd,one_le_pow₀ (n := 131) ht]
  unfold AverageTrace.rate
  linarith only [mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr (sq_nonneg (1-p.d)))]

lemma subpolynomial (A : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, exp (A*log (log n)^131) ≤ (n:ℝ)^ε := by
  have hh := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := tendsto_log_atTop.comp hh
  have he := (tendsto_exp_div_pow_atTop 131).comp hl
  filter_upwards [eventually_gt_atTop 0,hh.eventually (eventually_gt_atTop 0),
    hl.eventually (eventually_gt_atTop 0),he.eventually (eventually_ge_atTop (A/ε))]
    with n hn ht hlog hb
  change 0 < log n at ht
  change 0 < log (log n) at hlog
  change A/ε ≤ exp (log (log n))/log (log n)^131 at hb
  rw [exp_log ht,div_le_div_iff₀ hε (by positivity)] at hb
  rwa [Real.rpow_def_of_pos (by positivity : 0 < (n:ℝ)),exp_le_exp]

/-- At every fixed deletion probability in (0,1), given any positive ε,
all sufficiently large lengths admit a deterministic estimator with
average failure at most 1/n^10 using at most n^ε circular traces.
The sharper explicit bound is quasipolynomial in log n. -/
theorem average_circular_trace_reconstruction (p : Parameter) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (M : ℕ) (decode : List Bits → Bits),
      (M:ℝ) ≤ exp (10^47/(1-p.d)^2 * log (log n)^131) ∧ (M:ℝ) ≤ (n:ℝ)^ε ∧
        averageError p n M decode ≤ 1/n^10 := by
  have hh := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [regime_eventually p,hh.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp hh).eventually (eventually_ge_atTop 1),
    subpolynomial (10^47/(1-p.d)^2) hε] with n hr hn ht he
  obtain ⟨k,R,h⟩ := hr
  obtain ⟨decode,hd⟩ := h.risk
  have hb := sample_bound p hn ht rfl h.size
  exact ⟨_,decode,hb,hb.trans he,hd⟩

end

end TruthMines.RoundAverage
