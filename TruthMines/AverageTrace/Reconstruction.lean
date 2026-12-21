module

public import TruthMines.AverageTrace.Separation

/-!
# Average-case deletion trace reconstruction in quasipolynomially many traces in log n

This is a sample bound for fixed retention probability. It improves on
the exp(Õ((log n)^(1/5))) bound of Rubinstein (arXiv:2207.11489).
No computational efficiency or optimality of the power is asserted.

* `Comparison` reduces decoding to separating a pair on short windows.
  It uses a known-prefix stopping rule and binomial smoothing to remove
  its law of advances. Both steps are proved for the ordinary trace law.
* `Pivot` gives the inverse estimator and the criterion at a single scale.
  A triangular state reacts to each new letter by a damped recurrence.
  Products add ranks. Source forgetting and stability of deletion inversion
  are inequalities for the same recurrence.
* `Order` implements a latest-letter induction, inspired by Burudgunte,
  Valiant and Wang (arXiv:2607.04073) and OpenAI, "A latest-anchor induction
  with spectrally compact masks for worst-case trace reconstruction" (2026).
  We use translates of repeated finite boxes, a three-rotation argument,
  and exact finite Fourier inversion after damping the earlier histories.
* `Separation` stops the induction while there is still enough source
  prefix to tolerate output skipping and enough suffix to truncate the
  inverse estimator.
-/

@[expose] public section

namespace TruthMines.AverageTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel MultiTrace
open scoped ComplexConjugate

variable {x y w : Bits} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {S X Y : ℝ}

open Filter

lemma log_rounding (hn : 1 ≤ log n) (hs : s = ⌈log n⌉₊) (ht : 1 ≤ log (log n)) :
    1 ≤ (s:ℝ) ∧ log s ≤ 2*log (log n) := by
  have hh : log n ≤ s := hs ▸ Nat.le_ceil _
  have hu : (s:ℝ) < log n+1 := by rw [hs]; exact Nat.ceil_lt_add_one (by linarith)
  refine ⟨hn.trans hh,?_⟩
  have hlog := log_le_log (by linarith : 0 < (s:ℝ)) (by linarith : (s:ℝ) ≤ 2*log n)
  rw [log_mul (by norm_num) (by linarith)] at hlog
  linarith [log_two_lt_d9]

lemma sample_count (hn : 1 ≤ log n) (hs : s = ⌈log n⌉₊) (ht : 1 ≤ log (log n)) :
    (budget s (depth s):ℝ) ≤ exp (10^44*(log (log n))^131) := by
  obtain ⟨hh,hlog⟩ := log_rounding hn hs ht
  have h0 := log_nonneg hh
  have hd : (depth s:ℝ) ≤ 2^131*log (log n)^131+1 := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ (log s)^131)).le.trans ?_
    rw [← mul_pow]
    gcongr
  have hb : (s:ℝ)^68 = exp (68*log s) := by
    have hu := exp_nat_mul (log s) 68
    rw [exp_log (by linarith)] at hu
    norm_num at hu
    exact hu.symm
  have hl : log (log n) ≤ log (log n)^131 := by
    simpa using pow_le_pow_right₀ ht (show 1 ≤ 131 by decide)
  have he : (8192:ℝ) ≤ exp 8192 := by linarith [add_one_le_exp (8192:ℝ)]
  simp only [budget,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,hb]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right he (exp_pos _).le)
    (power_exp _ (by norm_num) _) (by positivity) (by positivity)).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith

/-- For every fixed deletion probability strictly between zero and one,
and all sufficiently large n, a deterministic decoder recovers an iid fair
binary word with failure probability at most 1/n. The number of independent
traces is at most exp(10^44 (log log n)^131). -/
theorem average_trace_reconstruction (p : Parameter) :
    ∀ᶠ n : ℕ in atTop, ∃ (t : ℕ) (decode : List Bits → Bits),
      (t:ℝ) ≤ exp (10^44*(log (log n))^131) ∧ risk p n t decode ≤ 1/n := by
  have hh := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs := tendsto_nat_ceil_atTop.comp hh
  filter_upwards [eventually_gt_atTop 0,hh.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp hh).eventually (eventually_ge_atTop 1),
    hs.eventually (reconstruction p)] with n hn hl ht hr
  let s := ⌈log n⌉₊
  have he := (log_le_iff_le_exp (by exact_mod_cast hn : 0 < (n:ℝ))).mp
    (show log n ≤ s from Nat.le_ceil _)
  obtain ⟨decode,hd⟩ := hr n he
  refine ⟨budget s (depth s),decode,sample_count hl rfl ht,hd.trans ?_⟩
  rw [exp_neg,one_div]
  exact inv_anti₀ (by exact_mod_cast hn) he

end

end TruthMines.AverageTrace
