module

public import TruthMines.CircularTrace.Budget

/-!
# Subexponential worst-case circular trace reconstruction at unrestricted lengths

This answers the subexponential part of question 2 in Section 6 of
Narayanan and Ren, Circular Trace Reconstruction, arXiv:2009.01346.
There is no restriction on the prime factorization and no sparsity
hypothesis. The bound concerns sample size only.

A short shared context reduces the unknown starting position to few
distinct continuations. A product of centered separating statistics
annihilates all but one representative. An embedding polynomial extracts
the context on a short arc. Summation over surviving positions accounts
exactly for the uniform rotation of the observed subsequence.
-/

@[expose] public section

namespace TruthMines.CircularTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel MultiTrace AverageTrace SyncTrace
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {f g : Signal} {P Q : Experiment Bits} {σ τ : Sym}

open Filter

lemma exponent_small (p : Parameter) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, exponent p n ≤ ε*n := by
  let C := 1600000 / rate p
  have hh := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := (tendsto_exp_div_pow_atTop 131).comp
    (hh.atTop_div_const (by norm_num : (0:ℝ) < 3))
  filter_upwards [eventually_gt_atTop 0,hh.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_ge_atTop (C*3^131/ε))] with n hn hl hu
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  change 0 < log n at hl
  change C*3^131/ε ≤ exp (log n/3)/(log n/3)^131 at hu
  rw [div_le_div_iff₀ hε (by positivity),mul_assoc,← mul_pow,mul_div_cancel₀ _ (by norm_num)] at hu
  have he := mul_le_mul_of_nonneg_right hu (exp_pos (log n*(2/3))).le
  rw [show exp (log n/3)*ε*exp (log n*(2/3)) = ε*(n:ℝ) by
    rw [mul_comm _ ε,mul_assoc,← exp_add,show log n/3+log n*(2/3)=log n by ring,exp_log hn']]
    at he
  rw [exponent,Real.rpow_def_of_pos hn',mul_right_comm]
  exact he

/-- At every sufficiently large length n a single deterministic decoder
works on all circular binary words from independent deletion traces with
a fresh uniform rotation after each deletion experiment. For fixed
deletion probability p.d in (0,1), the required count is at most
exp((1600000 / (1 - p.d)) n^(2/3) (log n)^131) and the failure probability
is at most exp(-n). -/
theorem circular_trace_reconstruction (p : Parameter) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (m : ℕ) (D : List Bits → Bits),
      (m:ℝ) ≤ exp (exponent p n) ∧ (m:ℝ) ≤ exp (ε*n) ∧
        ∀ x : Bits, x.length = n → risk p x m D ≤ exp (-(n:ℝ)) := by
  filter_upwards [horizon_eventually p,exponent_small p hε] with n hn he
  obtain ⟨R,H⟩ := hn
  obtain ⟨k,hp,hk,hm,hc⟩ := choices H
  obtain ⟨W,hb,hw⟩ := hp.tests hk hm
  let L := budgetLog p (2*k) (log n)
  have hl : log n ≤ L := by
    unfold L
    linarith only [hp.floor_cost,hp.floor_log,H.pos]
  have hcount := (count_bound (H.one.trans hl)).trans (exp_le_exp.mpr (plan_cost hp hc))
  refine ⟨count L,decoder p n (count L) L W,hcount,hcount.trans (exp_le_exp.mpr he),
    fun _ hx => ?_⟩
  exact (hw.failure hb (H.pos.le.trans hl) hx _).trans (risk_bound H hl)

end

end TruthMines.CircularTrace
