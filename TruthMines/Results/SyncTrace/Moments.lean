module

public import TruthMines.Results.SyncTrace.Channel

/-!
# Uniform moment and signal bounds after truncation
-/

@[expose] public section

namespace TruthMines.Results.SyncTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped ComplexConjugate

variable {x y w : Bits} {j k l m n N r : ℕ}
variable {a b c t u δ ε E H B L K M A : ℝ} {σ τ : Sym}
variable {f g h : Test}

namespace BlockChannel

open Filter

variable {D : BlockChannel}

lemma Light.moment_sum (h : D.Light) : Summable (fun k => D.p k * (k:ℝ)^2) := by
  obtain ⟨c,hc,hm⟩ := h
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (D.nonneg k) (sq_nonneg _))
    (fun k => ?_) (hm.mul_right ((2/c)^2))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (D.nonneg k)
  have he : (k:ℝ) ≤ exp (c*k/2) * (2/c) := by
    rw [← mul_div_assoc,le_div_iff₀ hc]
    linarith [add_one_le_exp (c*k/2)]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) he 2).trans_eq ?_
  rw [mul_pow,sq (exp _),← exp_add,add_halves]

lemma Light.counts (h : D.Light) (b : Sym) :
    Summable (fun k => D.p k * countMean (D.law b k) 1) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (D.nonneg _) (count_nonneg _ _))
    (fun k => mul_le_mul_of_nonneg_left ((D.ones_le _ _).trans ?_) (D.nonneg _)) h.moment_sum
  exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) k

lemma Light.converge (h : D.Light) (b : Sym) :
    Tendsto (fun n => countMean (D.truncated n b) 1) atTop (nhds (D.ones b)) := by
  have he (n : ℕ) : countMean (D.truncated n b) 1 =
      ∑ k ∈ range n, D.p k * countMean (D.law b k) 1 := by
    change (∑ k ∈ range n, D.p k * countMean (D.law b k) 1) +
      D.tail n * countMean (D.law b 0) 1 = _
    rw [D.zero_count,mul_zero,add_zero]
  simp_rw [he]
  exact (h.counts b).hasSum.tendsto_sum_nat

lemma Light.cutoff_moment (h : D.Light) (n : ℕ) (b : Sym) :
    second (D.truncated n b) ≤ ∑' k, D.p k*(k:ℝ)^2 := by
  rw [second,D.truncated_length b n (fun k => (k:ℝ)^2)]
  simp only [cutoff,Nat.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero,add_zero]
  exact h.moment_sum.sum_le_tsum _ (fun k _ => mul_nonneg (D.nonneg _) (sq_nonneg _))

lemma contrast_le (D : BlockChannel) (n : ℕ) :
    |countMean (D.truncated n 0) 1-countMean (D.truncated n 1) 1| ≤
      meanLength (D.truncated n 0) := by
  have he (b : Sym) : meanLength (D.truncated n b) = (D.cutoff n).E Nat.cast :=
    D.truncated_length b n Nat.cast
  have ha := count_le (D.truncated n 0) 1
  have hb := count_le (D.truncated n 1) 1
  rw [he 1,← he 0] at hb
  exact abs_le.mpr ⟨by linarith [count_nonneg (D.truncated n 0) 1],
    by linarith [count_nonneg (D.truncated n 1) 1]⟩

lemma Light.regular (h : D.Light) (hne : D.ones 0 ≠ D.ones 1) :
    ∃ H, 2 ≤ H ∧ ∀ᶠ n : ℕ in atTop, Regular (D.truncated n) H n := by
  let d := |D.ones 0-D.ones 1|/2
  have hd : 0 < d := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  let M := ∑' k, D.p k*(k:ℝ)^2
  let H := max 2 (max M d⁻¹)
  have hh : 2 ≤ H := le_max_left _ _
  have hH : 0 ≤ H := by linarith
  have hh' : M ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hi : d⁻¹ ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have ht := ((h.converge 0).sub (h.converge 1)).abs
  refine ⟨H,hh,?_⟩
  filter_upwards [ht.eventually_const_le (show d < |D.ones 0-D.ones 1| from
    half_lt_self (abs_pos.mpr (sub_ne_zero.mpr hne)))] with n hn
  have he : 1 ≤ H*|countMean (D.truncated n 0) 1-countMean (D.truncated n 1) 1| :=
    (inv_mul_cancel₀ hd.ne').ge.trans (mul_le_mul hi hn hd.le hH)
  exact ⟨hh,fun b F => (D.truncated_length b n F).trans (D.truncated_length 0 n F).symm,
    fun _ _ hw => D.truncated_le hw,fun b => (h.cutoff_moment n b).trans hh',
    he.trans (mul_le_mul_of_nonneg_left (D.contrast_le n) hH),he⟩

end BlockChannel

end

end TruthMines.Results.SyncTrace
