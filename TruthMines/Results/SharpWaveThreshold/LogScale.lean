/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpWaveThreshold.Series
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace TruthMines.Results.SharpWaveThreshold

private theorem log_two : 1/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h
  linarith

theorem log_pos_shift (k : ℕ) : 0 < log (k+2:ℝ) := by
  have h := log_le_log (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ k+2 by linarith [Nat.cast_nonneg (α := ℝ) k])
  linarith [log_two]

private theorem scaled_index (j : ℕ) {k : ℝ} (hk : 0 < k) :
    (j:ℝ)+1 ≤ 4*log (k+2)*(1+2^j/k) := by
  have h1 := log_le_sub_one_of_pos (by positivity : 0 < (2:ℝ)^j/k)
  rw [log_div (by positivity) hk.ne',log_pow] at h1
  have h2 := log_two.trans (log_le_log (by norm_num) (by linarith : (2:ℝ) ≤ k+2))
  have h3 : log k ≤ log (k+2) := log_le_log hk (by linarith)
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_right log_two (Nat.cast_nonneg j),
    mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (2:ℝ)^j/k),show 0 < (2:ℝ)^j/k by positivity]

private theorem envelope {β : ℝ} (hb : 0 ≤ β) :
    ∃ A : ℝ, 0 < A ∧ ∀ x : ℝ, 0 < x → x * (1+x)^β * exp (-x/2) ≤ A := by
  let f (t : ℝ) := t^(β+1) * exp (-(1/2)*t)
  have ht : Tendsto f atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ (by norm_num)
  obtain ⟨R,hR⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds zero_lt_one))
  have hc : Continuous f :=
    (continuous_id'.rpow_const (fun _ => Or.inr (by linarith))).mul
      (continuous_exp.comp (continuous_const.mul continuous_id'))
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := R)).exists_bound_of_continuousOn hc.continuousOn
  have hm : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨max C 1 * exp (1/2),by positivity,fun x hx => ?_⟩
  have hh : f (1+x) ≤ max C 1 := by
    rcases le_total (1+x) R with h | h
    · exact (le_abs_self _).trans ((hC _ ⟨by positivity,h⟩).trans (le_max_left _ _))
    · exact (hR _ h).le.trans (le_max_right _ _)
  have he : f (1+x) * exp (1/2) = (1+x) * (1+x)^β * exp (-x/2) := by
    unfold f
    rw [mul_assoc,← exp_add,show -(1/2)*(1+x)+1/2 = -x/2 by ring,
      rpow_add_one (by positivity)]
    ring
  apply le_trans _ (mul_le_mul_of_nonneg_right hh (exp_pos (1/2)).le)
  rw [he]
  gcongr; linarith

theorem frequency_gain {β : ℝ} {n : ℕ → ℝ} (hb : 0 ≤ β) (hn : Frequency β n) :
    ∃ D : ℝ, 0 < D ∧ ∀ (j k : ℕ), 1 ≤ k →
      |n j|^k * exp (-(2:ℝ)^j/2) ≤ (D * k * (log (k+2:ℝ))^β)^k := by
  obtain ⟨A,hA,h⟩ := envelope hb
  obtain ⟨C,hC,h'⟩ := hn
  have hc : 0 < C := by linarith
  refine ⟨C*4^β*A,by positivity,fun j k hk => ?_⟩
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  let x := (2:ℝ)^j/k
  have hx : 0 < x := by unfold x; positivity
  have he : x*k = (2:ℝ)^j := div_mul_cancel₀ _ hk0.ne'
  have hlog := log_pos_shift k
  have h1 : |n j| ≤ C*(x*k)*(4^β*(log (k+2:ℝ))^β*(1+x)^β) := by
    rw [he,← mul_rpow (by norm_num) hlog.le,← mul_rpow (by positivity) (by positivity)]
    apply (h' j).trans
    gcongr
    exact scaled_index j hk0
  have hh : |n j| * exp (-x/2) ≤ C*4^β*A*k*(log (k+2:ℝ))^β := by
    linarith only [mul_le_mul_of_nonneg_right h1 (exp_pos (-x/2)).le,
      mul_le_mul_of_nonneg_left (h x hx) (by positivity : 0 ≤ C*4^β*k*(log (k+2:ℝ))^β)]
  have hg := pow_le_pow_left₀ (by positivity) hh k
  rw [mul_pow,← exp_nat_mul,show (k:ℝ)*(-x/2) = -(2:ℝ)^j/2 by linarith] at hg
  exact hg

/-- Uniform angular estimate, allowing any finite subset of the modes. -/
theorem sum_estimate {β : ℝ} {n : ℕ → ℝ} {f : Family}
    (hb : 0 ≤ β) (hn : Frequency β n) (hf : Rapid f) :
    ∃ D : ℝ, 0 < D ∧ ∀ (r : ℝ) (k : ℕ), 1 ≤ k → ∀ s : Finset ℕ,
      ∑ j ∈ s, |f j r| * |n j|^k ≤ (D * k * (log (k+2:ℝ))^β)^k := by
  obtain ⟨A,hA,ha⟩ := hf.base.bound
  obtain ⟨B,hB,hb'⟩ := frequency_gain hb hn
  let v (j : ℕ) := A^(j+1) * exp (-(1/2) * 2^j)
  have hv : Summable v := summable_decay hA (by norm_num)
  have ha0 : 0 < A := by linarith
  let K := max 1 (∑' j, v j)
  have hK : 1 ≤ K := le_max_left _ _
  have h0 : 0 < K := by linarith
  refine ⟨K*B,by positivity,fun r k hk s => ?_⟩
  have hl := log_pos_shift k
  have hj (j : ℕ) :
      |f j r| * |n j|^k ≤ v j * (B*k*(log (k+2:ℝ))^β)^k := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (hb' j k hk) (by unfold v; positivity : 0 ≤ v j))
    apply (mul_le_mul_of_nonneg_right (ha j r (mem_univ _)) (by positivity : 0 ≤ |n j|^k)).trans
    unfold v
    rw [decay,show exp (-(2:ℝ)^j) = exp (-(1/2)*2^j) * exp (-(2:ℝ)^j/2) by
      rw [← exp_add]; congr 1; ring]
    exact le_of_eq (by ring)
  apply (Finset.sum_le_sum (fun i _ => hj i)).trans
  rw [← Finset.sum_mul,show K*B*k*(log (k+2:ℝ))^β = K*(B*k*(log (k+2:ℝ))^β) by ring,mul_pow K]
  exact mul_le_mul_of_nonneg_right ((hv.sum_le_tsum s (fun _ _ => by unfold v; positivity)).trans
    ((le_max_right _ _).trans (le_self_pow₀ hK (show k ≠ 0 by omega)))) (by positivity)

end TruthMines.Results.SharpWaveThreshold
