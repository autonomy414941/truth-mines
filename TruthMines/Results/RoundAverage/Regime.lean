module

public import TruthMines.Results.RoundAverage.Accuracy

/-!
# Logarithmic scale and the cost of random source cuts
-/

@[expose] public section

namespace TruthMines.Results.RoundAverage

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {P Q : Experiment Bits} {f g : Test} {σ τ : Sym}

open Filter

structure Regime (p : Parameter) (k s R n : ℕ) : Prop where
  coarse : Large p k s
  localTest : Horizon p s R (log s)
  small : 10*logCost p (depth s) ≤ s
  upper : (n:ℝ) ≤ exp s
  lower : exp ((s:ℝ)/2) ≤ n

lemma cost_eventually (p : Parameter) :
    ∀ᶠ s : ℕ in atTop, 10*logCost p (depth s) ≤ s := by
  let C := (10:ℝ)^8*(rate p)⁻¹^2
  have hh := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := (tendsto_exp_div_pow_atTop 131).comp hh
  filter_upwards [eventually_gt_atTop 0,hh.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop C)] with s hs h₁ h₂
  change 1 ≤ log s at h₁
  change C ≤ exp (log s)/(log s)^131 at h₂
  have h₃ : 1 ≤ (log s)^131 := one_le_pow₀ h₁
  rw [exp_log (by positivity),le_div_iff₀ (by linarith)] at h₂
  have hd : (depth s:ℝ) ≤ 2*(log s)^131 := by
    exact (Nat.ceil_lt_add_one (by linarith : 0 ≤ (log s)^131)).le.trans (by linarith)
  refine le_trans ?_ h₂
  have hr := rate_pos p
  unfold C logCost magnitude
  linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg (rate p)⁻¹),
    mul_nonneg (sq_nonneg (rate p)⁻¹) (by linarith : 0 ≤ (log s)^131)]

lemma regime_eventually (p : Parameter) :
    ∀ᶠ n : ℕ in atTop, ∃ k R, Regime p k ⌈log n⌉₊ R n := by
  obtain ⟨k,hk⟩ := large_eventually p
  have hh := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs := tendsto_nat_ceil_atTop.comp hh
  filter_upwards [eventually_gt_atTop 0,hh.eventually (eventually_ge_atTop 1),
    hs.eventually hk,hs.eventually (horizon_eventually p),
    hs.eventually (cost_eventually p)] with n hn hl hc ht he
  obtain ⟨R,hR⟩ := ht
  change 1 ≤ log n at hl
  have h₁ : 0 < (n:ℝ) := by exact_mod_cast hn
  refine ⟨k,R,hc,hR,he,(log_le_iff_le_exp h₁).mp (Nat.le_ceil _),
    (le_log_iff_exp_le h₁).mp ?_⟩
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ log n)]

namespace Regime

variable (h : Regime p k s R n)
include h

def choice := h.coarse.scale h.localTest.depth_le

lemma big : 1000*log s ≤ (depth s:ℝ) := by
  have hh := h.localTest
  refine le_trans ?_ (Nat.le_ceil _)
  have he := hh.power (show 2 ≤ 131 by decide)
  nlinarith [hh.large]

lemma size : 192 ≤ (depth s:ℝ) := by linarith [h.big,h.localTest.large]

lemma log_small : logCost p (depth s) ≤ s := by linarith [h.small,(Nat.cast_nonneg (α := ℝ) s)]

lemma polynomials : (s:ℝ)^70 ≤ exp ((depth s:ℝ)/10) := by
  rw [← h.localTest.exponent]
  norm_num
  linarith [h.big,h.localTest.large]

lemma room : (s:ℝ)^70 * exp (logCost p (depth s)) ≤ n := by
  refine (mul_le_mul_of_nonneg_right h.polynomials (exp_pos _).le).trans (le_trans ?_ h.lower)
  rw [← exp_add,exp_le_exp]
  linarith [h.small,cost_lower p (depth s),h.size]

lemma layers : (s:ℝ)^70 ≤ n := by
  refine le_trans ?_ h.room
  exact le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr
    (by linarith [cost_lower p (depth s),h.size]))

lemma high : 192 ≤ s := by exact_mod_cast h.coarse.size

lemma context : h.choice.m+1 ≤ h.choice.D := by
  change depth s + 1 ≤ s^40
  have hh : s^2 ≤ s^40 := h.coarse.monotone (by decide)
  have he := h.localTest.depth_le
  nlinarith [h.high]

lemma two_blocks : 2*span h.choice ≤ s^70 := by
  change 2*(2*s^40+s^68) ≤ s^70
  have h₁ : 2*s^40 < s^68 := h.coarse.scale_room
  have h₂ : 4*s^68 ≤ s^69 := by
    rw [show (69:ℕ)=68+1 by decide,pow_succ,mul_comm 4]
    exact Nat.mul_le_mul_left _ (by have := h.high; omega)
  exact le_trans (by omega) (h.coarse.monotone (show 69 ≤ 70 by decide))

lemma fits : span h.choice ≤ n := by
  have he : s^70 ≤ n := by exact_mod_cast h.layers
  have hh := h.two_blocks
  omega

lemma cut : 2*↑(span h.choice)/n ≤ tolerance p (depth s) := by
  have hn : 0 < (n:ℝ) := (exp_pos _).trans_le h.lower
  rw [tolerance,exp_neg,div_le_iff₀ hn,inv_mul_eq_div,le_div_iff₀ (exp_pos _)]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h.two_blocks :
    (2:ℝ)*↑(span h.choice) ≤ (s:ℝ)^70) (exp_pos _).le).trans h.room

end Regime

end

end TruthMines.Results.RoundAverage
