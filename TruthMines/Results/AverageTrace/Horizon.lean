module

public import TruthMines.Results.AverageTrace.Order
public import TruthMines.Results.AverageTrace.Initial

/-!
# Logarithmic scales for the frequency induction
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open scoped ComplexConjugate

variable {x y w : Bits} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {S X Y : ℝ}

open Filter

def angular (S : ℝ) := 10^16/S^4
def capacity (S : ℝ) := exp (S^5)
def loss (S X : ℝ) := S^21*(X/80)^110
def localLength (s : ℕ) := s^40+s^68
def depth (s : ℕ) := ⌈(log s)^131⌉₊

structure Horizon (p : Parameter) (s R : ℕ) (S : ℝ) : Prop where
  scale : exp S = s
  large : 10^40 ≤ S
  start : 8 ≤ log S
  retain : 10^30 ≤ S * rate p
  samples : S^131 ≤ s
  rank : (40*S)^3 ≤ R
  cap : (R:ℝ) ≤ (40*S)^3+1

lemma horizon_eventually (p : Parameter) :
    ∀ᶠ s : ℕ in atTop, ∃ R : ℕ, Horizon p s R (log s) := by
  have hh := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := (tendsto_exp_div_pow_atTop 131).comp hh
  filter_upwards [eventually_gt_atTop 0,hh.eventually (eventually_ge_atTop (10^40)),
    (tendsto_log_atTop.comp hh).eventually (eventually_ge_atTop 8),
    hh.eventually (eventually_ge_atTop ((10:ℝ)^30/rate p)),
    he.eventually (eventually_ge_atTop 1)] with s hs hS ht hp hx
  change 10^40 ≤ log s at hS
  have h0 : 0 < (s:ℝ) := by exact_mod_cast hs
  have hu := exp_log h0
  change 1 ≤ exp (log s)/(log s)^131 at hx
  rw [hu,le_div_iff₀ (by positivity),one_mul] at hx
  exact ⟨⌈(40*log s)^3⌉₊,hu,hS,ht,(div_le_iff₀ (rate_pos p)).mp hp,hx,Nat.le_ceil _,
    (Nat.ceil_lt_add_one (by positivity)).le⟩

namespace Horizon

variable (h : Horizon p s R S)
include h

lemma pos : 0 < S := by linarith [h.large]

lemma one : 1 ≤ S := by linarith [h.large]

lemma self : S ≤ s := by linarith [add_one_le_exp S,h.scale]

lemma spos : 0 < s := by exact_mod_cast (h.pos.trans_le h.self)

lemma depth_le : depth s ≤ s := by
  rw [depth,Nat.ceil_le,← h.scale,log_exp,h.scale]
  exact h.samples

lemma exponent (k : ℕ) : exp (k*S) = (s:ℝ)^k := by rw [exp_nat_mul,h.scale]

lemma power {i j : ℕ} (hij : i ≤ j) : S^i ≤ S^j := pow_le_pow_right₀ h.one hij

lemma power_s {i j : ℕ} (hij : i ≤ j) : (s:ℝ)^i ≤ (s:ℝ)^j :=
  pow_le_pow_right₀ (h.one.trans h.self) hij

lemma cost_rank : (R:ℝ)+1 ≤ S^4 := by
  have h₃ : 1 ≤ S^3 := one_le_pow₀ h.one
  have h₄ := mul_le_mul_of_nonneg_right h.large (by linarith : 0 ≤ S^3)
  linarith [h.cap]

lemma width : (↑R+1)*angular S ≤ rate p/2 := by
  have hS := h.pos
  unfold angular
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_right h.retain (show 0 ≤ S^3 by positivity)
  have hc : 1 ≤ S^3 := one_le_pow₀ h.one
  linarith [h.cap]

lemma length : 6*((localLength s:ℝ)+1) ≤ exp (100*S) := by
  have he := h.exponent 68
  norm_num at he
  have hs : (1:ℝ) ≤ (s:ℝ)^68 := one_le_pow₀ (h.one.trans h.self)
  refine le_trans ?_ (times_exp (a := 68*S) (L := 18) (by linarith [h.large]))
  rw [he,localLength,Nat.cast_add,Nat.cast_pow,Nat.cast_pow]
  linarith [h.power_s (show 40 ≤ 68 by decide)]

end Horizon

end

end TruthMines.Results.AverageTrace
