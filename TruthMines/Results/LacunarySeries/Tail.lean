module

public import TruthMines.Results.LacunarySeries.Growth
public import TruthMines.Results.LacunarySeries.Decay
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights

/-!
# Exponential approximation of the series by truncation

The coefficients may have arbitrarily large individual conjugates.
Their heights control the growth at each embedding, leaving a fixed
geometric decay in the exponent at points inside the unit disc.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights

open TruthMines.Core.NumberTheory
open Arith Transcendence.CurvePeriods
open Filter Real
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K]

variable {u : ℕ → ℕ} {ρ : ℝ} {s : Scale} {c : ℕ → K} {α : K} {σ : K →+* ℂ}


structure Geometric (u : ℕ → ℕ) (z : ℕ → ℂ) (b : ℝ) : Prop where
  pos : 0 < b
  bound : ∀ᶠ n in atTop, ‖z n‖ ≤ exp (-b * u n)

theorem Small.geometric_at_of_eventually (σ : K →+* ℂ) (hc : Small u c)
    (hu : ∀ᶠ n in atTop, 0 < u n)
    {z : ℂ} (hn : 0 < ‖z‖) (h : ‖z‖ < 1) :
    ∃ b : ℝ, Geometric u (fun n => σ (c n) * z ^ u n) b := by
  let S : Marks K := ⟨∅⟩
  let v := evaluation S σ
  have hw := v.val.weight_pos
  let b := -log ‖z‖ / 2
  have hb : 0 < b := half_pos (neg_pos.mpr (log_neg hn h))
  refine ⟨b, hb, ?_⟩
  filter_upwards [(show Tendsto _ _ _ from hc).eventually_lt_const
    (mul_pos hw hb), hu] with n he hu
  rw [norm_mul, norm_pow]
  by_cases hz : σ (c n) = 0
  · rw [hz, norm_zero, zero_mul]
    exact (exp_pos _).le
  have hl := (vector_le_height (c n) v).trans_lt
    ((div_lt_iff₀ (Nat.cast_pos.mpr hu)).mp he)
  rw [mul_assoc] at hl
  have hl' : log ‖σ (c n)‖ < b * u n := (mul_lt_mul_iff_right₀ hw).mp hl
  rw [← log_le_iff_le_exp (mul_pos (norm_pos_iff.mpr hz) (pow_pos hn _)),
    log_mul (norm_pos_iff.mpr hz).ne' (pow_pos hn _).ne', log_pow]
  unfold b at *
  linarith

theorem Small.geometric_at (σ : K →+* ℂ) (hc : Small u c) (hu : Hadamard u ρ)
    {z : ℂ} (hn : 0 < ‖z‖) (h : ‖z‖ < 1) :
    ∃ b : ℝ, Geometric u (fun n => σ (c n) * z ^ u n) b :=
  hc.geometric_at_of_eventually σ (.of_forall hu.pos) hn h

theorem Small.geometric (hc : Small u c) (hu : Hadamard u ρ) (hα : α ≠ 0)
    (h : ‖σ α‖ < 1) :
    ∃ b : ℝ, Geometric u (fun n => σ (c n * α ^ u n)) b := by
  have hn : 0 < ‖σ α‖ := norm_pos_iff.mpr (map_ne_zero_of_mem_nonZeroDivisors σ σ.injective
    (mem_nonZeroDivisors_of_ne_zero hα))
  simpa only [map_mul, map_pow] using hc.geometric_at σ hu hn h

namespace Geometric

variable {b : ℝ} {z : ℕ → ℂ}

private theorem geometric (h : Geometric u z b) :
    Summable fun n : ℕ => exp (-b) ^ n :=
  summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr (neg_lt_zero.mpr h.pos))

theorem summable (h : Geometric u z b) (hu : Hadamard u ρ) : Summable z := by
  apply Summable.of_norm_bounded_eventually
    (h.geometric.comp_injective hu.strictMono.injective)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h.bound] with n hn
  simpa only [Function.comp_apply, ← exp_nat_mul, mul_comm] using hn

theorem fast (h : Geometric u z b) (hu : Hadamard u ρ) {r : ℝ}
    (hr : r ∈ profile u s) : Fast s (fun n => z (index u s r n)) := by
  have hp := mul_pos h.pos (half_pos hr.1)
  refine ⟨_, half_pos hp, decays_of_bound (C := 1) (half_lt_self hp) ?_⟩
  filter_upwards [(hu.index_grows hr).eventually h.bound, s.positive,
    (normalized hr).eventually_const_lt (half_lt_self hr.1)] with n hz ht hn
  rw [one_mul, ← neg_mul, mul_assoc]
  exact hz.trans (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    ((lt_div_iff₀ ht).mp hn).le (neg_nonpos.mpr h.pos.le)))

theorem tail (h : Geometric u z b) (hu : Hadamard u ρ) :
    ∃ C : ℝ, ∀ᶠ x in (atTop : Filter ℝ),
      ‖(∑ k ∈ Finset.range (hu.cut x), z k) - ∑' k, z k‖ ≤ C * exp (-b * x) := by
  refine ⟨∑' n : ℕ, exp (-b) ^ n, ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 h.bound
  filter_upwards [eventually_ge_atTop (u N : ℝ)] with x hx
  let j := hu.cut x
  have hs := h.summable hu
  have hp := (summable_nat_add_iff j).mpr hs
  have hj : N < j := hu.lt_cut.mpr hx
  have he (n : ℕ) : ‖z (n+j)‖ ≤ exp (-b * x) * exp (-b) ^ n := by
    refine (hN _ (hj.le.trans (Nat.le_add_left _ _))).trans ?_
    have hl := hu.strictMono.add_le_nat n j
    have hl' : (n : ℝ) + u j ≤ u (n+j) := by exact_mod_cast hl
    have hx' : x < u j := Nat.find_spec (hu.cut_exists x)
    rw [← exp_nat_mul, ← exp_add, exp_le_exp, mul_comm (n : ℝ), ← mul_add]
    exact mul_le_mul_of_nonpos_left (by linarith only [hl', hx']) (neg_nonpos.mpr h.pos.le)
  rw [← hs.sum_add_tsum_nat_add j, sub_add_cancel_left, norm_neg, mul_comm,
    ← h.geometric.tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hp.norm).trans (hp.norm.tsum_le_tsum he (h.geometric.mul_left _))

theorem approximate (h : Geometric u (fun n => σ (c n * α ^ u n)) b)
    (hu : Hadamard u ρ) {a R : ℝ} (hR : 0 < R) (ha : a < b * R) (s : Scale) :
    Approximates s a (fun n => σ (hu.prefix α c (R * s.t n)))
      (∑' n, σ (c n * α ^ u n)) := by
  obtain ⟨C,hC⟩ := h.tail hu
  apply decays_of_bound (C := C) ha
  filter_upwards [(s.grows.const_mul_atTop hR).eventually hC] with n hn
  simpa only [Hadamard.prefix, map_sum, neg_mul, mul_assoc] using hn

end Geometric

end TruthMines.LacunarySeries
