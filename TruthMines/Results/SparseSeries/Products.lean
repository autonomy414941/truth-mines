module

public import TruthMines.Results.SparseSeries.Denominators

/-!
# Bounding a whole family of products

An element has a height bound and an integral multiple, with the
multiplier bounded by the same exponential. In a product of powers,
charge the full range of each exponent to obtain a common multiple.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseSeries

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods Filter Real Finset Module
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K] {d e : ℕ} {H G : ℝ} {x y : K}

structure Covers (d : ℕ) (H : ℝ) (x : K) : Prop where
  pos : 0 < d
  small : log d ≤ H
  integral : IsIntegral ℤ ((d : K) * x)
  ht : height x ≤ H

namespace Covers

theorem mono (h : Covers d H x) (hg : H ≤ G) : Covers d G x :=
  ⟨h.pos, h.small.trans hg, h.integral, h.ht.trans hg⟩

theorem mul (h : Covers d H x) (g : Covers e G y) : Covers (d*e) (H+G) (x*y) := by
  refine ⟨Nat.mul_pos h.pos g.pos, ?_, ?_, (height_mul_le ..).trans (add_le_add h.ht g.ht)⟩
  · rw [Nat.cast_mul, log_mul (by exact_mod_cast h.pos.ne') (by exact_mod_cast g.pos.ne')]
    exact add_le_add h.small g.small
  · rw [Nat.cast_mul, mul_mul_mul_comm]
    exact h.integral.mul g.integral

theorem conjugate (h : Covers d H x) (τ : K ≃ₐ[ℚ] K) : Covers d H (τ x) := by
  refine ⟨h.pos, h.small, ?_, by rw [height_map]; exact h.ht⟩
  simpa only [map_mul, map_natCast] using h.integral.map τ

theorem power (x : K) {p q : ℕ} (h : p ≤ q) :
    Covers (clear x ^ q) (q * cost x) (x ^ p) := by
  refine ⟨pow_pos (clear_pos x) _, ?_, ?_, ?_⟩
  · rw [Nat.cast_pow, log_pow]
    exact mul_le_mul_of_nonneg_left (log_clear_le _) (Nat.cast_nonneg _)
  · rw [Nat.cast_pow, ← Nat.sub_add_cancel h, pow_add, mul_assoc, ← mul_pow]
    exact (isIntegral_natCast _).pow _ |>.mul ((integral_clear _).pow _)
  · rw [height_pow]
    exact mul_le_mul (Nat.cast_le.mpr h) (height_le_cost _) (height_nonneg _) (Nat.cast_nonneg _)

theorem product {ι : Type} [Fintype ι] {d : ι → ℕ} {H : ι → ℝ} {x : ι → K}
    (h : ∀ i, Covers (d i) (H i) (x i)) :
    Covers (∏ i, d i) (∑ i, H i) (∏ i, x i) := by
  refine ⟨prod_pos fun i _ => (h i).pos, ?_, ?_,
    (height_prod_le ..).trans (sum_le_sum fun i _ => (h i).ht)⟩
  · rw [Nat.cast_prod, log_prod
      (show ∀ i ∈ univ, (d i : ℝ) ≠ 0 from fun i _ => by exact_mod_cast (h i).pos.ne')]
    exact sum_le_sum fun i _ => (h i).small
  · rw [Nat.cast_prod, ← prod_mul_distrib]
    exact IsIntegral.prod _ fun i _ => (h i).integral

end Covers

/-- All rational coordinates can be bounded after a common scaling
chosen before the list of products is given. -/
theorem coordinate_scale (K : Type) [Field K] [NumberField K] (H : ℝ) :
    ∃ B : ℕ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∀ x : K, height x ≤ H * n →
      ∀ i, ‖coord x i‖ ≤ (B : ℝ) ^ n := by
  obtain ⟨A,hA,h⟩ := coord_height K
  obtain ⟨B,hB⟩ := exists_nat_gt (exp (A * (1 + H)))
  refine ⟨B, by exact_mod_cast ((exp_pos _).trans hB), fun n hn x hx i => ?_⟩
  refine (rat_bounds _).2.trans ((exp_le_exp.mpr ((h x i).trans ?_)).trans
    ((exp_nat_mul _ n).le.trans (pow_le_pow_left₀ (exp_pos _).le hB.le n)))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]) hA

end TruthMines.SparseSeries
