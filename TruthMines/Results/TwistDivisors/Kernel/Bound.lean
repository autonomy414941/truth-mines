module

public import TruthMines.Results.TwistDivisors.Kernel.Regular

/-! # Uniform height cost of the pole-free kernel -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Cross

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open TruthMines.Core.NumberTheory.Analytic Data

def remainderCost := ∑' p : Nat.Primes, Real.log p * (p : ℝ) ^ (-((2 : ℝ) * (7 / 12))) * 4
def seriesCost := ∑' p : Nat.Primes, Real.log p * (p : ℝ) ^ (-(2 : ℝ))

lemma remainder_nonneg : 0 ≤ remainderCost :=
  tsum_nonneg fun p => by have := Real.log_nonneg (prime_one p); positivity
lemma series_nonneg : 0 ≤ seriesCost :=
  tsum_nonneg fun p => by have := Real.log_nonneg (prime_one p); positivity

lemma height_formula (i j : Twist) (u : ℂ) :
    height i j u = 1 + Real.log i.q + Real.log j.q + Real.log (|u.im| + 2) := by
  have := q_pos i
  have := q_pos j
  rw [height, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), add_comm (2 : ℝ)]
  ring

lemma height_one (i j : Twist) (u : ℂ) : 1 ≤ height i j u := by
  rw [height_formula]
  linarith [Real.log_nonneg (q_one i), Real.log_nonneg (q_one j),
    Real.log_nonneg (by linarith [abs_nonneg u.im] : 1 ≤ |u.im| + 2)]

lemma inside (i j : Twist) (u : ℂ) (h : 7 / 12 ≤ u.re) (h₂ : u.re ≤ 2) :
    ‖H i j u‖ ≤ 8640 * height i j u + remainderCost := by
  let : NeZero (i.q * j.q) := ⟨mul_ne_zero i.pos.ne' j.pos.ne'⟩
  have ht : ‖tail i j u‖ ≤ remainderCost :=
    tsum_of_norm_bounded ((summable_log_rpow (by norm_num : 1 < (2 : ℝ) * (7 / 12))).mul_right
      4).hasSum fun p => tailTerm_bound i j p (by norm_num) h
  have hl := norm_logDeriv_poleFreeLFunction_le (quotient i j)
    (by norm_num : (0 : ℝ) < 1 / 12) (by linarith : 1 / 2 + 1 / 12 ≤ u.re) h₂
  rw [Nat.cast_mul, Real.log_mul (q_pos i).ne' (q_pos j).ne'] at hl
  refine (norm_sub_le _ _).trans (add_le_add ?_ ht)
  rw [norm_neg, height_formula]
  exact hl.trans_eq (by ring)

lemma outside (i j : Twist) (u : ℂ) (h : 2 ≤ u.re) :
    ‖H i j u‖ ≤ seriesCost + 1 := by
  classical
  rw [expansion _ _ _ (by linarith)]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact tsum_of_norm_bounded (summable_log_rpow (by norm_num : (1 : ℝ) < 2)).hasSum
      fun p => term_bound i j p h
  split
  · rw [norm_div, norm_one, one_div]
    apply inv_le_one_of_one_le₀
    refine le_trans ?_ (re_le_norm _)
    rw [sub_re, one_re]; linarith
  simp

def cost := 8640 + remainderCost + seriesCost + 1
lemma cost_pos : 0 < cost := by unfold cost; linarith [remainder_nonneg, series_nonneg]

def kernel [DecidableEq Twist] : Kernel cost where
  H := H
  holo i j _ hz := (H_diff i j hz).differentiableWithinAt
  sum_eq := expansion
  conjugate := H_conjugate
  bound i j u h := by
    have h₀ := height_one i j u
    have h₁ := remainder_nonneg
    have h₂ := series_nonneg
    unfold cost
    rcases le_total u.re 2 with ha|ha
    · exact (inside i j u h ha).trans (by nlinarith)
    exact (outside i j u ha).trans (by nlinarith)

end TruthMines.Results.TwistDivisors.Cross
