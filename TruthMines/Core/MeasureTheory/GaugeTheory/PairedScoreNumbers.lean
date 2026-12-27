module

public import TruthMines.Core.MeasureTheory.GaugeTheory.PairedScoreCoupling
import Mathlib.Tactic

/-!
# Numerical targets at a matched fine scale of 8192

A two-to-one observation gives a half period of 6144 coarse
steps. These are sufficient targets for the marked response.
No bound on an actual specification is assumed globally.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.PairedScore

open _root_.MeasureTheory WilsonCorner MatchedAspect WilsonShapeTwo
open Filter Topology

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
  (ν : ℝ → Measure Ω) [∀ x, IsProbabilityMeasure (ν x)] {b : ℝ}

theorem small {η c d : ℝ} (hη : 0 ≤ η) (hc : 0 ≤ c)
    (h : c ≤ ∑ i ∈ Finset.range 6, (48*η)^i / (i.factorial : ℝ))
    (hd : 0 ≤ d) (hu : 1 ≤ d*c^128) :
    Real.exp (-(6144*η)) ≤ d := by
  have hh := h.trans (Real.sum_le_exp_of_nonneg (by positivity) 6)
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  rw [show (6144*η) = (128:ℕ)*(48*η) by norm_num; ring, Real.exp_nat_mul]
  exact hu.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc hh _) hd)

theorem oneForty_price :
    Real.exp (-(6144*0.0085)) ≤ 2.09e-23 :=
  small (c := 1.5038) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ,Nat.factorial]) (by norm_num) (by norm_num)

theorem oneForty
    (h : ∀ t ∈ Set.Ico (0:ℝ) 1.4,
      Nonempty (Bill I (ν t) 8192 t 0.5 5e-23 4 (Real.exp (-(6144*0.0085)))))
    (hb : 0 ≤ b) (hh : b ≤ 1.4) : Test 2 b 8192 := by
  apply from_bills ν (by norm_num) (by positivity) h _ hb hh
  norm_num
  linarith only [oneForty_price]

theorem twenty_price :
    Real.exp (-(6144*0.009)) ≤ 9.70e-25 :=
  small (c := 1.5403) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ,Nat.factorial]) (by norm_num) (by norm_num)

theorem twenty
    (h : ∀ t ∈ Set.Ico (0:ℝ) 20,
      Nonempty (Bill I (ν t) 8192 t 0.5 5e-24 4 (Real.exp (-(6144*0.009)))))
    (hb : 0 ≤ b) (hh : b ≤ 20) : Test 2 b 8192 := by
  apply from_bills ν (by norm_num) (by positivity) h _ hb hh
  norm_num
  linarith only [twenty_price]

theorem fortyEight_price :
    Real.exp (-(6144*0.0092)) ≤ 2.86e-25 :=
  small (c := 1.5551) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ,Nat.factorial]) (by norm_num) (by norm_num)

theorem fortyEight
    (h : ∀ t ∈ Set.Ico (0:ℝ) 48,
      Nonempty (Bill I (ν t) 8192 t 0.5 1e-24 4 (Real.exp (-(6144*0.0092)))))
    (hb : 0 ≤ b) (hh : b ≤ 48) : Test 2 b 8192 := by
  apply from_bills ν (by norm_num) (by positivity) h _ hb hh
  norm_num
  linarith only [fortyEight_price]


end TruthMines.Core.MeasureTheory.GaugeTheory.PairedScore
