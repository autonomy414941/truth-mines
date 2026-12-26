module

public import TruthMines.Results.TwistDivisors.Boundary.FixedPoint
public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContours

/-! # A strip of integrable boundary logarithms -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Boundary.System

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch

def inner (h : ℝ) := 4 * h / 5

variable {L : ℕ} {h : ℝ} (A : System L h) (F : Frame L h) (V : Profile)

include A in
lemma inner_pos : 0 < inner h := by unfold inner; linarith [A.pos]

include A in
lemma inner_lt : inner h < h := by unfold inner; linarith [A.pos]

lemma jump_decay (i : Twist) {z : ℂ} (hz : inner h ≤ z.re) (hz' : z.re ≤ h) :
    ‖A.jump F V i z‖ ≤ 2 / (2 + |z.im|) ^ 2 := by
  have hb : ‖A.quotient F V i z‖ ≤ 1 / (2 + |z.im|) ^ 2 := by
    refine (A.quotient_decay F V i (A.inner_pos.le.trans hz) hz').trans ?_
    have h₀ := A.pos
    have h₁ : -(2*z.re) * (5 / (4*h)) ≤ -2 := by
      unfold inner at hz
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    have h₂ : Real.log (2 + |z.im|) ≤ ℓ L i z.im := by
      apply Real.log_le_log (by positivity)
      exact (add_le_add_left A.base.weight _).trans
        (le_mul_of_one_le_left (by positivity) (q_one i))
    have h₃ := mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans (A.base.one i z.im))
    rw [← mul_assoc]
    refine (Real.exp_le_exp.mpr (show _ ≤ -(2 * Real.log (2 + |z.im|)) by linarith)).trans_eq ?_
    rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log (by positivity), sq, one_div]
  have hh := hb.trans (one_div_le_one_div_of_le (by norm_num) (show 2 ≤ (2 + |z.im|) ^ 2 by
    nlinarith [abs_nonneg z.im]))
  exact (norm_log_one_add_half_le_self hh).trans (by
    rw [div_eq_mul_inv 2]
    rw [one_div] at hb
    linarith [norm_nonneg (A.quotient F V i z)])

def cauchy (c : ℝ) (i : Twist) (z : ℂ) :=
  κ * ∫ t : ℝ, A.jump F V i (pt c t) / (z - pt c t)

def paired (c : ℝ) (i : Twist) (z : ℂ) :=
  A.cauchy F V c i z + A.cauchy F V c (dual i) (-z)

lemma paired_dual (c : ℝ) (i : Twist) (z : ℂ) :
    A.paired F V c (dual i) (-z) = A.paired F V c i z := by
  simp [paired, add_comm]

open MeasureTheory in
lemma cauchy_conj (i : Twist) {c : ℝ} (hc : inner h ≤ c) (hc' : c ≤ h) (z : ℂ) :
    A.cauchy F V c (dual i) (conj z) = conj (A.cauchy F V c i z) := by
  rw [cauchy, cauchy, map_mul, κ_real, ← integral_conj, ← integral_neg_eq_self]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun t => by
    have h₀ : 0 < (pt c t).re := by rw [pt_re]; exact A.inner_pos.trans_le hc
    dsimp only
    rw [show pt c (-t) = conj (pt c t) by apply Complex.ext <;> simp,
      A.jump_conj F V i h₀ (by rwa [pt_re]), map_div₀, map_sub])

lemma paired_conj (i : Twist) {c : ℝ} (hc : inner h ≤ c) (hc' : c ≤ h) (z : ℂ) :
    A.paired F V c (dual i) (conj z) = conj (A.paired F V c i z) := by
  rw [paired,paired, ← map_neg (starRingEnd ℂ), A.cauchy_conj F V i hc hc',
    A.cauchy_conj F V (dual i) hc hc',map_add]

end TruthMines.Results.TwistDivisors.Boundary.System
