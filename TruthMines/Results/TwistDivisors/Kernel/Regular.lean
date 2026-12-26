module

public import TruthMines.Results.TwistDivisors.Kernel.Expansion
public import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.LogDerivBound
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! # Holomorphic continuation of the regular kernel and its symmetry -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Cross

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open TruthMines.Core.NumberTheory.Analytic Data

lemma H_diff (i j : Twist) {u : ℂ} (hu : 1 / 2 < u.re) :
    DifferentiableAt ℂ (H i j) u := by
  let : NeZero (i.q * j.q) := ⟨mul_ne_zero i.pos.ne' j.pos.ne'⟩
  have hd := differentiable_poleFreeLFunction (quotient i j)
  have hn := poleFreeLFunction_ne_zero (quotient i j) hu
  exact ((hd.deriv u |>.div (hd u) hn).neg).sub (tail_diff i j hu)

lemma conj_prime (p : Nat.Primes) (z : ℂ) :
    (p : ℂ) ^ conj z = conj ((p : ℂ) ^ z) := by
  have h : (p : ℂ).arg ≠ Real.pi := by rw [natCast_arg];exact Real.pi_ne_zero.symm
  rw [cpow_conj _ _ h, conj_natCast]

lemma term_bound (i j : Twist) (p : Nat.Primes) {u : ℂ} {a : ℝ} (hu : a ≤ u.re) :
    ‖primeTerm i j u p‖ ≤ Real.log p * (p : ℝ) ^ (-a) := by
  rw [show primeTerm i j u p = Real.log p * X i j p u by unfold primeTerm X atPrime; ring,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (prime_one p))]
  exact mul_le_mul_of_nonneg_left (X_bound i j p hu) (Real.log_nonneg (prime_one p))

lemma H_conjugate (i j : Twist) (u : ℂ) (hu : 1 / 2 < u.re) :
    H (dual i) (dual j) (conj u) = conj (H i j u) := by
  classical
  let U := {s : ℂ | 1 / 2 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have h₁ : DifferentiableOn ℂ (conj ∘ H (dual i) (dual j) ∘ conj) U :=
    fun z hz => (differentiableAt_conj_conj_iff.mpr
      (H_diff _ _ (by rwa [conj_re] : 1 / 2 < (conj z).re))).differentiableWithinAt
  have h₂ : DifferentiableOn ℂ (H i j) U :=
    fun _ hz => (H_diff i j hz).differentiableWithinAt
  suffices he : EqOn (conj ∘ H (dual i) (dual j) ∘ conj) (H i j) U by
    simpa only [Function.comp_apply, conj_conj] using congrArg conj (he hu)
  apply (h₁.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (h₂.analyticOnNhd hU)
    (convex_halfSpace_re_gt _).isPreconnected (z₀ := 2) (by change 1 / 2 < (2 : ℂ).re; norm_num)
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)] with z hz
  change 1 < z.re at hz
  have e : dual i = dual j ↔ i = j := reflectChar.injective.eq_iff
  simp only [Function.comp_apply, expansion i j z hz, expansion _ _ (conj z)
    (by rwa [conj_re] : 1 < (conj z).re), e, map_sub, conj_tsum, apply_ite conj,
    map_div₀, map_one, map_zero, conj_conj]
  congr 1
  exact tsum_congr fun p => by
    simp only [primeTerm, dual_val, ← map_neg (starRingEnd ℂ), conj_prime, map_mul,
      conj_conj, conj_ofReal]

end TruthMines.Results.TwistDivisors.Cross
