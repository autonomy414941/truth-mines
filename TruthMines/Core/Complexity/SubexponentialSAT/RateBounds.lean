module

public import TruthMines.Core.Complexity.SubexponentialSAT.DeformedCounting
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! Rate bounds for the three nested enumerations in the fixed-width
counting algorithm. The weighted small-support count is bounded by a
generating function, so no asymptotic entropy approximation is needed. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators Classical Topology
open Finset Filter Real

section Support

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of pairs (E,U) with |E|≤j and U⊆E. -/
noncomputable def smallSupportPairs (V : Type*) [Fintype V] [DecidableEq V] (j : ℕ) : ℕ :=
  ∑ E ∈ (univ : Finset (Finset V)).filter (fun E => E.card ≤ j), 2 ^ E.card

theorem smallSupportPairs_mul_pow_le (j : ℕ) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    (smallSupportPairs V j : ℝ) * a ^ j ≤ (1 + 2 * a) ^ Fintype.card V := by
  classical
  have hsum : (∑ E : Finset V, (2 * a) ^ E.card) = (1 + 2 * a) ^ Fintype.card V := by
    have h := Finset.prod_add (fun _ : V => 2 * a) (fun _ => 1) (univ : Finset V)
    simp only [Finset.prod_const, card_univ] at h
    rw [add_comm] at h
    simpa [← Finset.powerset_univ] using h.symm
  unfold smallSupportPairs
  push_cast
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ E ∈ (univ : Finset (Finset V)).filter (fun E => E.card ≤ j),
        (2 * a) ^ E.card := by
      apply Finset.sum_le_sum
      intro E hE
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hk := (mem_filter.mp hE).2
      calc
        a ^ j = a ^ E.card * a ^ (j - E.card) := by
          rw [← pow_add]
          congr 1
          omega
        _ ≤ a ^ E.card * 1 := mul_le_mul_of_nonneg_left
          (pow_le_one₀ ha.le ha1) (by positivity)
        _ = a ^ E.card := mul_one _
    _ ≤ ∑ E : Finset V, (2 * a) ^ E.card :=
      Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intro E hE hn; positivity)
    _ = _ := hsum

/-- An actual support-pair enumeration bound in exponential form. -/
theorem smallSupportPairs_le_exp (j : ℕ) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    (smallSupportPairs V j : ℝ) ≤
      Real.exp (2 * a * Fintype.card V + (j : ℝ) * (-Real.log a)) := by
  have h := smallSupportPairs_mul_pow_le (V := V) j a ha ha1
  have hpow : 0 < a ^ j := pow_pos ha _
  apply (le_div_iff₀ hpow).mpr at h
  refine h.trans ?_
  have hex : Real.exp (2 * a * Fintype.card V + (j : ℝ) * (-Real.log a)) =
      (Real.exp (2 * a)) ^ Fintype.card V / a ^ j := by
    rw [Real.exp_add, mul_comm (2 * a) (Fintype.card V : ℝ),
      Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_neg, Real.exp_log ha, inv_pow,
      div_eq_mul_inv]
  rw [hex]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (2 * a)]) _) hpow.le

end Support

/-- In the parameter choice Q=u^4 and R=u^3, the exceptional fraction
decays faster than the growth of the logarithm of the array size. -/
theorem exceptional_rate_tendsto (r : ℝ) :
    Tendsto (fun u : ℝ =>
      Real.exp (-(u ^ 2) / 2) * (Real.log 3 + 2 * u ^ 4 * Real.log r))
      atTop (𝓝 0) := by
  have hsq : Tendsto (fun u : ℝ => u ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  have h0' := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (0 : ℝ) (1 / 2)
    (by norm_num)).comp hsq
  have h0 : Tendsto (fun u : ℝ => Real.exp (-(u ^ 2) / 2)) atTop (𝓝 0) := by
    convert h0' using 1
    ext u
    simp [div_eq_mul_inv]
    ring_nf
  have h4 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 : ℝ) (1 / 2)
    (by norm_num)).comp hsq
  have h4' : Tendsto (fun u : ℝ => u ^ 4 * Real.exp (-(u ^ 2) / 2)) atTop (𝓝 0) := by
    convert h4 using 1
    ext u
    simp only [Function.comp_apply]
    have hr : (u ^ 2 : ℝ) ^ (2 : ℝ) = u ^ 4 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [hr]
    congr 2
    ring
  have h := (h0.const_mul (Real.log 3)).add (h4'.const_mul (2 * Real.log r))
  convert h using 1
  · ext u
    ring
  · simp

/-- An explicit integer parameter can be chosen arbitrarily large while
making the exceptional-measurement exponent arbitrarily small. -/
theorem exists_small_exceptional_rate (r η : ℝ) (hη : 0 < η) (bound : ℕ) :
    ∃ u : ℕ, bound ≤ u ∧
      Real.exp (-((u : ℝ) ^ 2) / 2) * (Real.log 3 + 2 * (u : ℝ) ^ 4 * Real.log r) < η := by
  have h := (exceptional_rate_tendsto r).comp tendsto_natCast_atTop_atTop
  have he : ∀ᶠ u : ℕ in atTop,
      Real.exp (-((u : ℝ) ^ 2) / 2) *
        (Real.log 3 + 2 * (u : ℝ) ^ 4 * Real.log r) < η :=
    h.eventually (gt_mem_nhds hη)
  obtain ⟨u, hu, hr⟩ := ((eventually_ge_atTop bound).and he).exists
  exact ⟨u, hu, hr⟩

end TruthMines.Core.Complexity.SubexponentialSAT

