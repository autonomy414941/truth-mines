module

public import TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Geometric tails at sampled exponential precision

A fixed geometric majorant gives any prescribed sampled exponential
precision from a sufficiently long finite sum.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

open Filter Finset
open TruthMines.Core.Combinatorics.Words (Sampling along along_le)

variable {ρ D : ℝ} {z : ℕ → ℂ}

/-- A constant multiple of the sampling length suffices for any fixed exponential precision. -/
theorem precision_length [Sampling] (hρ : 0 ≤ ρ) (hr : ρ < 1) (hD : 0 ≤ D)
    (hz : ∀ i, ‖z i‖ ≤ ρ ^ i * D) (w : ℝ) :
    ∃ L : ℕ, ∀ m : ℕ → ℕ, (∀ᶠ n in along, L*n ≤ m n) →
      ((fun n => ∑ i ∈ range (m n), z i) - fun _ => ∑' i, z i) ∈ growth (-w) := by
  obtain ⟨L,hL⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ hr).eventually_lt_const
    (Real.exp_pos (-w))).exists
  have hg := (summable_geometric_of_lt_one hρ hr).mul_right D
  have hs := Summable.of_norm_bounded hg hz
  refine ⟨L,fun m hm => ⟨∑' i : ℕ, ρ ^ i * D,tsum_nonneg (fun _ => by positivity),?_⟩⟩
  filter_upwards [hm] with n hn
  have ht := ((summable_nat_add_iff (m n)).mpr hs).norm
  have hp : ρ ^ (m n) ≤ scale (-w) n := by
    refine (pow_le_pow_of_le_one hρ hr.le hn).trans ?_
    rw [scale,mul_comm (-w),Real.exp_nat_mul,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hL.le _
  rw [Pi.sub_apply,← hs.sum_add_tsum_nat_add (m n),sub_add_cancel_left,norm_neg,
    ← hg.tsum_mul_right]
  refine (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum ?_ (hg.mul_right _))
  intro i
  apply (hz _).trans
  rw [pow_add,mul_right_comm]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

end TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation
