module

public import TruthMines.Results.NewtonResistance.MeanBound
public import TruthMines.Results.NewtonResistance.RimIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At least one phase realizes the averaged lower bound for the saving.
We use this with both a nonzero amplitude and amplitude zero. -/

@[expose] public noncomputable section

open scoped Classical
open scoped Real
open MeasureTheory Set Metric Filter Topology
namespace TruthMines.Results.NewtonResistance

theorem comparison_integral (L N A : ℝ) :
    2 * (∫ d in (0 : ℝ)..L, comparison L N A d) =
      L - L ^ 3 / 3 + A ^ 2 / 4 * ((N * L) ^ 2 / 30 - 1 / 3) * L ^ 3 - 24 * L ^ 4 := by
  let a := (1 - L) / 2 - A ^ 2 / 8 * L ^ 2 - 12 * L ^ 3
  let b := 1 - L / 2 + A ^ 2 / 8 * 4 * L
  let c := 1 / 4 + A ^ 2 / 8 * (N ^ 2 * L ^ 2 - 4)
  let d := -(A ^ 2 / 8) * 2 * N ^ 2 * L
  let e := A ^ 2 / 8 * N ^ 2
  have he : comparison L N A = fun x => a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4 := by
    ext x
    unfold comparison window a b c d e
    ring
  rw [he, integrate_quartic]
  unfold a b c d e
  ring

variable {L : ℝ} {n : ℕ} {c : ℂ}

theorem trial_saving (hL : 0 ≤ L) (hL' : L ≤ 1 / 2) (hn : (n : ℝ) * L ≤ 6)
    (hn' : 5 ≤ (n : ℝ) * L) (hc : ‖c‖ ≤ 1 / 1000) :
    ∃ z, ‖z‖ = ‖c‖ ∧
      π * (L - L ^ 3 / 3 + ‖c‖ ^ 2 / 8 * L ^ 3 - 24 * L ^ 4) ≤ saving (trial L n z) := by
  obtain ⟨hint, heq⟩ := mean_integral c (localGain L n) (fun z => gain_integrable (trial L n z))
  obtain ⟨hi, hi'⟩ := integrate_rim hL (by linarith)
    (show Continuous (comparison L n ‖c‖) by unfold comparison window; fun_prop)
  have h := polar_lower hint hi (mean_pointwise hL hL' hn hc)
  rw [heq, hi', mul_comm 2 π, mul_assoc, comparison_integral] at h
  obtain ⟨z, hz, hz'⟩ := realize_mean c (fun z => ∫ x in disk, localGain L n z x)
  refine ⟨z, hz, le_trans ?_ (h.trans hz')⟩
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  have h5 : 1 / 2 ≤ ((n : ℝ) * L) ^ 2 / 30 - 1 / 3 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h5 (show 0 ≤ ‖c‖ ^ 2 * L ^ 3 by positivity)]

theorem frequency (hL : 0 < L) (hL' : L ≤ 1) :
    ∃ n : ℕ, 5 ≤ (n : ℝ) * L ∧ (n : ℝ) * L ≤ 6 := by
  refine ⟨⌈5 / L⌉₊, (div_le_iff₀ hL).mp (Nat.le_ceil _), ?_⟩
  have h := Nat.ceil_lt_add_one (show 0 ≤ 5 / L by positivity)
  have hh := mul_le_mul_of_nonneg_right h.le hL.le
  rw [add_mul, div_mul_cancel₀ _ hL.ne'] at hh
  linarith

end TruthMines.Results.NewtonResistance
