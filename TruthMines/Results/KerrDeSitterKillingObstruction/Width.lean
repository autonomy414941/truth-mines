module

public import TruthMines.Results.KerrDeSitterKillingObstruction.Factors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Concavity in x² gives a single closed interval with nonempty interior. -/
@[expose] public noncomputable section
open Set Filter Matrix
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Coordinate
namespace TruthMines.Results.KerrDeSitterKillingObstruction

namespace Parameters

variable {b : Parameters} {l u ω r x m : ℝ}

private theorem interpolate (b : Parameters) (ω r m x : ℝ) :
    m^2*b.B ω r x = x^2*b.B ω r m +
      (m^2-x^2)*(b.B ω r 0 +
        (b.Λ/3*b.a^2*b.U ω r^2 + b.Δ r*(b.a*ω)^2)*m^2*x^2) := by
  unfold B J W
  ring

theorem interval (h : b.Exterior l u) (hr : r ∈ Ioo l u) (a : 0 < b.B ω r 0)
    (hm : 0 < m) (z : b.B ω r m = 0) (x : ℝ) :
    x ∈ Icc (-m) m ↔ 0 ≤ b.B ω r x := by
  have q := b.interpolate ω r m x
  rw [z,mul_zero,zero_add] at q
  have := h.delta hr
  have := h.2.1
  have y : 0 < b.B ω r 0 + (b.Λ/3*b.a^2*b.U ω r^2 + b.Δ r*(b.a*ω)^2)*m^2*x^2 := by
    positivity
  have eq : x ∈ Icc (-m) m ↔ 0 ≤ m^2-x^2 := by
    rw [sub_nonneg,sq_le_sq,abs_of_pos hm,abs_le,mem_Icc]
  rw [← mul_nonneg_iff_of_pos_left (sq_pos_of_pos hm),q,mul_nonneg_iff_of_pos_right y,eq]

theorem width (h : b.Exterior l u) (hr : r ∈ Ioo l u) (a : 0 < b.B ω r 0) :
    ∃ m ∈ Ioo (0:ℝ) 1, b.B ω r m = 0 := by
  have endval : b.B ω r 1 < 0 := by simpa [B,J,W] using h.delta hr
  have c : Continuous (b.B ω r) := by unfold B J W; fun_prop
  exact intermediate_value_Ioo' zero_le_one c.continuousOn
    (show (0:ℝ) ∈ Ioo (b.B ω r 1) (b.B ω r 0) from ⟨endval,a⟩)

end Parameters

end TruthMines.Results.KerrDeSitterKillingObstruction
