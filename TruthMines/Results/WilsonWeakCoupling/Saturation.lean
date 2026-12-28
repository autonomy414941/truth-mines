module

public import TruthMines.Results.WilsonWeakCoupling.Gauss

/-!
# Saturation at the top in the real cone
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonWeakCoupling

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory SU2WilsonBessel
open WilsonTransfer WilsonThermal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped ENNReal InnerProductSpace

variable {L : ℕ} [NeZero L]

private theorem state_norm {g : State L} {A : C(Slice L, ℝ)}
    (ha : (g.1 : Slice L → ℂ) =ᵐ[law L] fun U => (A U : ℂ)) :
    ‖g‖ ^ 2 = mass (law L) (A * A) := by
  apply Complex.ofReal_inj.mp
  change ((‖g.1‖ ^ 2 : ℝ) : ℂ) = ↑(∫ U, A U * A U ∂(law L))
  have inn (x : WilsonLinkL2 2 (SliceLink (cube L))) :
      ⟪x, x⟫_ℂ = (‖x‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K x
  rw [Complex.ofReal_pow, ← inn, L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [ha] with U hu
  rw [hu, show ⟪(A U : ℂ), (A U : ℂ)⟫_ℂ = (‖(A U : ℂ)‖ : ℂ) ^ 2 from
    inner_self_eq_norm_sq_to_K _, Complex.norm_real, ← Complex.ofReal_pow,
    Real.norm_eq_abs, sq_abs, sq]

private theorem real_output {s : ℝ} {g : State L} {A : C(Slice L, ℝ)}
    (ha : (g.1 : Slice L → ℂ) =ᵐ[law L] fun U => (A U : ℂ)) :
    ((spatialPhysicalWilsonTransfer (s^2) g).1 : Slice L → ℂ) =ᵐ[law L]
      fun U => ((bare L s).step (law L) A U : ℂ) := by
  filter_upwards [physical_output s g] with U hu
  rw [hu, output_eq, Weight.step_apply, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [ha] with V hv
  rw [hv, Complex.ofReal_mul]

/-- Nonnegative domination and the physical norm bound force equality
everywhere. No operator norm estimate on the unprojected kernel is needed. -/
theorem saturate {v s : ℝ} (hv : 0 < v)
    (hn : ∀ g : State L, ‖spatialPhysicalWilsonTransfer (s^2) g‖ ≤ v * ‖g‖)
    {A : C(Slice L, ℝ)} {g : State L}
    (ha : (g.1 : Slice L → ℂ) =ᵐ[law L] fun U => (A U : ℂ))
    (hnn : ∀ U, 0 ≤ A U) (h : ∀ U, v * A U ≤ (bare L s).step (law L) A U) :
    (bare L s).step (law L) A = v • A := by
  let B := (bare L s).step (law L) A
  have he := pow_le_pow_left₀ (norm_nonneg _) (hn g) 2
  rw [state_norm (real_output ha), mul_pow, state_norm ha] at he
  let D := B * B - v^2 • (A * A)
  have hd (U) : D U = B U ^ 2 - (v * A U) ^ 2 := by
    change B U * B U - v^2 * (A U * A U) = _
    ring
  have hD (U) : 0 ≤ D U := by
    rw [hd]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (mul_nonneg hv.le (hnn U)) (h U) 2)
  apply ContinuousMap.ext
  intro U
  refine le_antisymm (le_of_not_gt fun hp => ?_) (h U)
  have hd' : 0 < D U := by
    rw [hd]
    exact sub_pos.mpr (pow_lt_pow_left₀ hp (mul_nonneg hv.le (hnn U)) (by decide))
  have hm := mass_pos (law L) hD hd'
  dsimp only [D, B] at hm
  rw [map_sub, map_smul, smul_eq_mul] at hm
  exact (not_lt.mpr he) (sub_pos.mp hm)

end TruthMines.WilsonWeakCoupling
