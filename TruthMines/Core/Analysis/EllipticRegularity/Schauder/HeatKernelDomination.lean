/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.HeatKernelMoments

/-! # Uniform Gaussian domination on compact positive-time intervals

The actual iterated heat kernel derivatives have integrable pointwise
envelopes uniform in time on compact positive-time intervals and in the
spatial variable on a neighborhood. These bounds justify differentiation
under Bochner integration.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem heatFactor_antitone {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) :
    heatFactor E t ≤ heatFactor E a := by
  unfold heatFactor
  apply inv_anti₀
  · positivity
  · exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hat (by positivity))
      (by positivity)

omit [MeasurableSpace E] [BorelSpace E] in
/-- All spatial derivatives have a Gaussian envelope uniform on a compact
subinterval of strictly positive times. -/
theorem heatKernel_uniform_decay {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ z : E,
      ‖iteratedFDeriv ℝ n (heatKernel t) z‖ ≤ C * gaussian ((4*b)⁻¹/2) z := by
  have hb : 0 < b := ha.trans_le hab
  let B := (4*b)⁻¹
  let A := (4*a)⁻¹
  have hB : 0 < B := by dsimp [B]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨P,hP,hPD⟩ := gaussian_polynomial_dominated (E := E) hB n
  let C := (n.factorial : ℝ) * heatFactor E a * (1+2*A)^n
  have hC : 0 ≤ C := by
    have := heatFactor_pos (E := E) ha
    dsimp [C]
    positivity
  refine ⟨C*P,mul_nonneg hC hP,?_⟩
  intro t ht z
  have htpos := ha.trans_le ht.1
  have hlo : B ≤ (4*t)⁻¹ :=
    inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  have hhi : (4*t)⁻¹ ≤ A :=
    inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left ht.1 (by positivity))
  have hg : gaussian ((4*t)⁻¹) z ≤ gaussian B z := by
    unfold gaussian
    apply Real.exp_le_exp.mpr
    nlinarith [norm_nonneg z]
  have hp : 1+2*(4*t)⁻¹*(1+‖z‖) ≤ (1+2*A)*(1+‖z‖) := by
    nlinarith [norm_nonneg z]
  have hk : heatKernel t z ≤ heatFactor E a * gaussian B z := by
    exact mul_le_mul (heatFactor_antitone ha ht.1) hg (Real.exp_pos _).le
      (heatFactor_pos ha).le
  have hK := heatKernel_pos htpos z
  have hF := heatFactor_pos (E := E) ha
  have hG : 0 < gaussian B z := Real.exp_pos _
  calc
    _ ≤ (n.factorial:ℝ)*heatKernel t z*(1+2*(4*t)⁻¹*(1+‖z‖))^n :=
      heatKernel_derivative_bound htpos n z
    _ ≤ (n.factorial:ℝ)*(heatFactor E a * gaussian B z)*((1+2*A)*(1+‖z‖))^n := by
      gcongr
    _ = C * ((1+‖z‖)^n * gaussian B z) := by dsimp [C]; rw [mul_pow]; ring
    _ ≤ C * (P * gaussian (B/2) z) := mul_le_mul_of_nonneg_left (hPD z) hC
    _ = _ := by ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- Translation of the spatial center within a unit ball still admits a
single integrable Gaussian envelope. -/
theorem heatKernel_local_domination {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (n : ℕ) (x₀ : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x ∈ Metric.ball x₀ 1, ∀ y : E,
      ‖iteratedFDeriv ℝ n (heatKernel t) (x-y)‖ ≤
        C * gaussian ((4*b)⁻¹/4) (y-x₀) := by
  obtain ⟨C,hC,hD⟩ := heatKernel_uniform_decay (E := E) ha hab n
  have hb : 0 < b := ha.trans_le hab
  let B := (4*b)⁻¹/2
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨C * Real.exp B, mul_nonneg hC (Real.exp_pos _).le, ?_⟩
  intro t ht x hx y
  have hxx : ‖x-x₀‖ ≤ 1 := by
    exact (by simpa only [Metric.mem_ball, dist_eq_norm] using hx : ‖x-x₀‖ < 1).le
  have htri : ‖y-x₀‖ ≤ ‖x-y‖ + 1 := by
    calc
      _ ≤ ‖y-x‖ + ‖x-x₀‖ := by simpa only [dist_eq_norm] using dist_triangle y x x₀
      _ ≤ _ := by rw [norm_sub_rev y x]; exact add_le_add le_rfl hxx
  have hsq : ‖y-x₀‖^2 ≤ 2*‖x-y‖^2+2 :=
    (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
      (by nlinarith [sq_nonneg (‖x-y‖-1)])
  have hg : gaussian B (x-y) ≤ Real.exp B * gaussian (B/2) (y-x₀) := by
    unfold gaussian
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hB.le (sub_nonneg.mpr hsq)]
  calc
    _ ≤ C * gaussian B (x-y) := hD t ht _
    _ ≤ C * (Real.exp B * gaussian (B/2) (y-x₀)) := mul_le_mul_of_nonneg_left hg hC
    _ = _ := by
      dsimp [B]
      ring_nf

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
