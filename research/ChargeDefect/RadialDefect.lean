/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lower bound for the angular mass on the fixed shell

Here U is the squared angular norm of a spinor, e is the angular norm of
its radial covariant derivative. Squaring the penalized mass gives a
rational integrating factor with room to absorb the connection error.
-/

public section
open Set
noncomputable section
namespace TruthMines.RadialDefect

def weight (q x : ℝ) := x * (1 + q * x)

def penalty (q S : ℝ) (e U : ℝ → ℝ) (x : ℝ) :=
  U x + 4 * ∫ y in x..S, weight q y * (e y)^2

def factor (q x : ℝ) := x⁻¹ + q

def control (q : ℝ) (H : ℝ → ℝ) (x : ℝ) :=
  (H x)^2 * (factor q x)^3

variable {q x S R : ℝ} {e U H : ℝ → ℝ}

theorem penalty_deriv (he : Continuous e) (hu : DifferentiableAt ℝ U x) :
    HasDerivAt (penalty q S e U)
      (deriv U x - 4 * weight q x * (e x)^2) x := by
  have hf : Continuous (fun y => weight q y * (e y)^2) := by
    unfold weight
    fun_prop
  have hg := intervalIntegral.integral_hasDerivAt_left (hf.intervalIntegrable x S)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  convert hu.hasDerivAt.add (hg.const_mul 4) using 1 <;> try rfl
  ring

theorem control_deriv (hx : 0 < x) (hq : 0 < q) {d : ℝ} (hd : HasDerivAt H d x) :
    HasDerivAt (control q H)
      (H x * (factor q x)^3 / weight q x * (2 * weight q x * d - 3 * H x)) x := by
  have hf : HasDerivAt (factor q) (-factor q x / weight q x) x := by
    convert (hasDerivAt_inv hx.ne').add_const q using 1 <;> try rfl
    unfold factor weight
    have hp : 0 < 1 + q*x := by positivity
    field_simp
  convert (hd.pow 2).mul (hf.pow 3) using 1 <;> try rfl
  have hp : 0 < weight q x := by unfold weight; positivity
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- Complete the square before differentiating the rational control. -/
theorem young_bound {U₀ N e₀ w d : ℝ} (hw : 0 < w) (hN : N^2 = U₀)
    (hd : d ≤ 5 / (4 * w) * U₀ + 2 * N * e₀) :
    2 * w * (d - 4 * w * e₀^2) ≤ 3 * U₀ := by
  have h := mul_le_mul_of_nonneg_left hd (show 0 ≤ 4 * w by positivity)
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ (by positivity : 4 * w ≠ 0)] at h
  nlinarith only [h, hN, sq_nonneg (N - 4 * w * e₀)]

theorem weight_pos (hx : 0 < x) (hq : 0 < q) : 0 < weight q x := by
  unfold weight
  positivity

theorem le_penalty (hx : 0 < x) (hq : 0 < q) (hxs : x ≤ S) :
    U x ≤ penalty q S e U x := by
  apply le_add_of_nonneg_right
  apply mul_nonneg (by norm_num)
  apply intervalIntegral.integral_nonneg hxs
  intro y hy
  exact mul_nonneg (weight_pos (hx.trans_le hy.1) hq).le (sq_nonneg _)

theorem control_antitone (hR : 0 < R) (hq : 0 < q) (he : Continuous e)
    (hu : ∀ x ∈ Icc R S, DifferentiableAt ℝ U x)
    (hd : ∀ x ∈ Icc R S, ∃ N : ℝ, N^2 = U x ∧
      deriv U x ≤ 5 / (4 * weight q x) * U x + 2 * N * e x) :
    AntitoneOn (control q (penalty q S e U)) (Icc R S) := by
  have hc := fun (x : ℝ) (hx : x ∈ Icc R S) =>
    control_deriv (hR.trans_le hx.1) hq (penalty_deriv (S := S) (q := q) he (hu x hx))
  apply antitoneOn_of_deriv_nonpos (convex_Icc R S)
  · exact fun x hx => (hc x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hc x (interior_subset hx)).differentiableAt.differentiableWithinAt
  intro x hx
  have hxs := interior_subset hx
  have hx0 := hR.trans_le hxs.1
  obtain ⟨N, hn, hD⟩ := hd x hxs
  have hw := weight_pos hx0 hq
  have hp := le_penalty (e := e) (U := U) hx0 hq hxs.2
  have hp0 : 0 ≤ penalty q S e U x := (hn ▸ sq_nonneg N : 0 ≤ U x).trans hp
  have hf : 0 < factor q x := by unfold factor; positivity
  rw [(hc x hxs).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr ((young_bound hw hn hD).trans (by linarith)))

/-- The angular mass dominates the total order-q² defect by an arbitrarily
large fixed factor. It suffices to have a single distant nonvanishing sphere. -/
theorem shell_nonvanishing {C K : ℝ} (hR : 1 ≤ R) (hrs : R ≤ S)
    (hq : 0 < q) (hq1 : q ≤ 1) (he : Continuous e)
    (hu : ∀ x ∈ Icc R S, DifferentiableAt ℝ U x)
    (hd : ∀ x ∈ Icc R S, ∃ N : ℝ, N^2 = U x ∧
      deriv U x ≤ 5 / (4 * weight q x) * U x + 2 * N * e x)
    (hfar : 1 ≤ U S)
    (hbudget : (∫ x in R..S, weight q x * (e x)^2) ≤ C * q^2)
    (hsmall : 8 * (K + 4 * C)^2 * q < 1) :
    K * q^2 < U R := by
  have hR0 : 0 < R := by linarith
  have hS0 := hR0.trans_le hrs
  have hl := control_antitone hR0 hq he hu hd (left_mem_Icc.mpr hrs)
    (right_mem_Icc.mpr hrs) hrs
  have hp : penalty q S e U S = U S := by simp [penalty]
  have hfS : q ≤ factor q S := le_add_of_nonneg_left (by positivity)
  have hfR : factor q R ≤ 2 := by
    unfold factor
    linarith [inv_le_one_of_one_le₀ hR]
  have hf0 : 0 < factor q R := by unfold factor; positivity
  have hs : q^3 ≤ control q (penalty q S e U) S := by
    unfold control
    rw [hp]
    have h1 : 1 ≤ U S ^ 2 := one_le_pow₀ hfar
    exact (pow_le_pow_left₀ hq.le hfS 3).trans
      (le_mul_of_one_le_left (pow_nonneg (hq.le.trans hfS) _) h1)
  have hp0 : 0 ≤ penalty q S e U R := by
    obtain ⟨N, hn, _⟩ := hd R (left_mem_Icc.mpr hrs)
    exact (hn ▸ sq_nonneg N : 0 ≤ U R).trans (le_penalty hR0 hq hrs)
  by_contra! h
  have hr : penalty q S e U R ≤ (K + 4 * C) * q^2 := by
    unfold penalty
    linarith
  have hupper : control q (penalty q S e U) R ≤
      ((K + 4 * C) * q^2)^2 * 2^3 :=
    mul_le_mul (pow_le_pow_left₀ hp0 hr 2) (pow_le_pow_left₀ hf0.le hfR 3)
      (by positivity) (sq_nonneg _)
  have hlt := mul_lt_mul_of_pos_right hsmall (by positivity : 0 < q^3)
  linarith only [hs.trans (hl.trans hupper), hlt]

end TruthMines.RadialDefect
end
end
