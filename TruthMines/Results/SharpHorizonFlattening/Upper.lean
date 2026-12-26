/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpHorizonFlattening.Statement
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.Results.SharpHorizonFlattening

public theorem arc_deriv {h : ℝ → ℝ} (hc : Continuous h) (p x : ℝ) :
    HasDerivAt (arc h p) (h x) x :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

public theorem density_int (m : Meridian) {j : ℝ → ℝ} (hj : Continuous j) {l d : ℝ} (hld : l ≤ d)
    (sub : Icc l d ⊆ Icc m.a m.b) {u : ℝ → ℝ}
    (hu : ∀ x ∈ Icc l d, DifferentiableAt ℝ u x)
    (hc : ContinuousOn (deriv u) (Icc l d)) :
    IntervalIntegrable (fun x => m.r x / m.h x * deriv u x ^ 2 - (deriv m.p x + m.h x * m.r x ^ 3 * j x ^ 2) * u x ^ 2)
      volume l d := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hld]
  have hr : ContinuousOn m.r (Icc l d) :=
    fun x hx => (m.smooth_r x (sub hx)).continuousAt.continuousWithinAt
  have hp : ContinuousOn (deriv m.p) (Icc l d) :=
    fun x hx => ((m.smooth_p x (sub hx)).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hv : ContinuousOn u (Icc l d) :=
    fun x hx => (hu x hx).continuousAt.continuousWithinAt
  exact ((hr.div m.smooth_h.continuous.continuousOn
    (fun x hx => (m.speed x (sub hx)).ne')).mul (hc.pow 2)).sub ((hp.add ((m.smooth_h.continuous.continuousOn.mul (hr.pow 3)).mul (hj.continuousOn.pow 2))).mul (hv.pow 2))

/- On each side of a parallel take u = t^(2/3) for t affine in arclength.
Then (du/ds)² + 2u d²u/ds² vanishes, so the energy is a boundary term. -/
private noncomputable def probe (t : ℝ → ℝ) (x : ℝ) := t x ^ (2 / 3 : ℝ)

private noncomputable def flux (m : Meridian) (k : ℝ) (t : ℝ → ℝ) (x : ℝ) :=
  -m.p x * t x ^ (4 / 3 : ℝ) + (4 / 3) * k * m.r x * t x ^ (1 / 3 : ℝ)

private theorem probe_formula (m : Meridian) {l d k : ℝ} (hld : l ≤ d)
    (sub : Icc l d ⊆ Icc m.a m.b) {t : ℝ → ℝ}
    (ht : ∀ x ∈ Icc l d, 0 < t x)
    (hd : ∀ x, HasDerivAt t (k * m.h x) x) :
    (∀ x ∈ Icc l d, DifferentiableAt ℝ (probe t) x) ∧
    ContinuousOn (deriv (probe t)) (Icc l d) ∧
    energy m (fun _ => 0) (probe t) l d = flux m k t d - flux m k t l := by
  have hdv : ∀ x ∈ Icc l d, HasDerivAt (probe t)
      (k * m.h x * (2 / 3) * t x ^ (2 / 3 - 1 : ℝ)) x :=
    fun x hx => (hd x).rpow_const (Or.inl (ht x hx).ne')
  have hv : ∀ x ∈ Icc l d, DifferentiableAt ℝ (probe t) x :=
    fun x hx => (hdv x hx).differentiableAt
  have ct : Continuous t := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hc : ContinuousOn (deriv (probe t)) (Icc l d) := by
    refine ContinuousOn.congr (f := fun x => k * m.h x * (2 / 3) * t x ^ (2 / 3 - 1 : ℝ))
      ?_ (fun x hx => (hdv x hx).deriv)
    exact (((continuous_const.mul m.smooth_h.continuous).mul continuous_const).continuousOn).mul
      (ct.continuousOn.rpow_const fun x hx => Or.inl (ht x hx).ne')
  refine ⟨hv, hc, intervalIntegral.integral_eq_sub_of_hasDerivAt ?_
    (density_int m (continuous_const (y := (0 : ℝ))) hld sub hv hc)⟩
  rw [uIcc_of_le hld]
  intro x hx
  have h := ht x hx
  have h0 := (m.speed x (sub hx)).ne'
  have hp := ((m.smooth_p x (sub hx)).differentiableAt (by simp)).hasDerivAt
  have hr := m.slope x (sub hx)
  have h1 := (hd x).rpow_const (p := (4 / 3 : ℝ)) (Or.inl h.ne')
  have h2 := (hd x).rpow_const (p := (1 / 3 : ℝ)) (Or.inl h.ne')
  convert (hp.neg.mul h1).add ((hr.const_mul (4 / 3 * k)).mul h2) using 1
  · rfl
  rw [(hdv x hx).deriv]
  unfold probe
  rw [mul_pow, ← Real.rpow_mul_natCast h.le, ← Real.rpow_mul_natCast h.le]
  norm_num
  field_simp
  ring

public theorem upper : Real.pi * (4 : ℝ) ^ (1 / 3 : ℝ) / 2 ∈ upperBounds ratios := by
  rintro q ⟨m, hs, c, hc, rfl⟩
  let s := arc m.h c
  have ds : ∀ x, HasDerivAt s (m.h x) x := arc_deriv m.smooth_h.continuous c
  have sm : StrictMonoOn s (Icc m.a m.b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x _ => (ds x).continuousAt.continuousWithinAt)
    intro x hx
    rw [(ds x).deriv]
    exact m.speed x (interior_subset hx)
  have ca : c ∈ Icc m.a m.b := Ioo_subset_Icc_self hc
  have ha := left_mem_Icc.mpr m.lt.le
  have hb := right_mem_Icc.mpr m.lt.le
  have sc : s c = 0 := by simp [s, arc]
  have ha' : 0 < -s m.a := by linarith [sm ha ca hc.1]
  have hb' : 0 < s m.b := by linarith [sm ca hb hc.2]
  let A := -s m.a
  let B := s m.b
  let u := fun x => 1 + (-3 / A) * s x
  let v := fun x => 1 + (3 / B) * s x
  have la : Icc m.a c ⊆ Icc m.a m.b := Icc_subset_Icc le_rfl hc.2.le
  have lb : Icc c m.b ⊆ Icc m.a m.b := Icc_subset_Icc hc.1.le le_rfl
  obtain ⟨hu, cu, eu⟩ := probe_formula m hc.1.le la (t := u) (k := -3 / A)
    (fun x hx => by
      have h : s x ≤ 0 := sc ▸ sm.monotoneOn (la hx) ca hx.2
      exact add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by norm_num) ha'.le) h))
    (fun x => ((ds x).const_mul (-3 / A)).const_add 1)
  obtain ⟨hv, cv, ev⟩ := probe_formula m hc.2.le lb (t := v) (k := 3 / B)
    (fun x hx => by
      have h : 0 ≤ s x := sc ▸ sm.monotoneOn ca (lb hx) hx.1
      exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (div_nonneg (by norm_num) hb'.le) h))
    (fun x => ((ds x).const_mul (3 / B)).const_add 1)
  have stab := hs c hc (probe u) (probe v) hu cu hv cv (by simp [probe, u, v, sc])
  have hA : 0 < A := ha'
  have hB : 0 < B := hb'
  have ua : u m.a = 4 := by
    change 1 + (-3 / A) * s m.a = 4
    rw [show s m.a = -A from (neg_neg _).symm]
    field_simp
    ring
  have vb : v m.b = 4 := by
    change 1 + (3 / B) * B = 4
    field_simp
    ring
  have four : (4 : ℝ) ^ (4 / 3 : ℝ) = 4 * (4 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add (by norm_num : (0:ℝ) < 4),
      Real.rpow_one]
  rw [eu, ev] at stab
  unfold flux at stab
  rw [ua, vb, show u c = 1 by simp [u, sc], show v c = 1 by simp [v, sc],
    m.north.1, m.north.2.1, m.south.1, m.south.2.1, four] at stab
  simp only [Real.one_rpow] at stab
  field_simp at stab
  have hl : arc m.h m.a m.b = A + B := by
    unfold A B s arc
    rw [← intervalIntegral.integral_symm,
      intervalIntegral.integral_add_adjacent_intervals (m.smooth_h.continuous.intervalIntegrable _ _)
        (m.smooth_h.continuous.intervalIntegrable _ _)]
  rw [hl, div_le_iff₀ (by positivity : 0 < A + B)]
  have hz : 0 < (4:ℝ) ^ (1 / 3 : ℝ) := by positivity
  have hbound : 2 * m.r c * (A+B) ≤ (4:ℝ) ^ (1 / 3 : ℝ) * (A+B)^2 := by
    nlinarith only [stab, mul_nonneg hz.le (sq_nonneg (A-B))]
  apply le_of_mul_le_mul_right _ (show 0 < A+B by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left hbound Real.pi_pos.le]

end TruthMines.Results.SharpHorizonFlattening
