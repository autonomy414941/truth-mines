/- SPDX-License-Identifier: MIT -/
module

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
public import TruthMines.Results.SharpHorizonFlattening.Upper
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace TruthMines.Results.SharpHorizonFlattening

/- Complete the square with the logarithmic arclength derivative z of
a positive supersolution. The boundary terms cancel at the join. -/
private theorem ground_bound (m : Meridian) {j : ℝ → ℝ} (hj : Continuous j) (z : ℝ → ℝ) (hz : ContDiff ℝ ∞ z)
    (hw : ∀ x ∈ Icc m.a m.b, deriv (fun y => m.p y + m.r y * z y) x + m.h x * m.r x ^ 3 * j x ^ 2 ≤
      -(m.h x * m.r x * z x ^ 2))
    {l d : ℝ} (hld : l ≤ d) (sub : Icc l d ⊆ Icc m.a m.b) {u : ℝ → ℝ}
    (hu : ∀ x ∈ Icc l d, DifferentiableAt ℝ u x)
    (hc : ContinuousOn (deriv u) (Icc l d)) :
    m.r d * z d * u d ^ 2 - m.r l * z l * u l ^ 2 ≤ energy m j u l d := by
  let F := fun x => m.r x * z x * u x ^ 2
  let D := fun x => (m.h x * m.p x * z x + m.r x * deriv z x) * u x ^ 2 +
    m.r x * z x * (2 * u x * deriv u x)
  have df : ∀ x ∈ Icc l d, HasDerivAt F (D x) x := by
    intro x hx
    have hd := ((m.slope x (sub hx)).mul
      ((hz.differentiable (by simp) x).hasDerivAt)).mul ((hu x hx).hasDerivAt.pow 2)
    simpa [F, D] using! hd
  have hr : ContinuousOn m.r (Icc l d) :=
    fun x hx => (m.smooth_r x (sub hx)).continuousAt.continuousWithinAt
  have hp : ContinuousOn m.p (Icc l d) :=
    fun x hx => (m.smooth_p x (sub hx)).continuousAt.continuousWithinAt
  have hv : ContinuousOn u (Icc l d) :=
    fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have cz : ContinuousOn z (Icc l d) := hz.continuous.continuousOn
  have cd : ContinuousOn (deriv z) (Icc l d) :=
    fun x _ => (hz.contDiffAt.derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable D volume l d := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hld]
    exact (((((m.smooth_h.continuous.continuousOn.mul hp).mul cz).add (hr.mul cd)).mul
      (hv.pow 2))).add ((hr.mul cz).mul ((continuousOn_const.mul hv).mul hc))
  have hi' := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
    (by rw [uIcc_of_le hld]; exact df) hi
  change F d - F l ≤ _
  rw [← hi']
  apply intervalIntegral.integral_mono_on hld hi (density_int m hj hld sub hu hc)
  intro x hx
  have h := sub hx
  have h0 := m.speed x h
  have r0 : 0 ≤ m.r x := by
    rcases h.1.eq_or_lt with h1 | h1
    · rw [← h1, m.north.1]
    rcases h.2.eq_or_lt with h2 | h2
    · rw [h2, m.south.1]
    exact (m.radius x ⟨h1,h2⟩).le
  have he := hw x h
  have hd := ((m.smooth_p x h).differentiableAt (by simp)).hasDerivAt.add
    ((m.slope x h).mul (hz.differentiable (by simp) x).hasDerivAt)
  change deriv (m.p + m.r * z) x + _ ≤ _ at he
  rw [hd.deriv] at he
  dsimp [D]
  have sq := mul_nonneg (div_nonneg r0 h0.le)
    (sq_nonneg (deriv u x - m.h x * z x * u x))
  have eq : m.r x / m.h x * (deriv u x - m.h x * z x * u x) ^ 2 =
      m.r x / m.h x * deriv u x ^ 2 - 2 * m.r x * z x * u x * deriv u x +
        m.h x * m.r x * z x ^ 2 * u x ^ 2 := by
    field_simp
    ring
  rw [eq] at sq
  linarith only [sq, mul_le_mul_of_nonneg_right he (sq_nonneg (u x))]

public theorem stable_of_ground (m : Meridian) {j : ℝ → ℝ} (hj : Continuous j) (z : ℝ → ℝ) (hz : ContDiff ℝ ∞ z)
    (hw : ∀ x ∈ Icc m.a m.b, deriv (fun y => m.p y + m.r y * z y) x + m.h x * m.r x ^ 3 * j x ^ 2 ≤
      -(m.h x * m.r x * z x ^ 2)) : Stable m j := by
  intro c hc u v hu cu hv cv h
  have left := ground_bound m hj z hz hw hc.1.le (Icc_subset_Icc le_rfl hc.2.le) hu cu
  have right := ground_bound m hj z hz hw hc.2.le (Icc_subset_Icc hc.1.le le_rfl) hv cv
  rw [m.north.1, h] at left
  rw [m.south.1] at right
  linarith

/-- A constant unit slope near an endpoint gives a flat polar cap. -/
public theorem flat_pole {r h : ℝ → ℝ} {p k : ℝ}
    (hc : Continuous h) (hr : r p = 0)
    (hs : ∀ᶠ x in 𝓝 p, HasDerivAt r (h x * k) x) : RegularPole r h p := by
  refine ⟨fun t => t * k, contDiffAt_id.mul contDiffAt_const, fun t => neg_mul t k, ?_⟩
  obtain ⟨s, hs', ho, hp⟩ := mem_nhds_iff.mp hs
  obtain ⟨a, b, hab, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hp)
  filter_upwards [Ioo_mem_nhds hab.1 hab.2] with x hx
  have hh : ∀ t ∈ uIcc p x, HasDerivAt r (h t * k) t := by
    intro t ht
    exact hs' (sub (ordConnected_Ioo.uIcc_subset hab hx ht))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hh
    ((hc.mul continuous_const).intervalIntegrable _ _)
  rw [hr, sub_zero, intervalIntegral.integral_mul_const] at he
  exact he.symm

end TruthMines.Results.SharpHorizonFlattening
