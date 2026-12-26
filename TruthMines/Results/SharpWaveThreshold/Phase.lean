/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpWaveThreshold.Parameters
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace TruthMines.Results.SharpWaveThreshold

namespace Data

variable {β : ℝ} (m : Data β) {r : ℝ} {j : ℕ}

/-- Match neighboring uncut solutions at their common edge. The phase here
is a real logarithmic amplitude. -/
def height : ℕ → ℝ
  | 0 => level 0
  | k+1 => height k - ∫ t in m.s k..m.s (k+1), m.a k t

def phase (j : ℕ) (r : ℝ) : ℝ := (∫ t in m.s j..r, m.a j t) - m.height j

theorem meet (j : ℕ) :
    m.phase j (m.s (j+1)) = m.phase (j+1) (m.s (j+1)) := by
  simp [phase, height]

theorem phase_edge (j : ℕ) : m.phase j (m.s j) = -m.height j := by simp [phase]

theorem phase_deriv (j : ℕ) (t : ℝ) : HasDerivAt (m.phase j) (m.a j t) t := by
  have hc := (m.smooth j).continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).sub_const _

theorem phase_smooth (j : ℕ) : ContDiff ℝ ∞ (m.phase j) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (m.phase_deriv j t).differentiableAt,?_⟩
  rw [show deriv (m.phase j) = m.a j from funext fun t => (m.phase_deriv j t).deriv]
  exact m.smooth j

theorem stage_slope (hr : r ∈ m.stage j) : m.B j/200 ≤ m.a j r ∧ m.a j r ≤ 4*m.B j :=
  let h := m.slope j r (mem_of_mem_nhds (m.inside hr))
  ⟨h.2.1,h.2.2.1⟩

private theorem variation {x y : ℝ} (hx : x ∈ m.stage j) (hy : y ∈ m.stage j) (hxy : x ≤ y) :
    m.B j/200 * (y-x) ≤ m.phase j y-m.phase j x ∧
    m.phase j y-m.phase j x ≤ 4*m.B j * (y-x) := by
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope _ _ hxy
    (m.phase_smooth j).continuous.continuousOn (fun z _ => m.phase_deriv j z)
  have h := m.stage_slope (j := j) (r := t) ⟨hx.1.trans ht.1.le,ht.2.le.trans hy.2⟩
  rw [eq_div_iff (sub_pos.mpr hxy).ne'] at he
  rw [← he]
  exact ⟨mul_le_mul_of_nonneg_right h.1 (sub_nonneg.mpr hxy.le),
    mul_le_mul_of_nonneg_right h.2 (sub_nonneg.mpr hxy.le)⟩

theorem height_lower (j : ℕ) : level j/200 ≤ m.height j := by
  induction j with
  | zero => rw [height]; linarith [level_big 0]
  | succ j ih =>
    have hi := (m.decreasing (Nat.lt_succ_self j)).le
    have h := (m.variation (m.in_stage j (left_mem_Icc.mpr hi))
      (m.in_stage j (right_mem_Icc.mpr hi)) hi).1
    rw [m.meet, m.phase_edge, m.phase_edge, m.step j] at h
    rw [level_succ]
    linarith only [h,m.span j,ih]

theorem phase_decay (hr : r ∈ m.stage j) : m.phase j r ≤ -(2:ℝ)^j := by
  have hj : m.s j ∈ m.stage j :=
    m.in_stage j (right_mem_Icc.mpr (m.decreasing (Nat.lt_succ_self j)).le)
  have hu : m.phase j r ≤ -m.height j + level j/1000 := by
    rcases le_total r (m.s j) with h | h
    · have h1 := (m.variation hr hj h).1
      rw [m.phase_edge] at h1
      linarith [level_big j, mul_nonneg (m.B_pos j).le (sub_nonneg.mpr h)]
    · have h1 := (m.variation hj hr h).2
      rw [m.phase_edge] at h1
      have h2 := hr.2
      unfold Mesh.e at h2
      linarith only [h1,m.span j,level_big j,mul_le_mul_of_nonneg_left h2 (m.B_pos j).le]
  have hlo := m.height_lower j
  unfold level at hu hlo
  linarith [show 0 < (2:ℝ)^j by positivity]

def before (j : ℕ) :=
  Icc (m.s (j+1)-m.e (j+1)) (m.s (j+1)-m.e (j+1)/2)

def after (j : ℕ) :=
  Icc (m.s (j+1)+m.e (j+1)/2) (m.s (j+1)+m.e (j+1))

theorem before_sub (j : ℕ) : m.before j ⊆ m.seam j :=
  Icc_subset_Icc le_rfl (by linarith [m.e_pos (j+1)])

theorem after_sub (j : ℕ) : m.after j ⊆ m.seam j :=
  Icc_subset_Icc (by linarith [m.e_pos (j+1)]) le_rfl

private theorem switch {x y : ℝ} (hx : x ∈ m.seam j) (hy : y ∈ m.seam j)
    (hxy : m.e (j+1)/2 ≤ y-x) :
    (2:ℝ)^j ≤ (m.phase j y-m.phase (j+1) y) - (m.phase j x-m.phase (j+1) x) := by
  have hlt : x < y := by linarith [m.e_pos (j+1)]
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope _ _ hlt
    ((m.phase_smooth j).continuous.sub (m.phase_smooth (j+1)).continuous).continuousOn
    (fun z _ => (m.phase_deriv j z).fun_sub (m.phase_deriv (j+1) z))
  rw [eq_div_iff (sub_pos.mpr hlt).ne'] at he
  simp only [Pi.sub_apply] at he
  have hg := m.gap (j := j) (t := t) ⟨hx.1.trans ht.1.le,ht.2.le.trans hy.2⟩
  have hw : m.d j/4000000 ≤ y-x := by
    unfold Mesh.e at hxy
    linarith [(m.comparable j).2]
  have h1 := mul_le_mul hg hw (by linarith [m.width j]) (by linarith [m.B_pos j])
  have h2 := m.span j
  unfold level at h2
  linarith only [h1,h2,he,show 0 < (2:ℝ)^j by positivity]

theorem before_decay (hr : r ∈ m.before j) :
    m.phase j r-m.phase (j+1) r ≤ -(2:ℝ)^j := by
  have hj : m.s (j+1) ∈ m.seam j :=
    ⟨sub_le_self _ (m.e_pos _).le,le_add_of_nonneg_right (m.e_pos _).le⟩
  have h := m.switch (m.before_sub j hr) hj (by linarith [hr.2])
  rw [m.meet] at h
  linarith

theorem after_decay (hr : r ∈ m.after j) :
    m.phase (j+1) r-m.phase j r ≤ -(2:ℝ)^j := by
  have hj : m.s (j+1) ∈ m.seam j :=
    ⟨sub_le_self _ (m.e_pos _).le,le_add_of_nonneg_right (m.e_pos _).le⟩
  have h := m.switch hj (m.after_sub j hr) (by linarith [hr.1])
  rw [m.meet] at h
  linarith

end Data

end TruthMines.Results.SharpWaveThreshold
