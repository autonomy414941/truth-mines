/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpWaveThreshold.Radial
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

theorem Growth.discard {f : Family} {S : Windows} (h : Growth S decay f) : Modest S f := by
  refine ⟨h.smooth,fun k => ?_⟩
  obtain ⟨C,hC,hb⟩ := (h.jets k).bound
  have hc : 0 < C := by linarith
  exact ⟨fun _ => zero_le_one,C,hC,fun j r hr => (hb j r hr).trans
    (mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (by simp)) (by positivity))⟩

namespace Data
variable {β : ℝ} (m : Data β) {j : ℕ} {r : ℝ}

/-- Off-diagonal and diagonal coefficients at the two transitions of a seam.
A real diagonal correction cancels the action of the adjoint coupling on
the packet that already solves its unperturbed equation. -/
def leftOff : Family := m.lo * m.leftRatio
def rightOff : Family := (fun j => m.hi (j+1)) * m.rightRatio
def leftDiag : Family := (fun _ _ => -1) * m.leftOff * m.up * m.leftRatio
def rightDiag : Family :=
  (fun _ _ => -1) * m.rightOff * (fun j => m.down (j+1)) * m.rightRatio

theorem left_off (hr : r ∉ m.before j) : m.leftOff j =ᶠ[𝓝 r] (fun _ => 0) := by
  filter_upwards [m.lo_zero hr] with t ht using by simp [leftOff,ht]

theorem right_off (hr : r ∉ m.after j) : m.rightOff j =ᶠ[𝓝 r] (fun _ => 0) := by
  filter_upwards [m.hi_zero hr] with t ht using by simp [rightOff,ht]

theorem left_diag (hr : r ∉ m.before j) : m.leftDiag j =ᶠ[𝓝 r] (fun _ => 0) := by
  filter_upwards [m.left_off hr] with t ht using by simp [leftDiag,ht]

theorem right_diag (hr : r ∉ m.after j) : m.rightDiag j =ᶠ[𝓝 r] (fun _ => 0) := by
  filter_upwards [m.right_off hr] with t ht using by simp [rightDiag,ht]

theorem leftOff_rapid (hb : 0 ≤ β) : Rapid m.leftOff := by
  have hl := (m.up_growth hb).restrict (T := m.before) fun _ => subset_univ _
  have ha := (m.a_modest hb).restrict (T := m.before) fun j _ h => (m.both (m.before_sub j h)).1
  exact ((defect_growth hl ha).left (m.ratio_before hb)).full fun _ _ hr => m.left_off hr

theorem rightOff_rapid (hb : 0 ≤ β) : Rapid m.rightOff := by
  have hl := (m.down_growth hb).step.restrict (T := m.after) fun _ => subset_univ _
  have ha := (m.a_modest hb).step.restrict (T := m.after) fun j _ h => (m.both (m.after_sub j h)).2
  exact ((defect_growth hl ha).left (m.ratio_after hb)).full fun _ _ hr => m.right_off hr

theorem leftDiag_rapid (hb : 0 ≤ β) : Rapid m.leftDiag := by
  have hf := ((modest_const whole (-1)).left (m.leftOff_rapid hb)).right (m.up_growth hb)
  exact ((hf.restrict (T := m.before) (fun _ => subset_univ _)).right
    (m.ratio_before hb).discard).full fun _ _ hr => m.left_diag hr

theorem rightDiag_rapid (hb : 0 ≤ β) : Rapid m.rightDiag := by
  have hf := ((modest_const whole (-1)).left (m.rightOff_rapid hb)).right (m.down_growth hb).step
  exact ((hf.restrict (T := m.after) (fun _ => subset_univ _)).right
    (m.ratio_after hb).discard).full fun _ _ hr => m.right_diag hr

/-- The radial part of the off-diagonal correction. -/
def mix : Family := m.leftOff + m.rightOff

theorem mix_rapid (hb : 0 ≤ β) : Rapid m.mix :=
  (m.leftOff_rapid hb).add (m.rightOff_rapid hb)

theorem away (hr : r ∉ m.seam j) :
    m.mix j r = 0 ∧ m.leftDiag j r = 0 ∧ m.rightDiag j r = 0 := by
  have h1 : r ∉ m.before j := fun h => hr (m.before_sub j h)
  have h2 : r ∉ m.after j := fun h => hr (m.after_sub j h)
  simp [mix,(m.left_off h1).eq_of_nhds,(m.right_off h2).eq_of_nhds,
    (m.left_diag h1).eq_of_nhds,(m.right_diag h2).eq_of_nhds]

theorem matching (j : ℕ) (r : ℝ) :
    m.rightDiag j r * m.U j r + m.mix j r * m.U (j+1) r = m.lo j r * m.F j r ∧
    m.leftDiag j r * m.U (j+1) r + m.mix j r * m.U j r = m.hi (j+1) r * m.F (j+1) r := by
  have hl : m.leftRatio j r * m.F (j+1) r = m.F j r := by
    rw [leftRatio,F,F,← exp_add,sub_add_cancel]
  have hr : m.rightRatio j r * m.F j r = m.F (j+1) r := by
    rw [rightRatio,F,F,← exp_add,sub_add_cancel]
  by_cases h : r ∈ m.before j
  · have hn : r ∉ m.after j := fun h' => by linarith [h.2,h'.1,m.e_pos (j+1)]
    obtain ⟨h1,h2⟩ := m.cut_before h
    simp only [mix, Pi.add_apply,(m.right_diag hn).eq_of_nhds,(m.right_off hn).eq_of_nhds,
      (m.hi_zero hn).eq_of_nhds,leftDiag,leftOff,U,Pi.mul_apply,h1,h2,one_mul,add_zero,
      zero_mul,zero_add]
    constructor
    · linear_combination m.lo j r * hl
    · linear_combination -m.lo j r * m.up j r * m.leftRatio j r * hl
  by_cases h' : r ∈ m.after j
  · obtain ⟨h1,h2⟩ := m.cut_after h'
    simp only [mix,Pi.add_apply,(m.left_diag h).eq_of_nhds,(m.left_off h).eq_of_nhds,
      (m.lo_zero h).eq_of_nhds,rightDiag,rightOff,U,Pi.mul_apply,h1,h2,one_mul,
      zero_mul,zero_add]
    constructor
    · linear_combination -m.hi (j+1) r * m.down (j+1) r * m.rightRatio j r * hr
    · linear_combination m.hi (j+1) r * hr
  simp [mix,(m.left_diag h).eq_of_nhds,(m.left_off h).eq_of_nhds,(m.lo_zero h).eq_of_nhds,
    (m.right_diag h').eq_of_nhds,(m.right_off h').eq_of_nhds,(m.hi_zero h').eq_of_nhds]

end Data

end TruthMines.Results.SharpWaveThreshold
