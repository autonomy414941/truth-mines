/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpWaveThreshold.Rates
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

/-- The derivatives of the fixed step are uniformly bounded, including k=0. -/
private theorem step_bound (k : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ x, |iteratedDeriv k smoothTransition x| ≤ A := by
  have hc : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hc.continuous_iteratedDeriv k (by simp)).continuousOn
  refine ⟨max C 1,le_max_right _ _,fun x => ?_⟩
  rcases lt_or_ge x 0 with hx | hx
  · have he : smoothTransition =ᶠ[𝓝 x] (fun _ => 0) :=
      (gt_mem_nhds hx : ∀ᶠ y in 𝓝 x, y < 0).mono fun _ hy =>
        smoothTransition.zero_of_nonpos hy.le
    rw [he.iteratedDeriv_eq,iteratedDeriv_const]
    simp only [ite_self,abs_zero]
    exact zero_le_one.trans (le_max_right _ _)
  rcases le_or_gt x 1 with hx' | hx'
  · exact le_trans (hC x ⟨hx,hx'⟩) (le_max_left _ _)
  · have he : smoothTransition =ᶠ[𝓝 x] (fun _ => 1) :=
      (lt_mem_nhds hx' : ∀ᶠ y in 𝓝 x, 1 < y).mono fun _ hy =>
        smoothTransition.one_of_one_le hy.le
    rw [he.iteratedDeriv_eq,iteratedDeriv_const]
    split <;> simp only [abs_one,abs_zero] <;> linarith [le_max_right C 1]

private theorem step_growth {a : ℕ → ℝ} (ha : Size a) (b : ℕ → ℝ) :
    Modest whole (fun j r => smoothTransition (a j*r+b j)) := by
  have hh : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hc (j : ℕ) : ContDiff ℝ ∞ (fun x => smoothTransition (x + b j)) :=
    hh.comp (contDiff_id.add contDiff_const)
  refine ⟨fun j => (hc j).comp (contDiff_const.mul contDiff_id),fun k => ?_⟩
  obtain ⟨C,hC,hc'⟩ := step_bound k
  obtain ⟨A,hA,hb⟩ := ((ha.pow k).mul (Size.constant C)).bound whole |>.bound
  refine ⟨fun _ => zero_le_one,A,hA,fun j r hr => le_trans ?_ (hb j r hr)⟩
  change |iteratedDeriv k (fun t => (fun x => smoothTransition (x+b j)) (a j*t)) r| ≤
    |(a j)^k * C|
  rw [iteratedDeriv_comp_const_mul ((hc j).of_le (by simp)),iteratedDeriv_comp_add_const,
    abs_mul,abs_mul,abs_of_pos (by linarith : 0 < C)]
  exact mul_le_mul_of_nonneg_left (hc' _) (abs_nonneg _)

namespace Data

variable {β : ℝ} (m : Data β) {j : ℕ} {r : ℝ}

def up (j : ℕ) (r : ℝ) :=
  smoothTransition (2/m.e (j+1)*r + (2-2/m.e (j+1)*m.s (j+1)))

def down (j : ℕ) (r : ℝ) :=
  smoothTransition (-(2/m.e j)*r + (2- -(2/m.e j)*m.s j))

def cut : Family := m.up * m.down

theorem up_growth (hb : 0 ≤ β) : Modest whole m.up :=
  step_growth (m.inv_size hb).step (fun j => 2-2/m.e (j+1)*m.s (j+1))

theorem down_growth (hb : 0 ≤ β) : Modest whole m.down := by
  apply step_growth (a := fun j => -(2/m.e j)) _ (fun j => 2- -(2/m.e j)*m.s j)
  exact (m.inv_size hb).of_le fun j => by rw [abs_neg]

theorem up_zero (h : r ≤ m.s (j+1)-m.e (j+1)) : m.up j r = 0 := by
  apply smoothTransition.zero_of_nonpos
  have he := m.e_pos (j+1)
  field_simp
  linarith

theorem up_one (h : m.s (j+1)-m.e (j+1)/2 ≤ r) : m.up j r = 1 := by
  apply smoothTransition.one_of_one_le
  have he := m.e_pos (j+1)
  field_simp
  linarith

theorem down_zero (h : m.s j+m.e j ≤ r) : m.down j r = 0 := by
  apply smoothTransition.zero_of_nonpos
  have he := m.e_pos j
  field_simp
  linarith

theorem down_one (h : r ≤ m.s j+m.e j/2) : m.down j r = 1 := by
  apply smoothTransition.one_of_one_le
  have he := m.e_pos j
  field_simp
  linarith

theorem cut_zero (hr : r ∉ m.stage j) : m.cut j =ᶠ[𝓝 r] (fun _ => 0) := by
  rcases lt_or_ge r (m.s (j+1)-m.e (j+1)) with h | h
  · filter_upwards [gt_mem_nhds h] with t ht
    simp [cut,m.up_zero ht.le]
  · have h1 : m.s j+m.e j < r := lt_of_not_ge fun h' => hr ⟨h,h'⟩
    filter_upwards [lt_mem_nhds h1] with t ht
    simp [cut,m.down_zero ht.le]

theorem cut_one (hr : r ∈ m.band j) : m.cut j r = 1 := by
  have h1 : m.s (j+1)-m.e (j+1)/2 ≤ r := by linarith [hr.1,m.e_pos (j+1)]
  have h2 : r ≤ m.s j+m.e j/2 := by linarith [hr.2,m.e_pos j]
  simp [cut,m.up_one h1,m.down_one h2]

/-- The two transition layers of one packet are separated. -/
theorem split (j : ℕ) (r : ℝ) :
    m.up j =ᶠ[𝓝 r] (fun _ => 1) ∨ m.down j =ᶠ[𝓝 r] (fun _ => 1) := by
  rcases le_or_gt r (m.s j) with hr | hr
  · right
    filter_upwards [gt_mem_nhds (show r < m.s j+m.e j/2 by linarith [m.e_pos j])] with t ht
    exact m.down_one ht.le
  · left
    have h : m.s (j+1)-m.e (j+1)/2 < r := by
      linarith [m.e_pos (j+1),m.decreasing (Nat.lt_succ_self j)]
    filter_upwards [lt_mem_nhds h] with t ht using m.up_one ht.le

theorem separate (hr : r ∈ m.seam j) :
    m.down j r = 1 ∧ m.up (j+1) r = 1 := by
  constructor
  · exact m.down_one (by linarith [m.e_pos j,hr.2,m.left_separation j])
  · exact m.up_one (by linarith [m.e_pos (j+2),hr.1,m.left_separation (j+1)])

theorem cut_before (hr : r ∈ m.before j) :
    m.cut j r = m.up j r ∧ m.cut (j+1) r = 1 := by
  obtain ⟨h1,h2⟩ := m.separate (m.before_sub j hr)
  have h3 : r ≤ m.s (j+1)+m.e (j+1)/2 := by linarith [hr.2,m.e_pos (j+1)]
  simp [cut,h1,h2,m.down_one h3]

theorem cut_after (hr : r ∈ m.after j) :
    m.cut j r = 1 ∧ m.cut (j+1) r = m.down (j+1) r := by
  obtain ⟨h1,h2⟩ := m.separate (m.after_sub j hr)
  have h3 : m.s (j+1)-m.e (j+1)/2 ≤ r := by linarith [hr.1,m.e_pos (j+1)]
  simp [cut,h1,h2,m.up_one h3]

end Data

end TruthMines.Results.SharpWaveThreshold
