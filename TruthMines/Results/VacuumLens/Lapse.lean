module

public import TruthMines.Results.VacuumLens.Transverse
public import TruthMines.Results.VacuumLens.SpinBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two lapse evaluations needed at the second cut
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset


namespace Chain
variable {A B : Chain} {h : ℝ}

theorem Regular.shifted_subset (a : A.Regular h B) (hh : 0 ≤ h)
    {x : ℝ} (hx : h < x) {s : Finset ℝ} (hs : s ⊆ A.sites)
    {t : ℝ} (hp : h ≤ t) (ht : ∀ i ∈ s, i ≤ t) :
    A.energyOn s ≤ (t+(x-h))*A.shifted h x := by
  have hp' := hh.trans hp
  have hx' := hh.trans_lt hx
  have h₂ := sub_pos.mpr hx
  have he : A.lead.t^2 ≤ (t+(x-h))*(A.lead.t^2/x) := by
    rw [← mul_div_assoc,le_div_iff₀ hx',mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  unfold energyOn shifted
  rw [mul_add]
  refine add_le_add ?_ he
  have h₃ : (∑ j ∈ s, j*A.time j^2/(j+(x-h))) ≤
      ∑ j ∈ A.sites, j*A.time j^2/(j+(x-h)) := by
    refine sum_le_sum_of_subset_of_nonneg hs fun j hj _ => ?_
    have := hh.trans (a.bounds _ hj).1
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have := hh.trans (a.bounds _ (hs hj)).1
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith [ht j hj]) (by positivity)


theorem Regular.shifted_lower (a : A.Regular h B) (hh : 0 ≤ h)
    {x : ℝ} (hx : h < x) :
    A.energy ≤ (A.tip+(x-h))*A.shifted h x :=
  a.shifted_subset hh hx (Subset.refl _) a.separated.le fun i hi => (a.bounds i hi).2

theorem Regular.shifted_upper (a : A.Regular h B)
    {x : ℝ} (hx : x ∈ A.corners h) :
    B.shifted h x < (x-h)/A.lapse x^2 := by
  have h₁ := sub_pos.mpr (a.corner_lt hx)
  have h₂ := a.lapse_eq x hx
  rw [mul_sub, ← mul_div_assoc, mul_one] at h₂
  linarith

end Chain

namespace Exterior
variable {e : Exterior}

theorem Regular.spin_sq_gt (p : e.Regular) :
    (e.B.tip/e.B.r)^2 < e.B.spin^2 := by
  rw [← sq_abs e.B.spin]
  exact pow_lt_pow_left₀ p.spin_gt
    (div_pos (p.length.trans_lt p.right.separated) p.right.pos).le (by decide)

theorem Regular.inner_shift (p : e.Regular)
    {t : ℝ} (ht : ∀ i ∈ e.A.inside, i ≤ t) :
    e.innerEnergy < (t+(e.B.tip-e.h))*((e.B.tip-e.h)/e.B.r^2) := by
  have hx := sub_pos.mpr p.right.separated
  have h₁ := p.length.trans (ht _ p.left.horizon_inside)
  have h₂ := p.left.shifted_subset p.length p.right.separated
    (erase_subset e.A.tip e.A.sites) (ht _ p.left.horizon_inside) ht
  exact h₂.trans_lt (mul_lt_mul_of_pos_left (p.right.shifted_upper p.right.tip_corner)
    (by positivity))

theorem Regular.adjacent_small (p : e.Regular)
    (ht : ∀ i ∈ e.A.inside, i ≤ e.h) :
    e.innerEnergy < e.B.spin^2 := by
  have hs := p.right.pos
  have hy := p.length.trans_lt p.right.separated
  refine ((p.inner_shift ht).trans_le ?_).trans p.spin_sq_gt
  field_simp
  nlinarith only [mul_nonneg hy.le p.length]

theorem Regular.lapse_inner (p : e.Regular)
    {t : ℝ} (ht : ∀ i ∈ e.A.inside, i ≤ t) :
    e.innerEnergy*(e.B.tip-e.h) ≤ e.B.spin^2*(t+(e.B.tip-e.h)) := by
  have hs := p.right.pos
  have hx := sub_pos.mpr p.right.separated
  have h₁ := p.length.trans (ht _ p.left.horizon_inside)
  have h₂ : (e.B.tip-e.h)/e.B.r^2 * (e.B.tip-e.h) ≤ e.B.spin^2 := by
    refine le_trans ?_ p.spin_sq_gt.le
    field_simp
    nlinarith only [hx,p.length]
  linarith only [mul_le_mul_of_nonneg_right (p.inner_shift ht).le hx.le,
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ t+(e.B.tip-e.h) by positivity)]

theorem Regular.lapse_next (p : e.Regular)
    {t : ℝ} (ht : t ∈ e.A.corners e.h) :
    t*e.B.energy ≤ (t/e.A.lapse t)^2*(t+(e.B.tip-e.h)) := by
  have h₁ := p.left.corner_lt ht
  have h₂ := p.right.separated
  have h₃ := p.length.trans_lt h₁
  have h₄ := p.left.positive _ ht
  have hy : e.B.shifted e.h t ≤ t/e.A.lapse t^2 :=
    (p.left.shifted_upper ht).le.trans
      (div_le_div_of_nonneg_right (by linarith [p.length]) (sq_nonneg _))
  have hz := (p.right.shifted_lower p.length h₁).trans
    (mul_le_mul_of_nonneg_left hy (by linarith))
  rw [show (t/e.A.lapse t)^2*(t+(e.B.tip-e.h)) =
    t*((e.B.tip+(t-e.h))*(t/e.A.lapse t^2)) by field_simp; ring]
  exact mul_le_mul_of_nonneg_left hz h₃.le

end Exterior

end TruthMines.Results.VacuumLens
