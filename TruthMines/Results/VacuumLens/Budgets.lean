module

public import TruthMines.Results.VacuumLens.Lapse
public import TruthMines.Results.VacuumLens.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The mass budget, two exterior scales and their comparison
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

namespace Exterior

variable {e : Exterior}

@[expose] noncomputable def leftCost (e : Exterior) := e.A.tip*e.A.p^2/e.A.r
@[expose] noncomputable def d (e : Exterior) := e.D/e.A.r
@[expose] noncomputable def c (e : Exterior) :=
  (1-e.capacity*e.A.u)/(e.capacity*e.width)
@[expose] noncomputable def θ (e : Exterior) := (1-e.A.r^2)*(e.A.tip/e.A.r)

theorem Regular.D_pos (p : e.Regular) : 0 < e.D :=
  add_pos (p.length.trans_lt p.right.separated) (sub_pos.mpr p.left.separated)

theorem Regular.d_pos (p : e.Regular) : 0 < e.d := div_pos p.D_pos p.left.pos

theorem Cut.inner_nonneg (p : e.Cut) : 0 ≤ e.innerEnergy :=
  add_nonneg (sum_nonneg fun _ hi =>
    mul_nonneg (p.length.trans (p.left.bounds _ (mem_erase.mp hi).2).1) (sq_nonneg _)) (sq_nonneg _)

theorem Regular.budget (p : e.Regular) :
    e.leftCost+e.innerEnergy+e.B.energy ≤ 1 := by
  change e.A.tip*e.A.p^2/e.A.r+_+_ ≤ _
  linarith only [p.inner_energy,p.time_product,p.length]

theorem Regular.cost_lower (p : e.Regular) :
    (1-e.A.r)*(e.A.tip/e.A.r) ≤ e.leftCost := by
  have h := p.left.u_pos p.right
  unfold Chain.u at h
  unfold leftCost
  rw [← mul_div_assoc, mul_comm (1-e.A.r)]
  rw [mul_div_right_comm,mul_div_right_comm e.A.tip (e.A.p^2)]
  exact mul_le_mul_of_nonneg_left (by linarith)
    (div_pos (p.length.trans_lt p.left.separated) p.left.pos).le

theorem Regular.sep_eq (p : e.Regular) :
    e.d=e.A.tip/e.A.r + (e.B.r/e.A.r)*((e.B.tip-e.h)/e.B.r) := by
  have := p.right.pos
  have := p.left.pos
  unfold d D
  field_simp
  ring

theorem Regular.sep_upper (p : e.Regular) : (1-e.A.r)*e.d ≤ 1 := by
  have hr := p.left.pos
  have hs := p.right.pos
  have ht := p.energy_pos
  have h : (e.B.tip-e.h)/e.A.r ≤ e.B.energy := by
    rw [div_le_iff₀ hr]
    linarith only [p.length, (div_le_iff₀ hs).mp p.tip_le,
      mul_le_mul_of_nonneg_left p.orientation ht.le]
  have hw : e.d=e.A.tip/e.A.r+(e.B.tip-e.h)/e.A.r := by unfold d D; ring
  rw [hw]
  linarith only [p.cost_lower,p.budget,p.inner_nonneg,h,
    mul_pos hr (div_pos (sub_pos.mpr p.right.separated) hr)]

theorem Regular.mass_upper (p : e.Regular) :
    e.B.energy ≤ e.d*(e.θ-e.A.r) := by
  have hr := p.left.pos
  have hr' := p.left.lapse_lt p.far p.length
  have hp : 0 < 1/e.A.r^2-1 :=
    sub_pos.mpr ((lt_div_iff₀ (by positivity)).mpr (by nlinarith))
  have hx : (e.A.tip-e.h)*(1/e.A.r^2-1) = 1+e.B.shifted e.h e.A.tip :=
    p.left.lapse_eq _ p.left.tip_corner
  have hy : e.B.shifted e.h e.A.tip ≤ e.A.tip*(1/e.A.r^2-1)-1 := by
    linarith only [hx,mul_nonneg p.length hp.le]
  have hz : e.B.energy ≤ e.D*(e.A.tip*(1/e.A.r^2-1)-1) :=
    (p.right.shifted_lower p.length p.left.separated).trans
      (mul_le_mul_of_nonneg_left hy p.D_pos.le)
  refine hz.trans_eq ?_
  unfold d θ
  field_simp

theorem Regular.theta_upper (p : e.Regular) :
    (e.A.u/e.A.r)*(e.A.tip/e.A.r) ≤ e.d*(1-e.θ) := by
  have hr := p.left.pos
  have hu := p.left.u_pos p.right
  have hD := p.D_pos
  have hy := sub_pos.mpr p.right.separated
  have h₁ : e.A.p^2*(e.A.u/(1+e.A.u)) ≤ e.A.u := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left (by unfold Chain.u; linarith) hu.le
  have h₂ : e.A.p^2 - (e.B.tip-e.h)/e.D*e.A.u ≤ 1-e.A.tip*(1-e.A.r^2) := by
    linarith only [p.retain,mul_le_mul_of_nonneg_left h₁ (div_pos hy hD).le]
  have h₃ : e.A.p^2*e.D-(e.B.tip-e.h)*e.A.u ≤ (1-e.A.tip*(1-e.A.r^2))*e.D := by
    have h₄ := mul_le_mul_of_nonneg_right h₂ hD.le
    rw [sub_mul, mul_assoc ((e.B.tip-e.h)/e.D),mul_comm e.A.u e.D,
      ← mul_assoc ((e.B.tip-e.h)/e.D),div_mul_cancel₀ _ hD.ne'] at h₄
    exact h₄
  unfold d θ
  field_simp
  unfold D Chain.u at h₃ ⊢
  linarith only [h₃]

theorem Regular.scale_bounds (p : e.Regular) :
    e.B.energy ≤ e.A.tip/e.A.r ∧ e.B.energy ≤ e.d^2 ∧
    e.B.energy ≤ e.d*e.leftCost ∧ e.B.energy*(1-e.A.r) ≤ e.leftCost := by
  have hr := p.left.pos
  refine scaleBounds (div_pos (p.length.trans_lt p.left.separated) hr) p.d_pos hr
    (p.left.lapse_lt p.far p.length) p.energy_pos (div_pos (p.left.u_pos p.right) hr)
    ?_ p.sep_upper rfl p.theta_upper p.mass_upper p.cost_lower
  exact div_le_div_of_nonneg_right (by unfold D; linarith [p.right.separated]) hr.le

theorem Regular.product_le (p : e.Regular) :
    1 ≤ e.A.p^2*e.B.p^2 := by
  have hr := p.left.pos
  have hs := p.right.pos
  have hr' := sub_pos.mpr (p.left.lapse_lt p.far p.length)
  have hs' := sub_pos.mpr (p.right.lapse_lt p.left.toMoments p.length)
  have hl := p.left.lower p.right
  have hu := p.right.lower p.left
  unfold Chain.u at hl hu
  have h₁ : 1-e.A.r ≤ (1-e.B.r)*e.A.p^2 := by
    linarith only [hl,mul_pos hr hs]
  have h₂ : 1-e.B.r ≤ (1-e.A.r)*e.B.p^2 := by
    linarith only [hu,mul_pos hr hs]
  apply le_of_mul_le_mul_left _ (mul_pos hr' hs')
  linarith only [mul_le_mul h₁ h₂ hs'.le (hr'.le.trans h₁)]

theorem Regular.capacity_budget (p : e.Regular) :
    e.B.r/e.A.r ≤ (1-e.A.r-e.A.r*e.capacity)*e.d^2 := by
  have hr := p.left.pos
  have hs := p.right.pos
  have h : 1-e.A.r-e.A.r*e.capacity = e.A.r*e.B.r*e.slope^2 := by
    unfold capacity
    field_simp
    ring
  rw [h]
  unfold d
  field_simp
  exact p.product_le.trans p.gap

theorem Regular.c_eq (p : e.Regular) (hN : 0 < e.capacity) :
    e.c*(e.capacity*e.width) = 1-e.capacity*e.A.u :=
  div_mul_cancel₀ _ (mul_pos hN p.width_pos).ne'

theorem Regular.c_lower (p : e.Regular) (hN : 0 < e.capacity) :
    e.d ≤ e.c := by
  have hr := p.left.pos
  have hs := p.right.pos
  have h : (e.B.tip-e.h)/e.B.r ≤ e.A.tip/e.A.r :=
    (div_le_div_of_nonneg_right (sub_le_self _ p.length) hs.le).trans
      (p.tip_le.trans p.scale_bounds.1)
  exact transverseScale hr (p.left.lapse_lt p.far p.length)
    (div_pos (p.length.trans_lt p.left.separated) hr) p.d_pos (p.left.u_pos p.right) hN
    (div_pos hs hr).le p.sep_eq p.sep_upper p.capacity_budget h
    p.theta_upper rfl rfl (p.c_eq hN)

end Exterior

end TruthMines.Results.VacuumLens
