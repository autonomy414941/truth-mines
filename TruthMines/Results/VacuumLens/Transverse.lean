module

public import TruthMines.Results.VacuumLens.Inverse
public import TruthMines.Results.VacuumLens.TimeColumn
public import TruthMines.Results.VacuumLens.Central
public import TruthMines.Results.VacuumLens.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A mixed angular derivative and the transverse spin
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

namespace Exterior
variable {e : Exterior}

/-- The slope in the e₁ direction and the mixed angular derivative.
Use the determinant in the unit rotation frame at the junction. -/
theorem Cut.derivatives (p : e.Cut) :
    e.slope11 = e.A.α/e.A.r ∧ e.slope12 = 0 := by
  have ha := e.A.α_pos
  have hr := p.left.pos
  obtain ⟨h,k⟩ := p.junction.jet
  constructor
  · rw [h,p.direction]
    simp only [Int.cast_zero,zero_pow (by decide : 2 ≠ 0),sub_zero]
    field_simp
  · simp [k,p.direction]

@[expose] noncomputable def innerEnergy (e : Exterior) :=
  e.A.energyOn e.A.inside

@[expose] noncomputable def width (e : Exterior) := e.A.r/(1+e.A.u)
@[expose] noncomputable def capacity (e : Exterior) :=
  1/e.A.r - 1 - e.B.r*e.slope^2

/-- A deficit increases the time coordinate removed in the first projection.
The actual norm is bounded by capacity with an additional angular loss. -/
@[expose] noncomputable def coneWidth (e : Exterior) :=
  e.A.α*e.A.r/(e.A.p^2+e.A.α*e.A.r)

@[expose] noncomputable def coneNorm (e : Exterior) :=
  e.A.α/e.A.r - 1 - e.B.r*e.slope^2

theorem Cut.coneWidth_pos (p : e.Cut) : 0 < e.coneWidth := by
  have := p.left.pos
  have := e.A.α_pos
  unfold coneWidth
  positivity

theorem Cut.width_bound (p : e.Cut) : e.coneWidth ≤ e.width := by
  have hr := p.left.pos
  have ha := e.A.α_pos
  have hu := p.left.one_u
  unfold coneWidth width
  field_simp
  unfold Chain.u
  linarith only [mul_le_of_le_one_right (sq_nonneg e.A.p) e.A.α_le]

theorem Cut.inner_time (p : e.Cut) :
    e.coneWidth*(e.B.jump^2-∑ i ∈ e.A.inside, e.A.time i^2) = 1 := by
  have hr := p.left.pos
  have ha := e.A.α_pos
  rw [p.left.time_coeff]
  unfold Chain.timeNorm coneWidth
  rw [p.left.split,p.left.time_sq]
  field_simp
  ring

theorem Cut.inner_orthogonal (p : e.Cut) :
    ∑ i ∈ e.A.inside, e.A.time i * e.k i = e.B.jump * e.k' e.h := by
  have h := p.junction.mixed_value
  have hs : ∑ i ∈ e.A.inside, (e.A.time i-e.A.p*e.A.axis i)*e.k i =
      (∑ i ∈ e.A.inside, e.A.time i*e.k i) -
        e.A.p*(∑ i ∈ e.A.inside, e.A.axis i*e.k i) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have ht : ∑ j ∈ e.B.corners e.h, e.A.p*e.B.oppAxis j*e.k' j =
      e.A.p*(∑ j ∈ e.B.corners e.h, e.B.oppAxis j*e.k' j) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hv := p.derivatives.2
  unfold slope12 at hv
  rw [hs,ht] at h
  linarith only [h,congrArg (e.A.p * ·) hv]

theorem Regular.tip_cost (p : e.Regular) :
    e.B.r*e.slope^2 ≤ e.k' e.B.tip^2 := by
  have h : e.k' e.B.tip = -e.slope*e.B.oppAxis e.B.tip := by
    simp only [k',baseK',p.right.separated.ne',ite_false,add_zero,slope,D]
    rw [p.right.opposite_tip]
    ring
  rw [h,mul_pow,neg_sq,mul_comm]
  exact mul_le_mul_of_nonneg_left p.right.opp_sq (sq_nonneg _)

theorem Regular.inner_norm (p : e.Regular) :
    (∑ i ∈ e.A.inside, e.k i^2) - e.k' e.h^2 ≤ e.coneNorm := by
  have h : e.k' e.B.tip^2 ≤ ∑ j ∈ e.B.corners e.h, e.k' j^2 :=
    single_le_sum (f := fun j => e.k' j ^ 2) (fun _ _ => sq_nonneg _) p.right.tip_corner
  have hs := p.derivatives.1
  unfold slope11 at hs
  unfold coneNorm
  linarith only [p.tip_cost, h, hs]

theorem Regular.norm_loss (p : e.Regular) :
    e.coneNorm+(1-e.A.α) ≤ e.A.α*e.capacity := by
  unfold coneNorm capacity
  linarith only [mul_le_of_le_one_left
    (mul_nonneg p.right.pos.le (sq_nonneg e.slope)) e.A.α_le,div_eq_mul_one_div e.A.α e.A.r]

private theorem Cut.central_cancel (p : e.Cut) :
    e.A.lead.t*(e.k e.h-e.k' e.h) =
      (e.A.tip-e.h)*e.A.time e.h*e.adjustK - e.A.tip*e.B.jump*e.adjustK := by
  have h₀ := p.left.pole
  have ht := p.length.trans_lt p.left.separated
  unfold Chain.central at h₀
  simp only [k,k',baseK,baseK',adjustK,ite_true,h₀]
  by_cases h : e.h=0
  · simp only [h,ite_true,sub_zero,zero_add]
    field_simp
    ring
  · simp [h]

theorem Cut.inner_moment (p : e.Cut) :
    (∑ i ∈ e.A.inside, e.A.timed e.h i*e.k i) - e.A.lead.t*e.k' e.h = e.B.spin := by
  have h₁ : e.A.tip * e.baseK' e.h = e.B.oppFree e.h - e.A.f*e.B.oppAxis e.h := by
    unfold baseK'
    rw [show e.h+(e.A.tip-e.h)=e.A.tip by ring]
    exact mul_div_cancel₀ _ (p.length.trans_lt p.left.separated).ne'
  have h₂ : ∑ i ∈ e.A.inside, i*e.A.time i*e.baseK i =
      e.A.tip * (∑ i ∈ e.A.inside, e.A.time i*e.baseK i) -
      (∑ i ∈ e.A.inside, e.A.time i*e.A.free i) +
      e.A.f * (∑ i ∈ e.A.inside, e.A.time i*e.A.axis i) := by
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hm : (e.A.tip-i)*e.baseK i = e.A.free i - e.A.f*e.A.axis i :=
      mul_div_cancel₀ _ (sub_pos.mpr (p.left.inner_lt hi)).ne'
    linear_combination -e.A.time i*hm
  have h₃ := p.left.mixed_coeff
  unfold Chain.product at h₃
  rw [p.left.split] at h₃
  have h₄ := p.matched_spin
  rw [p.left.split, p.left.angle_tip] at h₄
  have hc := p.inner_orthogonal
  rw [Chain.timed_pair _ p.left.horizon_inside,p.central_cancel]
  unfold k at hc ⊢
  rw [shift_sum p.left.horizon_inside e.A.time,show e.k' e.h=e.baseK' e.h+e.adjustK
      by simp [k']] at hc
  rw [shift_sum p.left.horizon_inside (fun i => i*e.A.time i),h₂]
  linarith only [congrArg (e.B.jump * ·) h₁,congrArg (e.A.f * ·) h₃,h₄,congrArg (e.A.tip * ·) hc]

theorem Cut.width_pos (p : e.Cut) : 0 < e.width := by
  have := p.left.one_u
  exact div_pos p.left.pos (by linarith)

theorem Cut.inner_energy (p : e.Cut) :
    e.A.tip*e.A.p^2/e.A.r+e.innerEnergy ≤ e.A.energy := by
  unfold Chain.energy innerEnergy Chain.energyOn
  rw [p.left.split,mul_div_assoc,add_assoc]
  exact add_le_add_left (mul_le_mul_of_nonneg_left p.left.time_lower
    (p.length.trans p.left.separated.le)) _

theorem Regular.inner_bound (p : e.Regular)
    {t : ℝ} (ht : ∀ i ∈ e.A.inside, i ≤ t) :
    e.B.spin^2 ≤ e.coneNorm*(e.innerEnergy*(t+e.coneWidth*e.innerEnergy)) := by
  exact timeCoefficient p.coneWidth_pos p.inner_time p.inner_orthogonal
    (p.left.timed_time p.left.horizon_inside) p.inner_moment
    (p.left.timed_bound p.length p.left.horizon_inside (erase_subset _ _) ht) p.inner_norm

end Exterior

end TruthMines.Results.VacuumLens
