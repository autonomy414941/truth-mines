module

public import TruthMines.Results.WeylBlackLens.Meridian
public import TruthMines.Results.WeylBlackLens.StaticDiagram
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive lapse and its horizon bound in the Tangherlini exterior
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

namespace Tangherlini

open Weyl Sphere

variable {p : Plane}

theorem inverse_time (hp : 0 < p.1) : field.inverseGram p 0 0 = (stationary p)⁻¹ := by
  have ht := congrArg (fun M : Mat => M 0 0) (mul_nonsing_inv _ (chart.unit hp))
  change (tri (stationary p) (leftNorm p/2) (rightNorm p/2) * field.inverseGram p) 0 0 = _ at ht
  simp only [tri,diagonal_mul,cons_val_zero,Matrix.one_apply_eq] at ht
  exact eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans ht)

theorem lapse_value (hp : 0 < p.1) :
    field.lapseSq p = (rad 0 p + rad 1 p - 1) / H p := by
  rw [lapseSq,inverse_time hp,inv_inv,stationary_value,neg_div,neg_neg]

theorem lapse_bound (hp : 0 < p.1) : field.lapseSq p ≤ 1 := by
  rw [lapse_value hp,div_le_iff₀ (H_pos hp),H]
  linarith

theorem lapse_small (hp : 0 < p.1) (ht : p.2 ∈ Ioo (-1:ℝ) 1) (hr : p.1 < 1) :
    field.lapseSq (meridian 1 p) ≤ 1/2 := by
  have hs : p ∈ TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate.domain 0 := ⟨hp,ht⟩
  have hy := meridian_pos 1 hs
  have he (i : ℝ) : rad i (meridian 1 p) ^ 2 =
      p.1^2 * (1-p.2^2) + (1/2+p.1*p.2-i)^2 := by
    rw [rad_sq]
    change (p.1 * sine p)^2 + _ = _
    rw [mul_pow,sine_sq hs]
    rfl
  have h₁ : rad 0 (meridian 1 p) ≤ 3/2 := by
    nlinarith [he 0,mul_lt_mul_of_pos_left ht.2 hp]
  have h₂ : rad 1 (meridian 1 p) ≤ 3/2 := by
    nlinarith [he 1,mul_lt_mul_of_pos_left ht.1 hp]
  rw [lapse_value hy,div_le_iff₀ (H_pos hy),H]
  linarith

theorem slices : field.TimeSlices rods.h where
  temporal p hp := by
    rw [inverse_time hp,inv_lt_zero,stationary,ite_eq_right hp.ne']
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hp))
      (mul_pos (left_pos hp) (right_pos hp))
  spatial p hp v hv := by
    simp [field,gram,tri,dotProduct,Fin.sum_univ_succ,hv,mulVec,diagonal_apply]
    nlinarith [mul_nonneg (left_pos hp).le (sq_nonneg (v 1)),
      mul_nonneg (right_pos hp).le (sq_nonneg (v 2))]
  bounded _ _ := ⟨1,fun _ hp ht _ => lapse_bound (meridian_pos rods.h ⟨hp,ht⟩)⟩
  horizon := ⟨1,zero_lt_one,fun _ hp ht => lapse_small hp ht⟩
  far _ he := ⟨0,fun _ hp ht _ =>
    (lapse_bound (meridian_pos rods.h ⟨hp,ht⟩)).trans (le_add_of_nonneg_right he.le)⟩

end Tangherlini

/-! ## Uniform limits of the two focal directions at infinity -/

namespace Tangherlini

variable {α : Type*} {l : Filter α} {p : α → Plane} {R : α → ℝ} {u v : ℝ}

theorem shifted_ratio (i : ℝ) (hr : Tendsto R l atTop)
    (hx : Tendsto (fun z => (p z).2/R z) l (𝓝 v)) :
    Tendsto (fun z => ((p z).2-i)/R z) l (𝓝 v) := by
  simpa only [sub_zero,sub_div] using! hx.sub ((tendsto_const_nhds (x := i)).div_atTop hr)

theorem distance_ratio (i : ℝ) (hr : Tendsto R l atTop)
    (hy : Tendsto (fun z => (p z).1/R z) l (𝓝 u))
    (hx : Tendsto (fun z => (p z).2/R z) l (𝓝 v)) (hs : u^2+v^2 = 1) :
    Tendsto (fun z => rad i (p z)/R z) l (𝓝 1) := by
  have ht := ((hy.pow 2).add ((shifted_ratio i hr hx).pow 2)).sqrt
  rw [hs,Real.sqrt_one] at ht
  apply ht.congr'
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with z hz
  rw [div_pow,div_pow,← add_div,Real.sqrt_div (by positivity),Real.sqrt_sq hz.le]
  rfl

theorem focus_limits (i : ℝ) (hr : Tendsto R l atTop)
    (hy : Tendsto (fun z => (p z).1/R z) l (𝓝 u))
    (hx : Tendsto (fun z => (p z).2/R z) l (𝓝 v)) (hs : u^2+v^2 = 1) :
    Tendsto (fun z => cs i (p z)) l (𝓝 v) ∧ Tendsto (fun z => sn i (p z)) l (𝓝 u) := by
  have hd := distance_ratio i hr hy hx hs
  have h₁ := (shifted_ratio i hr hx).div hd one_ne_zero
  have h₂ := hy.div hd one_ne_zero
  rw [div_one] at h₁ h₂
  constructor
  · apply h₁.congr'
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with z hz
    exact div_div_div_cancel_right₀ hz.ne' _ _
  · apply h₂.congr'
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with z hz
    exact div_div_div_cancel_right₀ hz.ne' _ _

end Tangherlini

/-! ## Differentiated asymptotic flatness of the static solution -/

namespace Tangherlini

theorem diagonal_metric (r a b c : ℝ) :
    metricScale r (tri a b c) = tri a (b/r) (c/r) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [metricScale,tri]

theorem diagonal_current (r a b c : ℝ) :
    currentScale r (tri a b c) = tri a b c := by
  ext i j
  by_cases h : i = j <;> simp [currentScale,tri,h]

theorem sector_limits (u v : ℝ) :
    Tendsto (fun q => (location q).1 / q.1) (sector u v) (𝓝 u) ∧
    Tendsto (fun q => (location q).2 / q.1) (sector u v) (𝓝 v) := by
  have hl : Tendsto Prod.snd (sector u v) (𝓝 (u,v)) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have hr : Tendsto Prod.fst (sector u v) atTop := tendsto_fst
  rw [nhds_prod_eq] at hl
  constructor
  · apply hl.fst.congr'
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with z hz
    exact (mul_div_cancel_left₀ z.2.1 hz.ne').symm
  · apply hl.snd.congr'
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with z hz
    exact (mul_div_cancel_left₀ z.2.2 hz.ne').symm

theorem far_clock {u v : ℝ} (hs : u^2+v^2 = 1) :
    Tendsto (fun z => stationary (location z)) (sector u v) (𝓝 (-1)) := by
  have hr : Tendsto Prod.fst (sector u v) atTop := tendsto_fst
  obtain ⟨hy,hx⟩ := sector_limits u v
  have ha := (distance_ratio 0 hr hy hx hs).add (distance_ratio 1 hr hy hx hs)
  have hb := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hr
  have ht := ((ha.sub hb).neg).div (hb.add ha) (by norm_num)
  rw [show (-(1+1-0) : ℝ)/(0+(1+1)) = -1 by norm_num] at ht
  apply ht.congr'
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with z hz
  rw [stationary_value,H]
  simp only [← add_div,← sub_div,← neg_div]
  exact div_div_div_cancel_right₀ hz.ne' _ _

theorem asymptotic : field.Asymptotic := by
  intro u v _ hs
  have hr : Tendsto Prod.fst (sector u v) atTop := tendsto_fst
  obtain ⟨hy,hx⟩ := sector_limits u v
  have ha := (distance_ratio 1 hr hy hx hs).sub (shifted_ratio 1 hr hx)
  have hb := (distance_ratio 0 hr hy hx hs).add (shifted_ratio 0 hr hx)
  obtain ⟨hc,hd⟩ := focus_limits 0 hr hy hx hs
  obtain ⟨he,hf⟩ := focus_limits 1 hr hy hx hs
  simp only [field,gram,U,V,diagonal_metric,diagonal_current]
  refine ⟨?_,?_,?_⟩
  · apply (tri_limit (far_clock hs) (ha.div_const 2) (hb.div_const 2)).congr
    intro z
    simp only [leftNorm,rightNorm,← sub_div,← add_div]
    rw [div_right_comm _ z.1 2,div_right_comm _ z.1 2]
  · simpa only [sub_self] using! tri_limit (hc.sub he) (he.const_add 1) (hc.const_sub 1)
  · simpa only [sub_self] using! tri_limit (hf.sub hd) hf.neg hd

end Tangherlini

/-! ## Nonvacuity of the complete classical vacuum problem -/

namespace Tangherlini

/-- Unit Tangherlini gives a genuine solution of the differential equations
and the boundary and causal conditions in the statement. -/
theorem exterior : VacuumExterior field rods where
  vacuum := by rw [endpoints]; exact vacuum
  flat := asymptotic
  length := zero_le_one
  time := rfl
  segment _ := fun d => gram_continuous.continuousAt.comp
    (continuousAt_const.prodMk_nhds continuousAt_id)
  puncture h := (one_ne_zero h).elim
  polar := ⟨0,bounded_currents _,fun _ => rfl⟩
  openRod _ hz := simple hz
  slices := slices
  ends := spherical_end field 1 time
  orientation := by simp [rods,sphericalPattern,polarAxis]
  first := by simp [rods,sphericalPattern,polarAxis]
  next := by simp [rods,sphericalPattern,polarAxis]

end Tangherlini

end

end TruthMines.Results.WeylBlackLens
