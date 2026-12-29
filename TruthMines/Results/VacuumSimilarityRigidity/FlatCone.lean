module

public import TruthMines.Results.VacuumSimilarityRigidity.Statement
public import TruthMines.Core.Geometry.Lorentzian.FlatModelConnection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The optical data on a Minkowski cone -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
namespace TruthMines.Results.VacuumSimilarityRigidity
namespace ConeExample
open AtlasConnection
open scoped RealInnerProductSpace
local notation "I₄" => 𝓘(ℝ, V)
local notation "∂₀" => AtlasConnection.chosenFlat (E := V) (M := V)
local notation "T" => axes 0

/-! ## The vacuum metric and actual connection in the cone witness -/

def time : V →L[ℝ] ℝ := EuclideanSpace.proj 0
def dot : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
def η : V →L[ℝ] V →L[ℝ] ℝ :=
  dot - (2 : ℝ) • time.smulRight time

theorem form (x y : V) : η x y = ⟪x,y⟫ - 2 * time x * time y := by
  change ⟪x,y⟫ - 2 * (time x * time y) = _
  ring

theorem basis_single (i : Fin 4) : axes i = EuclideanSpace.single i 1 := by
  simp [axes]

theorem axis (i j : Fin 4) : axes i j = if j = i then 1 else 0 := by
  rw [basis_single]
  simp [PiLp.single_apply]

@[simp] theorem time_T : time T = 1 := by change axes 0 0 = 1; simp [axis]
@[simp] theorem T_form (x : V) : η T x = -time x := by
  rw [form, time_T]
  rw [basis_single]
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  change time x - _ = _
  ring

theorem symm (x y : V) : η x y = η y x := by
  rw [form, form, real_inner_comm]
  ring

theorem self (x : V) : η x x = ‖x‖^2 - 2 * (time x)^2 := by
  rw [form, real_inner_self_eq_norm_sq]
  ring

theorem definite {x : V} (hx : time x = 0) (hne : x ≠ 0) : 0 < η x x := by
  rw [self, hx, sq, sq, mul_zero, mul_zero, sub_zero]
  exact mul_pos (norm_pos_iff.mpr hne) (norm_pos_iff.mpr hne)

def flat : LorentzianMetric I₄ V where
  form := fun _ => η
  smooth_form := by
    intro p
    rw [contMDiffAt_section p]
    convert (contMDiffAt_const (c := η)) using 1
    funext y
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    simp [ContinuousLinearMap.inCoordinates,hom_trivializationAt_apply]
    rfl
  symmetric := fun _ => symm
  nondegenerate := by
    intro p u v huv
    change η u = η v at huv
    have hz : η (u-v) = 0 := by rw [map_sub, huv, sub_self]
    have ht : time (u-v) = 0 := by
      rw [← neg_eq_zero, ← T_form, symm, hz, zero_apply]
    by_contra h
    have hh := definite ht (sub_ne_zero.mpr h)
    rw [hz, zero_apply] at hh
    exact lt_irrefl _ hh
  index_one := by
    intro p
    refine ⟨T, (T_form T).trans (by rw [time_T]), ?_⟩
    intro v hv hn
    change η T v = 0 at hv
    rw [T_form, neg_eq_zero] at hv
    exact definite hv hn

theorem frame (p : V) : Adapted flat (p := p) T axes := by
  refine ⟨rfl, fun i j => ?_⟩
  change η (axes i) (axes j) = _
  rw [form, show ⟪axes i,axes j⟫ = axes j i from by
    rw [basis_single i, EuclideanSpace.inner_single_left, map_one, one_mul]]
  change axes j i - 2 * axes i 0 * axes j 0 = _
  by_cases h : i = j
  · subst j
    by_cases z : i = 0 <;> norm_num [axis, z, Ne.symm]
  by_cases z : i = 0
  · subst i
    simp [axis, h]
  simp [axis, h, Ne.symm z]

def observer : PseudoRiemannianMetric.TangentField I₄ V := fun _ => T

theorem parallel (p : V) : ∂₀ observer p = 0 := by
  rw [chosenFlat_model_eq_fderiv]
  exact fderiv_const_apply _

theorem compatible : flat.toPseudoRiemannianMetric.Compatible ∂₀ :=
  chosenFlat_model_compatible_constant _ fun _ _ => rfl

/-! ## Cartesian cone coordinates and regularity at the axis -/

/-- Squared distance to the time axis, and the product of the null coordinates. -/
def sqR (x : V) := ‖x‖^2 - (time x)^2
def level (x : V) := ((time x)^2 - sqR x)/4
def U : Set V := {x | -(1/16) < time x ∧ time x < 0 ∧ 0 < level x}
def side : Set V := {x | x ∈ U ∧ 0 < sqR x}
def height (x : V) := Real.sqrt (-time x + 2 * Real.sqrt (level x))
def radial (x : V) := x - time x • T

theorem radial_time (x : V) : time (radial x) = 0 := by
  simp [radial]

theorem radial_form (x y : V) : η (radial x) y = ⟪x,y⟫ - time x * time y := by
  simp only [radial,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,T_form]
  rw [form]
  ring

theorem radial_self (x : V) : η (radial x) (radial x) = sqR x := by
  have h : η (radial x) T = 0 := by rw [symm,T_form,radial_time,neg_zero]
  calc
    _ = η (radial x) x := by
      change η (radial x) (x - time x • T) = _
      rw [map_sub,map_smul,h,smul_zero,sub_zero]
    _ = _ := by rw [radial_form, real_inner_self_eq_norm_sq,sqR,sq (time x)]

theorem radial_sq (x : V) : sqR x = ‖radial x‖^2 := by
  rw [← radial_self,self,radial_time]
  ring

theorem sqR_nonneg (x : V) : 0 ≤ sqR x := (radial_sq x).symm ▸ sq_nonneg _

theorem time_bound (x : V) : |time x| ≤ ‖x‖ := by
  have h := sqR_nonneg x
  unfold sqR at h
  exact le_of_sq_le_sq (by rw [sq_abs];linarith) (norm_nonneg _)

theorem sqR_smooth : ContDiff ℝ ∞ sqR := (contDiff_norm_sq ℝ).sub (time.contDiff.pow 2)
theorem level_smooth : ContDiff ℝ ∞ level :=
  ((time.contDiff.pow 2).sub sqR_smooth).div_const _
theorem U_open : IsOpen U :=
  (isOpen_lt continuous_const time.continuous).inter
    ((isOpen_lt time.continuous continuous_const).inter
    (isOpen_lt continuous_const level_smooth.continuous))

theorem inner_pos {x : V} (hx : x ∈ U) : 0 < -time x + 2 * Real.sqrt (level x) :=
  add_pos (neg_pos.mpr hx.2.1) (mul_pos (by norm_num) (Real.sqrt_pos.mpr hx.2.2))

theorem height_smooth {x : V} (hx : x ∈ U) : ContDiffAt ℝ ∞ height x :=
  (time.contDiff.contDiffAt.neg.add
    (contDiffAt_const.mul (level_smooth.contDiffAt.sqrt hx.2.2.ne'))).sqrt (inner_pos hx).ne'

theorem height_range {x : V} (hx : x ∈ U) : 0 < height x ∧ height x ≤ 1 := by
  have hm : level x ≤ (1/4)^2 := by
    rw [level]
    nlinarith [sqR_nonneg x,hx.1,hx.2.1]
  refine ⟨Real.sqrt_pos.mpr (inner_pos hx), Real.sqrt_le_iff.mpr ⟨zero_le_one,?_⟩⟩
  linarith [hx.1,show Real.sqrt (level x) ≤ 1/4 from Real.sqrt_le_iff.mpr ⟨by norm_num,hm⟩]

theorem rate_sqR (x y : V) : fderiv ℝ sqR x y = 2 * η (radial x) y := by
  have d := time.hasFDerivAt (x := x)
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub (d.mul d)
  rw [show sqR = (fun z : V => ‖z‖^2) - ⇑time * ⇑time by ext; simp [sqR,sq], h.fderiv]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat,show (innerSL ℝ x) y = ⟪x,y⟫ from rfl,radial_form]
  ring

theorem rate_level (x y : V) : fderiv ℝ level x y = -η x y / 2 := by
  have d := time.hasFDerivAt (x := x)
  have h := ((d.mul d).sub (sqR_smooth.differentiable (by simp) x).hasFDerivAt).const_smul ((4:ℝ)⁻¹)
  rw [show level = (4:ℝ)⁻¹ • (⇑time * ⇑time - sqR) by
    ext; simp [level,sq]; ring, h.fderiv]
  simp only [sub_apply,add_apply,smul_apply,smul_eq_mul,rate_sqR,radial_form]
  rw [form]
  ring

/-! ## A spherical affine collar reaching the light cone of the flat model -/

def radius (x : V) := Real.sqrt (sqR x)
def outward (x : V) := (radius x)⁻¹ • radial x
def optical (b : ℝ) : V → ℝ := (2 : ℝ)⁻¹ • (⇑time + b • radius)
def u := optical (-1)
def w := optical 1

theorem plus (x : V) : u x + w x = time x := by
  change (2:ℝ)⁻¹ * (time x + -1 * radius x) + 2⁻¹ * (time x + 1 * radius x) = _
  ring

theorem product (x : V) : level x = u x * w x := by
  have h := Real.sq_sqrt (sqR_nonneg x)
  change radius x ^ 2 = sqR x at h
  change ((time x)^2 - sqR x)/4 =
    (2:ℝ)⁻¹ * (time x + -1 * radius x) * (2⁻¹ * (time x + 1 * radius x))
  rw [← h]
  ring

theorem coord_bounds {x : V} (hx : x ∈ U) :
    u x ≤ w x ∧ w x < 0 ∧ -u x ≤ 1/16 := by
  have h : radius x < -time x := by
    rw [radius,Real.sqrt_lt (sqR_nonneg _) (neg_pos.mpr hx.2.1).le,neg_sq]
    have h := hx.2.2
    unfold level at h
    linarith
  change (2:ℝ)⁻¹ * (time x + -1 * radius x) ≤ 2⁻¹ * (time x + 1 * radius x) ∧
    2⁻¹ * (time x + 1 * radius x) < 0 ∧ -(2⁻¹ * (time x + -1 * radius x)) ≤ 1/16
  have hp : 0 ≤ radius x := Real.sqrt_nonneg _
  constructor
  · linarith
  constructor <;> linarith [hx.1]

theorem height_null {x : V} (hx : x ∈ U) :
    height x = Real.sqrt (-u x) + Real.sqrt (-w x) := by
  obtain ⟨huw,hw,-⟩ := coord_bounds hx
  have hu := huw.trans_lt hw
  have he : level x = (-u x) * (-w x) := by rw [neg_mul_neg, product]
  unfold height
  rw [← plus, he, Real.sqrt_mul (neg_pos.mpr hu).le]
  apply (Real.sqrt_eq_iff_mul_self_eq_of_pos
    (add_pos (Real.sqrt_pos.mpr (neg_pos.mpr hu)) (Real.sqrt_pos.mpr (neg_pos.mpr hw)))).mpr
  nlinarith [Real.sq_sqrt (neg_pos.mpr hu).le,Real.sq_sqrt (neg_pos.mpr hw).le]

theorem unit_out {x : V} (hx : x ∈ side) : η (outward x) (outward x) = 1 := by
  have hp := Real.sqrt_pos.mpr hx.2
  simp only [outward, radius,map_smul, smul_apply, smul_eq_mul,radial_self]
  field_simp
  exact (Real.sq_sqrt hx.2.le).symm

theorem optical_rate (b : ℝ) {x : V} (hx : x ∈ side) :
    MDifferentiableAt I₄ 𝓘(ℝ,ℝ) (optical b) x ∧
    ∀ X : V, mvfderiv I₄ (optical b) x X = -η (T - b • outward x) X / 2 := by
  have df := ((sqR_smooth.differentiable (by simp) x).hasFDerivAt.sqrt hx.2.ne')
  have dh := (time.hasFDerivAt.add (df.const_smul b)).const_smul (2:ℝ)⁻¹
  refine ⟨dh.differentiableAt.mdifferentiableAt, fun X => ?_⟩
  rw [mvfderiv_eq_fderiv]
  change fderiv ℝ ((2:ℝ)⁻¹ • (⇑time + b • (fun y => Real.sqrt (sqR y)))) x X = _
  rw [dh.fderiv]
  simp only [smul_apply, smul_eq_mul, add_apply, rate_sqR, map_sub, sub_apply,
    T_form,map_smul,outward,radius]
  ring

theorem zero_speed (p : V) (X : V) : speed flat ∂₀ observer (p := p) X = 0 := by
  unfold speed
  rw [parallel,zero_apply,map_zero,Real.sqrt_zero]

/-- The optical part covers every point off the axis. -/
def collar : AffineCollar flat ∂₀ observer height level 0 U where
  side := side
  side_open := U_open.inter (isOpen_lt continuous_const sqR_smooth.continuous)
  inside := fun _ hp => hp.1
  u := u
  w := w
  F := fun _ => 0
  L := fun x => T - outward x
  R := fun x => T + outward x
  diff_u := fun _ hp => (optical_rate (-1) hp).1
  diff_w := fun _ hp => (optical_rate 1 hp).1
  scales := fun _ hp => coord_bounds hp.1
  null_frame := by
    intro x hx
    have hz : η T (outward x) = 0 := by simp [outward,radial_time]
    have ht := (symm _ _).trans hz
    change η (T-outward x) (T-outward x) = 0 ∧ η (T+outward x) (T+outward x) = 0 ∧
      η (T-outward x) (T+outward x) = -2 ∧ T = (1/2:ℝ) • (T-outward x + (T+outward x))
    refine ⟨?_,?_,?_,?_⟩
    all_goals first
      | (simp only [map_add,map_sub,add_apply,sub_apply,hz,ht,unit_out hx,T_form T,time_T]; norm_num)
      | module
  du := by
    intro x hx X
    change mvfderiv I₄ (optical (-1)) x X = -η (T + outward x) X / 2
    simpa only [neg_smul, one_smul, sub_neg_eq_add] using (optical_rate (-1) hx).2 X
  dw := by
    intro x hx X
    simp only [zero_mul, add_zero]
    change mvfderiv I₄ (optical 1) x X = -η (T - outward x) X / 2
    simpa only [one_smul] using (optical_rate 1 hx).2 X
  height := fun _ hp => height_null hp.1
  level := fun x _ => product x
  bounds := by
    intro x hx
    simp only [zero_speed, mul_zero, abs_zero, zero_div, zero_mul, le_refl,
      implies_true, and_self]

end ConeExample

end TruthMines.Results.VacuumSimilarityRigidity
