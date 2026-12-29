/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.ODE.Nemytskii
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Volterra resolvent for continuous linear transport

Factorial bounds for the iterated Volterra operator on bounded
continuous Banach-valued paths give an unconditional inverse of
`1 - volterra A`. The resulting inhomogeneous integral equation has
a unique solution on the whole unit interval, depending smoothly on its
coefficient, forcing path, and initial value.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open Filter Set Topology
open scoped ContDiff BoundedContinuousFunction

namespace TruthMines.Core.Analysis.ODE.Volterra

open _root_.MeasureTheory

/-- Continuous Banach-valued paths on Mathlib's unit interval. -/
abbrev Path (Y : Type*) [PseudoMetricSpace Y] := (↥unitInterval →ᵇ Y)

/-- Clamp a real time to Mathlib's closed unit interval. -/
def time (s : ℝ) : ↥unitInterval := projIcc 0 1 zero_le_one s

lemma time_cont : Continuous time := continuous_projIcc (h := zero_le_one)

@[simp] lemma coe_time {s : ℝ} (h : s ∈ unitInterval) : (time s : ℝ) = s := by
  rw [time, projIcc_of_mem _ h]

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Bochner primitive from zero, evaluated at each unit-interval time. -/
def primitiveAt (w : Path Y) : Path Y :=
  BoundedContinuousFunction.mkOfCompact ⟨fun t => ∫ s : ℝ in 0..(t:ℝ), w (time s),
    (intervalIntegral.continuous_primitive
      (fun a b => (w.continuous.comp time_cont).intervalIntegrable a b) 0).comp
        continuous_subtype_val⟩

/-- The continuous linear Bochner primitive on the unit path space. -/
def primitive : Path Y →L[ℝ] Path Y :=
  LinearMap.mkContinuous
    { toFun := primitiveAt
      map_add' := by
        intro w z
        ext t
        exact intervalIntegral.integral_add
          ((w.continuous.comp time_cont).intervalIntegrable _ _)
          ((z.continuous.comp time_cont).intervalIntegrable _ _)
      map_smul' := by
        intro c w
        ext t
        exact intervalIntegral.integral_smul c _ }
    1 fun w => by
      rw [one_mul]
      apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
      intro t
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := (t:ℝ)) (f := fun s => w (time s)) (C := ‖w‖)
        (fun s _ => w.norm_coe_le_norm _)
      rw [sub_zero, abs_of_nonneg t.property.1] at h
      exact h.trans (mul_le_of_le_one_right (norm_nonneg _) t.property.2)

@[simp] theorem primitive_apply (f : Path Y) (t : unitInterval) :
    primitive f t = ∫ s : ℝ in 0..(t:ℝ), f (time s) := rfl

/-- Pointwise evaluation of the operator path on the vector path,
transporting the existing Core Nemytskii bilinear map through Mathlib's
linear isometry for compact continuous maps. -/
def action : Path (Y →L[ℝ] Y) →L[ℝ] Path Y →L[ℝ] Path Y :=
  let e := (ContinuousMap.linearIsometryBoundedOfCompact (↥unitInterval) Y ℝ).toContinuousLinearEquiv
  let eA := (ContinuousMap.linearIsometryBoundedOfCompact (↥unitInterval)
    (Y →L[ℝ] Y) ℝ).toContinuousLinearEquiv
  ((ContinuousLinearMap.compL ℝ (Path Y) (C(↥unitInterval, Y)) (Path Y))
    e.toContinuousLinearMap).comp
    ((nemytskiiApplyCLM (↥unitInterval) Y Y).bilinearComp
      eA.symm.toContinuousLinearMap e.symm.toContinuousLinearMap)

@[simp] theorem action_apply (A : Path (Y →L[ℝ] Y)) (w : Path Y) (t : unitInterval) :
    action A w t = A t (w t) := rfl

/-- The Volterra integral operator associated to a continuous coefficient path. -/
def volterra : Path (Y →L[ℝ] Y) →L[ℝ] Path Y →L[ℝ] Path Y :=
  ((ContinuousLinearMap.compL ℝ (Path Y) (Path Y) (Path Y)) primitive).comp action

@[simp] theorem volterra_apply (A : Path (Y →L[ℝ] Y)) (w : Path Y) (t : unitInterval) :
    volterra A w t = ∫ s : ℝ in 0..(t:ℝ), A (time s) (w (time s)) := by
  change primitive (action A w) t = _
  simp only [primitive_apply, action_apply]


/-! ## The Volterra resolvent and its smooth dependence on the coefficient -/

section VolterraResolvent

open scoped Nat

lemma iterate_bound (A : Path (Y →L[ℝ] Y)) (w : Path Y) (n : ℕ) (t : unitInterval) :
    ‖(volterra A ^ n) w t‖ ≤ ‖A‖^n / n ! * ‖w‖ * (t:ℝ)^n := by
  induction n generalizing t with
  | zero => simpa using w.norm_coe_le_norm t
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, volterra_apply]
    let C := ‖A‖ * (‖A‖^n / n ! * ‖w‖)
    let f := fun r : ℝ => A (time r) ((volterra A ^ n) w (time r))
    have hpt : ∀ᵐ r : ℝ, r ∈ Ioc (0:ℝ) (t:ℝ) → ‖f r‖ ≤ C * r^n := by
      apply Filter.Eventually.of_forall
      intro r hr
      have hm : r ∈ unitInterval := ⟨hr.1.le, hr.2.trans t.property.2⟩
      have hx := ih (time r)
      rw [coe_time hm] at hx
      exact ((A (time r)).le_opNorm _).trans
        ((mul_le_mul (A.norm_coe_le_norm _) hx (norm_nonneg _) (norm_nonneg _)).trans
          (by unfold C; exact le_of_eq (mul_assoc _ _ _).symm))
    have hb : Continuous (fun r : ℝ => C*r^n) := by fun_prop
    refine (intervalIntegral.norm_integral_le_of_norm_le t.property.1 hpt
      (hb.intervalIntegrable _ _)).trans ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
      sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    exact le_of_eq (by unfold C; rw [div_mul_eq_div_div]; ring)

lemma iterate_norm (A : Path (Y →L[ℝ] Y)) (n : ℕ) :
    ‖volterra A ^ n‖ ≤ ‖A‖^n / n ! := by
  refine (volterra A ^ n).opNorm_le_bound (by positivity) fun w => ?_
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro t
  exact (iterate_bound A w n t).trans
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ t.property.1 t.property.2))

variable [CompleteSpace Y]

lemma volterra_unit (A : Path (Y →L[ℝ] Y)) : IsUnit (1 - volterra A) := by
  have h : Summable (fun n : ℕ => volterra A ^ n) :=
    Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖A‖) (iterate_norm A)
  exact ⟨⟨_, _, h.one_sub_mul_tsum_pow, h.tsum_pow_mul_one_sub⟩, rfl⟩

/-- The inverse of one minus the Volterra operator; factorial summability
ensures it exists for every coefficient path. -/
def resolvent (A : Path (Y →L[ℝ] Y)) : Path Y →L[ℝ] Path Y :=
  Ring.inverse (1 - volterra A)

lemma resolvent_smooth :
    ContDiff ℝ ∞ (resolvent (Y := Y)) := by
  rw [contDiff_iff_contDiffAt]
  intro A
  have h : ContDiffAt ℝ ∞ Ring.inverse (1 - volterra A) :=
    contDiffAt_ringInverse ℝ (volterra_unit A).unit
  have hv : ContDiff ℝ ∞ (fun B : Path (Y →L[ℝ] Y) => volterra B) := by
    apply ContinuousLinearMap.contDiff
  exact h.comp A (contDiffAt_const.sub hv.contDiffAt)

lemma resolvent_eq (A : Path (Y →L[ℝ] Y)) (w : Path Y) :
    resolvent A w = w + volterra A (resolvent A w) := by
  have h := DFunLike.congr_fun (Ring.mul_inverse_cancel _ (volterra_unit A)) w
  change resolvent A w - volterra A (resolvent A w) = w at h
  exact sub_eq_iff_eq_add.mp h

end VolterraResolvent

/-! ## Inhomogeneous solution paths -/

variable [CompleteSpace Y]

/-- The constant path associated with a vector. -/
def constant : Y →L[ℝ] Path Y :=
  LinearMap.mkContinuous
    { toFun := fun y => BoundedContinuousFunction.mkOfCompact ⟨fun _ => y, continuous_const⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun y => by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun _ => le_rfl

/-- The solution path with coefficient A, forcing F, and initial value y. -/
def source (A : Path (Y →L[ℝ] Y)) (F : Path Y) (y : Y) :=
  resolvent A (constant y + primitive F)

lemma source_smooth :
    ContDiff ℝ ∞ (fun p : Path (Y →L[ℝ] Y) × Path Y × Y => source p.1 p.2.1 p.2.2) := by
  unfold source
  apply (resolvent_smooth.comp contDiff_fst).clm_apply
  exact ((constant (Y := Y)).contDiff.comp (contDiff_snd.comp contDiff_snd)).add
    ((primitive (Y := Y)).contDiff.comp (contDiff_fst.comp contDiff_snd))

/-- The literal inhomogeneous integral equation on the whole unit interval. -/
def Equation (A : Path (Y →L[ℝ] Y)) (F : Path Y) (y : Y) (w : Path Y) : Prop :=
  ∀ t : unitInterval, w t = y + ∫ r : ℝ in 0..(t:ℝ), A (time r) (w (time r)) + F (time r)

omit [CompleteSpace Y] in
lemma equation_iff (A : Path (Y →L[ℝ] Y)) (F : Path Y) (y : Y) (w : Path Y) :
    Equation A F y w ↔ w = constant y + primitive F + volterra A w := by
  have hA : Continuous (fun r : ℝ => A (time r) (w (time r))) :=
    (A.continuous.comp time_cont).clm_apply (w.continuous.comp time_cont)
  have hF : Continuous (fun r : ℝ => F (time r)) := F.continuous.comp time_cont
  unfold Equation
  simp_rw [intervalIntegral.integral_add (hA.intervalIntegrable _ _) (hF.intervalIntegrable _ _),
    add_comm (∫ r : ℝ in (0:ℝ).._, A (time r) (w (time r))) _, ← add_assoc]
  exact ⟨fun h => BoundedContinuousFunction.ext h, fun h => fun t => DFunLike.congr_fun h t⟩

theorem source_spec (A : Path (Y →L[ℝ] Y)) (F : Path Y) (y : Y) :
    Equation A F y (source A F y) :=
  (equation_iff _ _ _ _).mpr (resolvent_eq A _)

/-- Uniqueness of the inhomogeneous Volterra equation: the factorial
resolvent gives its only continuous solution, with no smallness condition. -/
theorem eq_source_of_equation (A : Path (Y →L[ℝ] Y)) (F : Path Y) (y : Y) (w : Path Y)
    (h : Equation A F y w) : w = source A F y := by
  have hw := (equation_iff A F y w).mp h
  have hlin : (1 - volterra A) w = constant y + primitive F := by
    change w - volterra A w = constant y + primitive F
    exact sub_eq_iff_eq_add.mpr hw
  have h' := congr_arg (resolvent A) hlin
  change (Ring.inverse (1 - volterra A) * (1 - volterra A)) w =
    resolvent A (constant y + primitive F) at h'
  rw [Ring.inverse_mul_cancel _ (volterra_unit A)] at h'
  exact h'

end TruthMines.Core.Analysis.ODE.Volterra
