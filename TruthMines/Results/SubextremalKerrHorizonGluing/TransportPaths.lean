module

public import TruthMines.Results.SubextremalKerrHorizonGluing.Volterra
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Normed.Ring.Units

/-!
# Smooth transport by the Volterra resolvent
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Parametric

open MeasureTheory

/-! ## The Volterra resolvent and its smooth dependence on the coefficient -/

section VolterraResolvent

open scoped Nat
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma end_apply (P Q : Path Y →L[ℝ] Path Y) (w : Path Y) : (P*Q) w = P (Q w) := rfl

lemma iterate_bound (A : Path (Y →L[ℝ] Y)) (w : Path Y) (n : ℕ) (t : Window) :
    ‖(volterra A ^ n) w t‖ ≤ ‖A‖^n / n ! * ‖w‖ * (t:ℝ)^n := by
  induction n generalizing t with
  | zero => simpa using w.norm_coe_le_norm t
  | succ n ih =>
    rw [pow_succ', end_apply, volterra_apply]
    let C := ‖A‖ * (‖A‖^n / n ! * ‖w‖)
    let f := fun r : ℝ => A (time r) ((volterra A ^ n) w (time r))
    have hpt : ∀ᵐ r : ℝ, r ∈ Ioc (0:ℝ) (t:ℝ) → ‖f r‖ ≤ C * r^n := by
      apply Filter.Eventually.of_forall
      intro r hr
      have hm : r ∈ Window := ⟨hr.1.le, hr.2.trans t.property.2⟩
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

/-! ## Transport on paths and naturality under a change of interval -/

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

def constant : Y →L[ℝ] Path Y :=
  LinearMap.mkContinuous
    { toFun := fun y => BoundedContinuousFunction.mkOfCompact ⟨fun _ => y, continuous_const⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun y => by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun _ => le_rfl

def source (A : Path (Y →L[ℝ] Y)) (F : Path Y) (y : Y) :=
  resolvent A (constant y + primitive F)

lemma source_smooth :
    ContDiff ℝ ∞ (fun p : Path (Y →L[ℝ] Y) × Path Y × Y => source p.1 p.2.1 p.2.2) := by
  unfold source
  apply (resolvent_smooth.comp contDiff_fst).clm_apply
  exact ((constant (Y := Y)).contDiff.comp (contDiff_snd.comp contDiff_snd)).add
    ((primitive (Y := Y)).contDiff.comp (contDiff_fst.comp contDiff_snd))

def Equation (A : Path (Y →L[ℝ] Y)) (F : Path Y) (y : Y) (w : Path Y) : Prop :=
  ∀ t : Window, w t = y + ∫ r : ℝ in 0..(t:ℝ), A (time r) (w (time r)) + F (time r)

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

/-- The endpoint of the normalized integration interval. -/
def last : Window := ⟨1, zero_le_one, le_rfl⟩

end TruthMines.SubextremalKerrHorizonGluing.Parametric
