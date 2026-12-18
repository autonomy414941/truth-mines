module

public import TruthMines.NewtonResistance.Calibration
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Newton's problem on the unit disk, in the concave height formulation of
Wachsmuth, “New numerical solutions to Newton’s problem of least resistance
via a convex hull approach”, §1. We identify the Euclidean plane with ℂ over ℝ.

The derivative norm is the Euclidean gradient length. Values at points of
nondifferentiability are immaterial for concave profiles on this open domain.
We use the standard totalization of fderiv, which takes value zero there. -/

@[expose] public noncomputable section

open scoped Classical
open scoped Real
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace TruthMines.NewtonResistance

def disk : Set ℂ := ball 0 1

theorem disk_measurable : MeasurableSet disk := measurableSet_ball

@[simp] theorem mem_disk {x : ℂ} : x ∈ disk ↔ ‖x‖ < 1 := by simp [disk]

theorem area_ball (a : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball a r) = π * r ^ 2 := by
  rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.coe_toReal, mul_comm]
  rfl

theorem area_disk : volume.real disk = π := by
  simp [disk, area_ball _ (by norm_num : (0 : ℝ) ≤ 1)]

/-- Concavity and the height constraint are imposed only on the open disk. -/
def Admissible (M : ℝ) (u : ℂ → ℝ) : Prop :=
  ConcaveOn ℝ disk u ∧ ∀ x ∈ disk, 0 ≤ u x ∧ u x ≤ M

def Radial (u : ℂ → ℝ) : Prop := ∀ x ∈ disk, ∀ y ∈ disk, ‖x‖ = ‖y‖ → u x = u y

def speed (u : ℂ → ℝ) (x : ℂ) := ‖fderiv ℝ u x‖

def resistance (u : ℂ → ℝ) := ∫ x in disk, (1 + speed u x ^ 2)⁻¹

def minimum (M : ℝ) : ℝ := sInf (resistance '' {u | Admissible M u})

def radialMinimum (M : ℝ) : ℝ :=
  sInf (resistance '' {u | Admissible M u ∧ Radial u})

def saving (u : ℂ → ℝ) := ∫ x in disk, gain (speed u x)

theorem speed_nonneg (u : ℂ → ℝ) (x : ℂ) : 0 ≤ speed u x := norm_nonneg _

theorem disk_const (a : ℝ) : IntegrableOn (fun _ => a) disk := by
  exact integrableOn_const measure_ball_lt_top.ne

theorem gain_integrable (u : ℂ → ℝ) : IntegrableOn (fun x => gain (speed u x)) disk := by
  have hm := ((measurable_fderiv ℝ u).norm.pow_const 2)
  apply IntegrableOn.of_bound measure_ball_lt_top
    (hm.div (measurable_const.add hm)).aestronglyMeasurable 1
  exact ae_of_all _ fun x => by
    change ‖gain (speed u x)‖ ≤ 1
    rw [Real.norm_of_nonneg (gain_nonneg _)]
    exact gain_le_one _

theorem resistance_eq (u : ℂ → ℝ) : resistance u = π - saving u := by
  have he (x : ℂ) : (1 + speed u x ^ 2)⁻¹ = 1 - gain (speed u x) := by
    unfold gain
    field_simp
    ring
  unfold resistance saving
  simp only [he]
  rw [integral_sub (disk_const _) (gain_integrable u), setIntegral_const, area_disk]
  simp

end TruthMines.NewtonResistance
