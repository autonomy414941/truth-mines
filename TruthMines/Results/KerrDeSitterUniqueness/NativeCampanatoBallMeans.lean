/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-! # Actual Hilbert-valued ball means and quadratic oscillations

The finite-volume mean minimizes the integral squared distance to
a constant. Restricting an actual ball therefore cannot increase
its minimized squared oscillation, and the nested mean difference
has a quantitative bound. These are the mean estimates used in
Ambrosio's Campanato proof (2009–10 PDE lectures, §8 and §10). -/

@[expose] public noncomputable section
set_option autoImplicit false
open Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped BigOperators RealInnerProductSpace ENNReal
namespace TruthMines.Results.KerrDeSitterUniqueness.Campanato

variable {X F:Type*} [MeasurableSpace X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Orthogonal decomposition around the genuine finite-measure average. -/
theorem l2Average_variance_identity (μ:Measure X) [IsFiniteMeasure μ]
    {f:X→F}(hf:MemLp f 2 μ)(a:F):
    (∫x,‖f x-a‖^2 ∂μ)=(∫x,‖f x-average μ f‖^2 ∂μ)+μ.real univ*‖average μ f-a‖^2:=by
  let m:=average μ f
  have hfm:MemLp (fun x=>f x-m) 2 μ:=hf.sub (memLp_const _)
  have hfi:Integrable (fun x=>f x-m) μ:=hfm.integrable (by norm_num)
  have hsq:Integrable (fun x=>‖f x-m‖^2) μ:=hfm.norm.integrable_sq
  have hc:Integrable (fun x=>inner ℝ (f x-m) (m-a)) μ:=hfi.inner_const _
  have hc0:(∫x,inner ℝ (f x-m) (m-a) ∂μ)=0:=by
    rw [show (fun x=>inner ℝ (f x-m) (m-a))=(fun x=>inner ℝ (m-a) (f x-m)) from funext fun x=>real_inner_comm _ _]
    rw [integral_inner hfi,show (∫x,f x-m ∂μ)=0 from integral_sub_average μ f]
    simp
  calc
    _=∫x,‖f x-m‖^2+2*inner ℝ (f x-m) (m-a)+‖m-a‖^2 ∂μ:=by
      apply integral_congr_ae
      exact Eventually.of_forall fun x=>by
        change ‖f x-a‖^2=‖f x-m‖^2+2*inner ℝ (f x-m) (m-a)+‖m-a‖^2
        rw [←norm_add_sq_real,sub_add_sub_cancel]
    _=_:=by
      have h1:=integral_add hsq (hc.const_mul (2:ℝ))
      have h2:=integral_add (hsq.add (hc.const_mul (2:ℝ))) (integrable_const (‖m-a‖^2))
      simp only [Pi.add_apply] at h1 h2
      rw [h2,h1,integral_const_mul,hc0,integral_const]
      simp [m,smul_eq_mul]

/-- Mean minimizes square error; the final term also bounds the
distance from the actual mean to any specified constant. -/
theorem l2Average_minimal (μ:Measure X) [IsFiniteMeasure μ]
    {f:X→F}(hf:MemLp f 2 μ)(a:F):
    (∫x,‖f x-average μ f‖^2 ∂μ)≤∫x,‖f x-a‖^2 ∂μ:=by
  rw [l2Average_variance_identity μ hf a]
  exact le_add_of_nonneg_right (by positivity)

theorem l2Average_square_distance (μ:Measure X) [IsFiniteMeasure μ]
    {f:X→F}(hf:MemLp f 2 μ)(a:F):
    μ.real univ*‖average μ f-a‖^2≤∫x,‖f x-a‖^2 ∂μ:=by
  rw [l2Average_variance_identity μ hf a]
  exact le_add_of_nonneg_left (integral_nonneg fun _=>sq_nonneg _)

end TruthMines.Results.KerrDeSitterUniqueness.Campanato

namespace TruthMines.Results.KerrDeSitterUniqueness.Campanato

variable {n:ℕ} {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The actual Lebesgue average on a closed ball. -/
def ballL2Mean (f:E→F)(x:E)(r:ℝ):F:=average (volume.restrict (closedBall x r)) f

/-- The actual unnormalized squared oscillation, about its mean. -/
def ballL2Oscillation (f:E→F)(x:E)(r:ℝ):ℝ:=
  ∫z in closedBall x r,‖f z-ballL2Mean f x r‖^2

omit [CompleteSpace F] in
theorem ballL2Oscillation_nonneg (f:E→F)(x:E)(r:ℝ):0≤ballL2Oscillation f x r:=
  integral_nonneg fun _=>sq_nonneg _

theorem ballL2Oscillation_minimal {f:E→F}{x:E}{r:ℝ}
    (hf:MemLp f 2 (volume.restrict (closedBall x r)))(a:F):
    ballL2Oscillation f x r≤∫z in closedBall x r,‖f z-a‖^2:=by
  let :IsFiniteMeasure (volume.restrict (closedBall x r)):=isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  exact l2Average_minimal _ hf a

theorem ballL2Oscillation_mono {f:E→F}{x y:E}{r R:ℝ}
    (hsub:closedBall x r⊆closedBall y R)
    (hf:MemLp f 2 (volume.restrict (closedBall y R))):
    ballL2Oscillation f x r≤ballL2Oscillation f y R:=by
  let :IsFiniteMeasure (volume.restrict (closedBall y R)):=isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hsmall:MemLp f 2 (volume.restrict (closedBall x r)):=hf.mono_measure (Measure.restrict_mono hsub le_rfl)
  exact (ballL2Oscillation_minimal hsmall (ballL2Mean f y R)).trans
    (setIntegral_mono_set ((hf.sub (memLp_const _)).norm.integrable_sq)
      (Eventually.of_forall fun _=>sq_nonneg _) hsub.eventuallySubset)

/-- Nested-ball comparison, also valid for different centers. -/
theorem ballL2Mean_distance_sq {f:E→F}{x y:E}{r R:ℝ}
    (hsub:closedBall x r⊆closedBall y R)
    (hf:MemLp f 2 (volume.restrict (closedBall y R))):
    volume.real (closedBall x r)*‖ballL2Mean f x r-ballL2Mean f y R‖^2≤ballL2Oscillation f y R:=by
  let :IsFiniteMeasure (volume.restrict (closedBall x r)):=isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  let :IsFiniteMeasure (volume.restrict (closedBall y R)):=isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hsmall:MemLp f 2 (volume.restrict (closedBall x r)):=hf.mono_measure (Measure.restrict_mono hsub le_rfl)
  have H:=l2Average_square_distance (volume.restrict (closedBall x r)) hsmall (ballL2Mean f y R)
  rw [measureReal_restrict_apply_univ] at H
  exact H.trans (setIntegral_mono_set ((hf.sub (memLp_const _)).norm.integrable_sq)
      (Eventually.of_forall fun _=>sq_nonneg _) hsub.eventuallySubset)

end TruthMines.Results.KerrDeSitterUniqueness.Campanato
