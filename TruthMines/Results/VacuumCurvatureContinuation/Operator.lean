module

public import TruthMines.Results.VacuumCurvatureContinuation.Rays
import Mathlib.Tactic.Linarith

/-! # The averaged homotopy operator and its first derivative -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

namespace Average

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] {A : V → V →L[ℝ] Z}

def correct (A : Form V Z) (p : V) := vol⁻¹ • ∫ b in ball, primitive (base b) A p

theorem joint (h : ContDiff ℝ 1 A) :
    ContDiff ℝ 1 (fun q : V × Space => primitive (base q.2) A q.1) := by
  let K := fun q : V × Space => part (base q.2) A q.1
  have hs : ContDiff ℝ 1 K.uncurry := by
    unfold K Function.uncurry part
    simp only [path_apply]
    have hd : ContDiff ℝ 1 (fun b => base b) := by
      unfold base
      simp only [event_sum]
      fun_prop
    fun_prop
  exact smooth (f := K) isCompact_Icc hs

theorem regular (h : ContDiff ℝ 1 A) : ContDiff ℝ 1 (correct A) := by
  exact contDiff_const.smul (smooth (f := fun p b => primitive (base b) A p) ball_compact
    (joint h))

theorem correct_derivative (h : ContDiff ℝ 1 A) (p v : V) :
    fderiv ℝ (correct A) p v = vol⁻¹ • ∫ b in ball,
      fderiv ℝ (primitive (base b) A) p v := by
  let K := fun p b => primitive (base b) A p
  have hh := (smooth (μ := volume) (f := K) ball_compact (joint h)).differentiable one_ne_zero p
  unfold correct
  rw [fderiv_fun_const_smul hh]
  exact congrArg (fun z : Z => vol⁻¹ • z)
    (differentiate (μ := volume) (f := K) ball_compact (joint h) p v)

theorem residual (h : ContDiff ℝ 1 A) (p v : V) :
    fderiv ℝ (correct A) p v - A p v = vol⁻¹ • ∫ b in ball,
      (fderiv ℝ (primitive (base b) A) p v - A p v) := by
  have hd : Continuous (fun b => fderiv ℝ (primitive (base b) A) p v) :=
    ((partial_cont (f := fun p b => primitive (base b) A p) (joint h)).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  have hconst : IntegrableOn (fun _ : Space => A p v) ball volume :=
    continuousOn_const.integrableOn_compact ball_compact
  rw [correct_derivative h, integral_sub (hd.continuousOn.integrableOn_compact ball_compact) hconst,
    setIntegral_const,smul_sub,← smul_assoc]
  change _ = _ - (vol⁻¹ * vol) • A p v
  rw [inv_mul_cancel₀ vol_pos.ne',one_smul]

end Average

end TruthMines.Results.VacuumCurvatureContinuation
