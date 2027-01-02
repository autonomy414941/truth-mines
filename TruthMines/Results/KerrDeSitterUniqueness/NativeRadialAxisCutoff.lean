/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialHalfRectEnergy
public import TruthMines.Core.Analysis.EllipticRegularity.Sobolev
import Mathlib.Tactic

/-! # Smooth cutoffs of a radial tube

The real cutoff is a smooth transition of the actual squared radial
coordinate. Its derivative is supported in a tube of thickness three
times the scale and is bounded by a fixed constant divided by the scale.
The true radial cylinder has finite measure. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff ENNReal BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Analysis.EllipticRegularity
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def radialAxisScale (n:ℕ):ℝ:=1/((n:ℝ)+1)

theorem radialAxisScale_pos (n:ℕ):0<radialAxisScale n:=by
  unfold radialAxisScale
  positivity

theorem radialAxisScale_tendsto : Tendsto radialAxisScale atTop (𝓝 0):=
  tendsto_one_div_add_atTop_nhds_zero_nat

def radialAxisArg (ε:ℝ)(z:E₃):ℝ:=((z 0)^2+(z 1)^2-ε^2)/(3*ε^2)

def radialAxisCutoff (ε:ℝ)(z:E₃):ℝ:=Real.smoothTransition (radialAxisArg ε z)

private theorem radialAxisArg_smooth (ε:ℝ):ContDiff ℝ ∞ (radialAxisArg ε):=
  ((((EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 3)).contDiff.pow 2).add
    ((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 3)).contDiff.pow 2)).sub contDiff_const).div_const _

theorem radialAxisCutoff_smooth (ε:ℝ):ContDiff ℝ ∞ (radialAxisCutoff ε):=
  Real.smoothTransition.contDiff.comp (radialAxisArg_smooth ε)

theorem radialAxisCutoff_bounds (ε:ℝ)(z:E₃):
    0≤radialAxisCutoff ε z∧radialAxisCutoff ε z≤1:=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem radialAxisCutoff_zero {ε:ℝ}(hε:0<ε){z:E₃}(hz:‖radialProj z‖≤ε):
    radialAxisCutoff ε z=0:=by
  apply Real.smoothTransition.zero_of_nonpos
  unfold radialAxisArg
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  rw [←radialNorm_sq]
  nlinarith [norm_nonneg (radialProj z)]

theorem radialAxisCutoff_one {ε:ℝ}(hε:0<ε){z:E₃}(hz:2*ε≤‖radialProj z‖):
    radialAxisCutoff ε z=1:=by
  apply Real.smoothTransition.one_of_one_le
  unfold radialAxisArg
  apply (le_div_iff₀ (by positivity : 0<3*ε^2)).mpr
  rw [←radialNorm_sq]
  nlinarith [norm_nonneg (radialProj z)]

theorem radialAxisCutoff_tendsto {z:E₃}(hz:radialProj z≠0):
    Tendsto (fun n=>radialAxisCutoff (radialAxisScale n) z) atTop (𝓝 1):=by
  apply tendsto_const_nhds.congr'
  have h:=radialAxisScale_tendsto.eventually (Iio_mem_nhds
    (show (0:ℝ)<‖radialProj z‖/2 by positivity [norm_pos_iff.mpr hz]))
  filter_upwards [h] with n hn
  symm
  exact radialAxisCutoff_one (radialAxisScale_pos n) (by linarith)

private theorem radialAxisArg_partial (ε:ℝ)(z:E₃)(i:Fin 3):
    partialDeriv i (radialAxisArg ε) z=
      (2*(stdBasis i 0*z 0+stdBasis i 1*z 1))/(3*ε^2):=by
  let f:=fun w:E₃=>(w 0)^2+(w 1)^2-ε^2
  have hd0:DifferentiableAt ℝ (fun w:E₃=>w 0) z:=
    (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 3)).differentiableAt
  have hd1:DifferentiableAt ℝ (fun w:E₃=>w 1) z:=
    (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 3)).differentiableAt
  have hf:DifferentiableAt ℝ f z:=((hd0.pow 2).add (hd1.pow 2)).sub (differentiableAt_const (ε^2))
  have F(k:Fin 3):partialDeriv i (fun w:E₃=>w k) z=stdBasis i k:=by
    change fderiv ℝ (EuclideanSpace.proj (𝕜:=ℝ) k) z (stdBasis i)=_
    rw [ContinuousLinearMap.fderiv]
    rfl
  have hdP0:DifferentiableAt ℝ (fun w:E₃=>(w 0)^2) z:=hd0.pow 2
  have hdP1:DifferentiableAt ℝ (fun w:E₃=>(w 1)^2) z:=hd1.pow 2
  have hdS:DifferentiableAt ℝ (fun w:E₃=>(w 0)^2+(w 1)^2) z:=hdP0.add hdP1
  have D:partialDeriv i f z=2*z 0*stdBasis i 0+2*z 1*stdBasis i 1:=by
    unfold f
    rw [partialDeriv_sub hdS (differentiableAt_const (ε^2)),
      partialDeriv_add hdP0 hdP1,partialDeriv_sq hd0,partialDeriv_sq hd1,
      partialDeriv_const,F,F,sub_zero]
  change partialDeriv i (fun w=>f w/(3*ε^2)) z=_
  simp_rw [div_eq_mul_inv,mul_comm (f _) _]
  rw [partialDeriv_smul hf,D]
  ring

private theorem radialAxisCutoff_partial (ε:ℝ)(z:E₃)(i:Fin 3):
    partialDeriv i (radialAxisCutoff ε) z=
      deriv Real.smoothTransition (radialAxisArg ε z)*
        (2*(stdBasis i 0*z 0+stdBasis i 1*z 1))/(3*ε^2):=by
  have h:HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (radialAxisArg ε z))
      (radialAxisArg ε z):=
    ((Real.smoothTransition.contDiff:ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp) _).hasDerivAt
  have hf:HasFDerivAt (radialAxisArg ε) (fderiv ℝ (radialAxisArg ε) z) z:=
    ((radialAxisArg_smooth ε).differentiable (by simp) z).hasFDerivAt
  change fderiv ℝ (Real.smoothTransition∘radialAxisArg ε) z (stdBasis i)=_
  rw [(h.comp_hasFDerivAt z hf).fderiv]
  change deriv Real.smoothTransition (radialAxisArg ε z)*partialDeriv i (radialAxisArg ε) z=_
  rw [radialAxisArg_partial]
  ring

theorem radialAxisCutoff_partial_zero {ε:ℝ}(hε:0<ε){z:E₃}(hz:3*ε≤‖radialProj z‖)
    (i:Fin 3):partialDeriv i (radialAxisCutoff ε) z=0:=by
  have he:radialAxisCutoff ε=ᶠ[𝓝 z] (fun _=>1):=by
    filter_upwards [(isOpen_Ioi.preimage radialProj.continuous.norm).mem_nhds
      (show 2*ε<‖radialProj z‖ by linarith)] with w hw
    exact radialAxisCutoff_one hε (show 2*ε<‖radialProj w‖ from hw).le
  unfold partialDeriv
  rw [he.fderiv_eq]
  simp

/-- A common true derivative bound. Away from the thin tube the
derivative vanishes identically. -/
theorem exists_radialAxisCutoff_partial_bound :
    ∃C≥0,∀ε>0,∀z:E₃,∀i:Fin 3,|partialDeriv i (radialAxisCutoff ε) z|≤C/ε:=by
  obtain ⟨M,hM,hder⟩:=exists_bound_deriv_smoothTransition
  refine ⟨2*M,by positivity,?_⟩
  intro ε hε z i
  by_cases hz:3*ε≤‖radialProj z‖
  · rw [radialAxisCutoff_partial_zero hε hz,abs_zero]
    positivity
  have h0:|z 0|≤‖radialProj z‖:=by
    have H:=radialNorm_sq z
    nlinarith [norm_nonneg (radialProj z),abs_nonneg (z 0),sq_abs (z 0),sq_nonneg (z 1)]
  have h1:|z 1|≤‖radialProj z‖:=by
    have H:=radialNorm_sq z
    nlinarith [norm_nonneg (radialProj z),abs_nonneg (z 1),sq_abs (z 1),sq_nonneg (z 0)]
  have hb:|stdBasis i 0*z 0+stdBasis i 1*z 1|≤3*ε:=by
    fin_cases i <;> simp [stdBasis] <;> linarith
  rw [radialAxisCutoff_partial,abs_div,abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),
    abs_of_nonneg (by positivity : 0≤3*ε^2)]
  apply (div_le_iff₀ (by positivity : 0<3*ε^2)).mpr
  have H:=mul_le_mul (hder (radialAxisArg ε z)) (mul_le_mul_of_nonneg_left hb (by norm_num : 0≤(2:ℝ)))
    (by positivity) hM.le
  calc
    _≤M*(2*(3*ε)):=H
    _=(2*M/ε)*(3*ε^2):=by field_simp [hε.ne']

theorem radialAxisCutoff_test {Z:Set E₃}{φ:E₃→ℝ}(hφ:IsSmoothTestOn Z φ)
    {ε:ℝ}(hε:0<ε):
    IsSmoothTestOn (Z∩{z|radialProj z≠0}) (fun z=>radialAxisCutoff ε z*φ z):=by
  have H:=hφ.mul_left_of_contDiff (radialAxisCutoff_smooth ε)
  refine ⟨H.1,H.2.1,?_⟩
  have hsup:tsupport (fun z=>radialAxisCutoff ε z*φ z)⊆{z:E₃|ε≤‖radialProj z‖}:=by
    apply closure_minimal _ (isClosed_le continuous_const radialProj.continuous.norm)
    intro z hz
    by_contra nh
    apply hz
    change radialAxisCutoff ε z*φ z=0
    rw [radialAxisCutoff_zero hε (le_of_lt (lt_of_not_ge nh)),zero_mul]
  intro z hz
  have Hrad:ε≤‖radialProj z‖:=hsup hz
  exact ⟨H.2.2 hz,norm_pos_iff.mp (hε.trans_le Hrad)⟩

theorem radialThinCylinder_measure_ne_top (ε a b:ℝ):
    volume (radialThinCylinder ε a b)≠⊤:=by
  rw [radialThinCylinder_eq,radialSplit_measurePreserving.measure_preimage
    (measurableSet_ball.prod measurableSet_Icc).nullMeasurableSet,Measure.prod_prod]
  exact ENNReal.mul_ne_top measure_ball_lt_top.ne isCompact_Icc.measure_lt_top.ne

theorem radialOpenCylinder_measure_ne_top (r a b:ℝ):
    volume (radialOpenCylinder r a b)≠⊤:=by
  apply ne_top_of_le_ne_top (radialThinCylinder_measure_ne_top r a b)
  apply measure_mono
  intro z hz
  change ‖radialProj z‖<r∧z 2∈Ioo a b at hz
  change ‖radialProj z‖∈Ico 0 r∧z 2∈Icc a b
  exact ⟨⟨norm_nonneg _,hz.1⟩,Ioo_subset_Icc_self hz.2⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
