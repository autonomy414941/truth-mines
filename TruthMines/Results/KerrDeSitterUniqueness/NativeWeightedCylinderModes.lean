/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeWeightedLineODE
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicStripEquations
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-! # Actual harmonic-cylinder mode equations

The usual real sine/cosine projections are Lebesgue integrals on
a full period. Differentiation under the integral is justified on
compact rectangles, and the two integrations by parts have exactly
zero boundary terms by periodicity. The weighted hypothesis passes
to the modes by Fubini and domination. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Function
open scoped ContDiff Topology Interval BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness

def weightedCylinderMode (f : OrbitPlane→ℝ) (w : ℝ→ℝ) (y : ℝ) : ℝ :=
  ∫ x in Icc (0:ℝ) 2,w x*f (x,y)

theorem weightedCylinderMode_hasDerivAt {f : OrbitPlane→ℝ} (hf : ContDiff ℝ ∞ f)
    {w : ℝ→ℝ} (hw : Continuous w) (y : ℝ) :
    HasDerivAt (weightedCylinderMode f w) (weightedCylinderMode (orbD 1 f) w y) y := by
  let μ := volume.restrict (Icc (0:ℝ) 2)
  let F (y x : ℝ) := w x*f (x,y)
  let D (y x : ℝ) := w x*orbD 1 f (x,y)
  have hF (y : ℝ) : Continuous (F y) :=
    hw.mul (hf.continuous.comp (continuous_id.prodMk continuous_const))
  have hD (y : ℝ) : Continuous (D y) :=
    hw.mul ((orbD_smooth hf 1).continuous.comp (continuous_id.prodMk continuous_const))
  have hC : Continuous (fun p:OrbitPlane=>w p.1*orbD 1 f p) :=
    (hw.comp continuous_fst).mul (orbD_smooth hf 1).continuous
  obtain ⟨C,hC'⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0:ℝ) 2 ×ˢ Icc (y-1) (y+1))).exists_bound_of_continuousOn hC.continuousOn
  have hB : Integrable (fun _ : ℝ=>C) μ :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=μ) (F:=F) (F':=D) (bound:=fun _=>C) (s:=Ioo (y-1) (y+1))
      (Ioo_mem_nhds (by linarith) (by linarith) :
        Ioo (y-1) (y+1)∈𝓝 y)
      (Eventually.of_forall fun t=>(hF t).aestronglyMeasurable)
      ((hF y).continuousOn.integrableOn_compact isCompact_Icc)
      (hD y).aestronglyMeasurable
      (by
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc : MeasurableSet (Icc (0:ℝ) 2))] with x hx
        intro t ht
        exact hC' (x,t) ⟨hx,Ioo_subset_Icc_self ht⟩)
      hB
      (Eventually.of_forall fun x t _=>(sliceY_hasDeriv hf x t).const_mul (w x))
  exact H.2

theorem weightedCylinderMode_integrable {f : OrbitPlane→ℝ} (hf : ContDiff ℝ ∞ f)
    (hI : IntegrableOn (fun p:OrbitPlane=>|f p|/(1+p.2^2)) (Icc (0:ℝ) 2 ×ˢ univ) volume)
    {w : ℝ→ℝ} (hw : Continuous w) (hW : ∀ x, |w x|≤1) :
    Integrable (fun y=>|weightedCylinderMode f w y|/(1+y^2)) := by
  have h := hI
  unfold IntegrableOn at h
  rw [Measure.volume_eq_prod ℝ ℝ,←Measure.prod_restrict,Measure.restrict_univ] at h
  have H := h.integral_prod_right
  change Integrable (fun y=>∫ x in Icc (0:ℝ) 2,|f (x,y)|/(1+y^2)) volume at H
  have hd : Differentiable ℝ (weightedCylinderMode f w) :=
    fun y=>(weightedCylinderMode_hasDerivAt hf hw y).differentiableAt
  have hc := hd.continuous
  have ha : Continuous (fun y=>|weightedCylinderMode f w y|/(1+y^2)) :=
    hc.abs.div (continuous_const.add (continuous_id.pow 2)) (fun _=>by positivity)
  apply H.mono' ha.aestronglyMeasurable
  filter_upwards with y
  have hi : IntegrableOn (fun x=>|f (x,y)|) (Icc (0:ℝ) 2) volume :=
    (hf.continuous.comp (continuous_id.prodMk continuous_const)).abs.continuousOn.integrableOn_compact isCompact_Icc
  have ht : IntegrableOn (fun x=>‖w x*f (x,y)‖) (Icc (0:ℝ) 2) volume :=
    (hw.mul (hf.continuous.comp (continuous_id.prodMk continuous_const))).norm.continuousOn.integrableOn_compact isCompact_Icc
  have B : |weightedCylinderMode f w y|≤∫ x in Icc (0:ℝ) 2,|f (x,y)| := by
    unfold weightedCylinderMode
    rw [←Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_ae ht hi
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hW x)
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (abs_nonneg _) (by positivity))]
  have E : (∫ x in Icc (0:ℝ) 2,|f (x,y)|/(1+y^2))=(∫ x in Icc (0:ℝ) 2,|f (x,y)|)/(1+y^2) := by
    simp only [div_eq_mul_inv,integral_mul_const]
  rw [E]
  exact div_le_div_of_nonneg_right B (by positivity)

private theorem weightedCylinderMode_interval (f : OrbitPlane→ℝ) (w : ℝ→ℝ) (y : ℝ) :
    weightedCylinderMode f w y=∫ x in (0:ℝ)..2,w x*f (x,y) := by
  unfold weightedCylinderMode
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤2)]

private theorem periodicX_deriv (f : OrbitPlane→ℝ) (hf : ContDiff ℝ ∞ f)
    (hper : ∀ x y,f (x+2,y)=f (x,y)) (x y : ℝ) :
    orbD 0 f (x+2,y)=orbD 0 f (x,y) := by
  have E : (fun x=>f (x+2,y))=(fun x=>f (x,y)) := funext (fun x=>hper x y)
  have H := (sliceX_hasDeriv hf (x+2) y).comp x ((hasDerivAt_id x).add_const 2)
  change HasDerivAt (fun x=>f (x+2,y)) (orbD 0 f (x+2,y)*1) x at H
  rw [E,mul_one] at H
  exact H.unique (sliceX_hasDeriv hf x y)

/-- Exact projected ODE. The two boundary values of each weight and
its first derivative agree at the ends of the full period. -/
theorem weightedCylinderMode_equation {f : OrbitPlane→ℝ} (hf : ContDiff ℝ ∞ f)
    (hper : ∀ x y,f (x+2,y)=f (x,y)) (hLap : ∀ p,lap 1 f p=0)
    {w w' : ℝ→ℝ} {k : ℝ} (hw : Continuous w) (hw' : Continuous w')
    (hD : ∀ x,HasDerivAt w (w' x) x) (hDD : ∀ x,HasDerivAt w' (-k^2*w x) x)
    (hW : w 2=w 0) (hW' : w' 2=w' 0) (y : ℝ) :
    HasDerivAt (weightedCylinderMode (orbD 1 f) w) (k^2*weightedCylinderMode f w y) y := by
  have hd := weightedCylinderMode_hasDerivAt (orbD_smooth hf 1) hw y
  suffices E : weightedCylinderMode (orbD 1 (orbD 1 f)) w y=k^2*weightedCylinderMode f w y by
    rwa [E] at hd
  let F := fun x=>f (x,y)
  let Fx := fun x=>orbD 0 f (x,y)
  let Fxx := fun x=>orbD 0 (orbD 0 f) (x,y)
  have hF : Continuous F := hf.continuous.comp (continuous_id.prodMk continuous_const)
  have hFx : Continuous Fx := (orbD_smooth hf 0).continuous.comp (continuous_id.prodMk continuous_const)
  have hFxx : Continuous Fxx := (orbD_smooth (orbD_smooth hf 0) 0).continuous.comp
    (continuous_id.prodMk continuous_const)
  have he0 : F 2=F 0 := by simpa only [F,zero_add] using hper 0 y
  have he1 : Fx 2=Fx 0 := by simpa only [Fx,zero_add] using periodicX_deriv f hf hper 0 y
  have I1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u:=w) (v:=Fx) (u':=w') (v':=Fxx) (a:=0) (b:=2)
    hw.continuousOn hFx.continuousOn (fun x _=>hD x)
    (fun x _=>sliceX_hasDeriv (orbD_smooth hf 0) x y)
    (hw'.intervalIntegrable _ _) (hFxx.intervalIntegrable _ _)
  rw [hW,he1,sub_self,zero_sub] at I1
  have I2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u:=w') (v:=F) (u':=fun x=> -k^2*w x) (v':=Fx) (a:=0) (b:=2)
    hw'.continuousOn hF.continuousOn (fun x _=>hDD x)
    (fun x _=>sliceX_hasDeriv hf x y)
    ((continuous_const.mul hw).intervalIntegrable _ _) (hFx.intervalIntegrable _ _)
  rw [hW',he0,sub_self,zero_sub] at I2
  have IL : (∫ x in (0:ℝ)..2,w x*orbD 1 (orbD 1 f) (x,y))=
      -(∫ x in (0:ℝ)..2,w x*Fxx x) := by
    rw [←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x _
    have H := hLap (x,y)
    change (1:ℝ)⁻¹^2*Fxx x+orbD 1 (orbD 1 f) (x,y)=0 at H
    norm_num at H
    have E : orbD 1 (orbD 1 f) (x,y)= -Fxx x := by linarith
    change w x*orbD 1 (orbD 1 f) (x,y)= -(w x*Fxx x)
    rw [E]
    ring
  rw [weightedCylinderMode_interval,weightedCylinderMode_interval,IL,I1,I2]
  have E : (fun x=> -k^2*w x*F x)=fun x=> -k^2*(w x*f (x,y)) := by
    funext x
    unfold F
    ring
  rw [E,intervalIntegral.integral_const_mul]
  ring

/-- Nonzero real frequencies have zero projection, and the zero
frequency has a constant projection, under the actual weighted L¹
hypothesis. -/
theorem weightedCylinderMode_classify {f : OrbitPlane→ℝ} (hf : ContDiff ℝ ∞ f)
    (hper : ∀ x y,f (x+2,y)=f (x,y)) (hLap : ∀ p,lap 1 f p=0)
    (hI : IntegrableOn (fun p:OrbitPlane=>|f p|/(1+p.2^2)) (Icc (0:ℝ) 2 ×ˢ univ) volume)
    {w w' : ℝ→ℝ} {k : ℝ} (hw : Continuous w) (hw' : Continuous w')
    (hD : ∀ x,HasDerivAt w (w' x) x) (hDD : ∀ x,HasDerivAt w' (-k^2*w x) x)
    (hW : w 2=w 0) (hW' : w' 2=w' 0) (hbound : ∀ x,|w x|≤1) :
    (if k=0 then ∀ y,weightedCylinderMode f w y=weightedCylinderMode f w 0
      else ∀ y,weightedCylinderMode f w y=0) := by
  have I := weightedCylinderMode_integrable hf hI hw hbound
  have D := weightedCylinderMode_hasDerivAt hf hw
  have DD := weightedCylinderMode_equation hf hper hLap hw hw' hD hDD hW hW'
  split
  · rename_i h
    exact weightedLine_constant_of_second_zero I D (fun y=>by simpa only [h,zero_pow (by norm_num : 2≠0),zero_mul] using DD y)
  · rename_i h
    exact weightedLine_zero_of_second_mul (abs_pos.mpr h) I D (fun y=>by simpa only [sq_abs] using DD y)

end TruthMines.Results.KerrDeSitterUniqueness
