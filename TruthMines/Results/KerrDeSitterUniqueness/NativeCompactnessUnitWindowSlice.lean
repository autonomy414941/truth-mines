/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCompactnessIntegralBounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

/-! # Actual weighted radial slices of the native orbit fields

The smooth angularly weighted slice uses integration over the physical
polar interval, with differentiation under the integral. Its twice
differentiated radial moment satisfies the shared compactness flux
identity, including the two true axis ends.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
open Set Filter MeasureTheory Function
open scoped ContDiff Topology Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness

def compactnessWeightedSlice (f : OrbitPlane→ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..Real.pi,Real.sin y*f (x,y)

theorem compactnessWeightedSlice_set (f : OrbitPlane→ℝ) (x : ℝ) :
    compactnessWeightedSlice f x=∫ y in Icc (0:ℝ) Real.pi,Real.sin y*f (x,y) := by
  rw [compactnessWeightedSlice,intervalIntegral.integral_of_le Real.pi_pos.le,integral_Icc_eq_integral_Ioc]

private theorem weightedSlice_integrable {f : OrbitPlane→ℝ} (hf : Continuous f) (x : ℝ) :
    IntervalIntegrable (fun y=>Real.sin y*f (x,y)) volume 0 Real.pi :=
  (Real.continuous_sin.mul (hf.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _

theorem compactnessWeightedSlice_continuous {f : OrbitPlane→ℝ} (hf : Continuous f) :
    Continuous (compactnessWeightedSlice f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let F (a y : ℝ) := Real.sin y*f (a,y)
  have hF (a : ℝ) : Continuous (F a) :=
    Real.continuous_sin.mul (hf.comp (continuous_const.prodMk continuous_id))
  have hC : Continuous (fun p:OrbitPlane=>Real.sin p.2*f p) :=
    (Real.continuous_sin.comp continuous_snd).mul hf
  obtain ⟨C,hC'⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (x-1) (x+1) ×ˢ Icc (0:ℝ) Real.pi)).exists_bound_of_continuousOn hC.continuousOn
  apply intervalIntegral.continuousAt_of_dominated_interval (μ:=volume) (bound:=fun _=>C)
    (Eventually.of_forall fun a=>(hF a).aestronglyMeasurable)
  · filter_upwards [Ioo_mem_nhds (by linarith : x-1<x) (by linarith : x<x+1)] with a ha
    exact Eventually.of_forall fun y hy=>hC' (a,y) ⟨Ioo_subset_Icc_self ha,
      by rw [uIoc_of_le Real.pi_pos.le] at hy; exact Ioc_subset_Icc_self hy⟩
  · exact continuous_const.intervalIntegrable _ _
  · exact Eventually.of_forall fun y _=>
      (continuous_const.mul (hf.comp (continuous_id.prodMk continuous_const))).continuousAt

theorem compactnessWeightedSlice_hasDerivAt {f : OrbitPlane→ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt (compactnessWeightedSlice f) (compactnessWeightedSlice (orbD 0 f) x) x := by
  let μ := volume.restrict (Icc (0:ℝ) Real.pi)
  let F (a y : ℝ) := Real.sin y*f (a,y)
  let D (a y : ℝ) := Real.sin y*orbD 0 f (a,y)
  have hF (a : ℝ) : Continuous (F a) :=
    Real.continuous_sin.mul (hf.continuous.comp (continuous_const.prodMk continuous_id))
  have hD (a : ℝ) : Continuous (D a) :=
    Real.continuous_sin.mul ((orbD_smooth hf 0).continuous.comp (continuous_const.prodMk continuous_id))
  have hC : Continuous (fun p:OrbitPlane=>Real.sin p.2*orbD 0 f p) :=
    (Real.continuous_sin.comp continuous_snd).mul (orbD_smooth hf 0).continuous
  obtain ⟨C,hC'⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (x-1) (x+1) ×ˢ Icc (0:ℝ) Real.pi)).exists_bound_of_continuousOn hC.continuousOn
  have hB : Integrable (fun _ : ℝ=>C) μ :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=μ) (F:=F) (F':=D) (bound:=fun _=>C) (s:=Ioo (x-1) (x+1))
    (Ioo_mem_nhds (by linarith) (by linarith) : Ioo (x-1) (x+1)∈𝓝 x)
    (Eventually.of_forall fun a=>(hF a).aestronglyMeasurable)
    ((hF x).continuousOn.integrableOn_compact isCompact_Icc)
    (hD x).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc : MeasurableSet (Icc (0:ℝ) Real.pi))] with y hy
      intro a ha
      exact hC' (a,y) ⟨Ioo_subset_Icc_self ha,hy⟩)
    hB (Eventually.of_forall fun y a _=>(sliceX_hasDeriv hf a y).const_mul (Real.sin y))
  simpa only [funext (compactnessWeightedSlice_set f),compactnessWeightedSlice_set (orbD 0 f)] using H.2

theorem compactnessWeightedSlice_add {f g : OrbitPlane→ℝ} (hf : Continuous f) (hg : Continuous g)
    (x : ℝ) :
    compactnessWeightedSlice (fun p=>f p+g p) x=
      compactnessWeightedSlice f x+compactnessWeightedSlice g x := by
  unfold compactnessWeightedSlice
  simp_rw [mul_add]
  exact intervalIntegral.integral_add (weightedSlice_integrable hf x) (weightedSlice_integrable hg x)

theorem compactnessWeightedSlice_sub {f g : OrbitPlane→ℝ} (hf : Continuous f) (hg : Continuous g)
    (x : ℝ) :
    compactnessWeightedSlice (fun p=>f p-g p) x=
      compactnessWeightedSlice f x-compactnessWeightedSlice g x := by
  unfold compactnessWeightedSlice
  simp_rw [mul_sub]
  exact intervalIntegral.integral_sub (weightedSlice_integrable hf x) (weightedSlice_integrable hg x)

theorem compactnessWeightedSlice_const (k x : ℝ) :
    compactnessWeightedSlice (fun _=>k) x=2*k := by
  unfold compactnessWeightedSlice
  rw [intervalIntegral.integral_mul_const,integral_sin]
  norm_num

theorem compactnessWeightedSlice_scale (k : ℝ) (f : OrbitPlane→ℝ) (x : ℝ) :
    compactnessWeightedSlice (fun p=>k*f p) x=k*compactnessWeightedSlice f x := by
  unfold compactnessWeightedSlice
  simp_rw [show ∀ y,Real.sin y*(k*f (x,y))=k*(Real.sin y*f (x,y)) from fun y=>by ring]
  rw [intervalIntegral.integral_const_mul]

theorem compactnessWeightedSlice_mono {f g : OrbitPlane→ℝ} (hf : Continuous f) (hg : Continuous g)
    (x : ℝ) (h : ∀ y∈Icc (0:ℝ) Real.pi,f (x,y)≤g (x,y)) :
    compactnessWeightedSlice f x≤compactnessWeightedSlice g x := by
  unfold compactnessWeightedSlice
  exact intervalIntegral.integral_mono_on Real.pi_pos.le (weightedSlice_integrable hf x)
    (weightedSlice_integrable hg x) (fun y hy=>mul_le_mul_of_nonneg_left (h y hy)
      (Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2))

theorem compactnessWeightedSlice_abs_le {f : OrbitPlane→ℝ} (_hf : Continuous f) (x : ℝ) :
    |compactnessWeightedSlice f x|≤compactnessWeightedSlice (fun p=>|f p|) x := by
  unfold compactnessWeightedSlice
  refine (intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans_eq ?_
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le Real.pi_pos.le] at hy
  change |Real.sin y*f (x,y)|=Real.sin y*|f (x,y)|
  rw [abs_mul,abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2)]

variable (S : Space) (T : GlobalTwist S)

def compactnessWindowProfile (p : OrbitPlane) : ℝ := regularLogV S p+S.a p

theorem compactnessWindowProfile_smooth : ContDiff ℝ ∞ (compactnessWindowProfile S) :=
  (regularLogV_smooth S).add S.a_smooth

def compactnessWindowEnergy (x : ℝ) : ℝ :=
  compactnessWeightedSlice (fun p=>compactnessEnergy S T p+(|S.a p|+|regularLogV S p|)) x

theorem compactnessWindowEnergy_continuous : Continuous (compactnessWindowEnergy S T) :=
  compactnessWeightedSlice_continuous ((compactnessEnergy_smooth S T).continuous.add
    (S.a_smooth.continuous.abs.add (regularLogV_smooth S).continuous.abs))

/-- The genuine normalized slice version of the compactness flux, with
the physical second derivative factor. -/
theorem compactnessWindow_slice_flux (x : ℝ) (hx : x∈Icc (0:ℝ) Real.pi) :
    S.μ⁻¹^2*compactnessWeightedSlice (orbD 0 (orbD 0 (compactnessWindowProfile S))) x=
      2-compactnessWeightedSlice (compactnessEnergy S T) x+
        compactnessWeightedSlice (fun p=>S.a p-regularLogV S p) x := by
  let v := regularLogV S
  let w := S.a
  let g := compactnessWindowProfile S
  let X := fun p=>S.μ⁻¹^2*Real.sin p.2*orbD 0 g p
  let Y := fun p=>Real.sin p.2*orbD 1 g p+Real.cos p.2*(v p-w p)
  have vs := regularLogV_smooth S
  have ws := S.a_smooth
  have gs : ContDiff ℝ ∞ g := compactnessWindowProfile_smooth S
  have Ys : ContDiff ℝ ∞ Y := ((sineCoord_smooth 1).mul (orbD_smooth gs 1)).add
    ((cosineCoord_smooth 1).mul (vs.sub ws))
  obtain ⟨xd,H,yzero⟩ := compactness_divFlux_on_rect S T
  have e (y : ℝ) (hy : y∈Icc 0 Real.pi) :
      S.μ⁻¹^2*(Real.sin y*orbD 0 (orbD 0 g) (x,y))+orbD 1 Y (x,y)=
        Real.sin y*(1-compactnessEnergy S T (x,y)+w (x,y)-v (x,y)) := by
    have h := H (show (x,y)∈closedOrbitRect2 from ⟨hx,hy⟩)
    change orbD 0 X (x,y)+orbD 1 Y (x,y)=_ at h
    have hX : orbD 0 X (x,y)=S.μ⁻¹^2*Real.sin y*orbD 0 (orbD 0 g) (x,y) := xd (x,y)
    rw [hX] at h
    change S.μ⁻¹^2*Real.sin y*orbD 0 (orbD 0 g) (x,y)+orbD 1 Y (x,y)=_ at h
    simpa only [mul_assoc] using h
  have hyI := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _=>sliceY_hasDeriv Ys x y)
    (((orbD_smooth Ys 1).continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 Real.pi)
  have hz : (∫ y in (0:ℝ)..Real.pi,orbD 1 Y (x,y))=0 := by
    rw [hyI]
    have h := yzero x hx
    change Y (x,0)=0∧Y (x,Real.pi)=0 at h
    rw [h.1,h.2,sub_self]
  have I := intervalIntegral.integral_congr (μ:=volume) (a:=0) (b:=Real.pi) (f:=fun y=>
    S.μ⁻¹^2*(Real.sin y*orbD 0 (orbD 0 g) (x,y))+orbD 1 Y (x,y))
    (g:=fun y=>Real.sin y*(1-compactnessEnergy S T (x,y)+w (x,y)-v (x,y)))
    (fun y hy=>e y (by rwa [uIcc_of_le Real.pi_pos.le] at hy))
  have xi := weightedSlice_integrable (orbD_smooth (orbD_smooth gs 0) 0).continuous x
  have yi : IntervalIntegrable (fun y=>orbD 1 Y (x,y)) volume 0 Real.pi :=
    ((orbD_smooth Ys 1).continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_add (xi.const_mul _) yi,intervalIntegral.integral_const_mul,hz,add_zero] at I
  change S.μ⁻¹^2*compactnessWeightedSlice (orbD 0 (orbD 0 g)) x=
    compactnessWeightedSlice (fun p=>1-compactnessEnergy S T p+w p-v p) x at I
  have ef : Continuous (compactnessEnergy S T) := (compactnessEnergy_smooth S T).continuous
  have Hf : (fun p:OrbitPlane=>1-compactnessEnergy S T p+w p-v p)=
      fun p=>(1-compactnessEnergy S T p)+(w p-v p) := by funext p; ring
  have A := compactnessWeightedSlice_add (f:=fun p:OrbitPlane=>1-compactnessEnergy S T p)
    (g:=fun p=>w p-v p) (continuous_const.sub ef) (ws.continuous.sub vs.continuous) x
  have B := compactnessWeightedSlice_sub (f:=fun _:OrbitPlane=>1) (g:=compactnessEnergy S T)
    continuous_const ef x
  rw [Hf,A,B,compactnessWeightedSlice_const] at I
  simpa only [mul_one] using I

end TruthMines.Results.KerrDeSitterUniqueness
end
