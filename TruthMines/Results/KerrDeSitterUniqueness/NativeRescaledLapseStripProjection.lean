/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ReflectedCalculus
public import TruthMines.Core.MeasureTheory.CompactKernelDerivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # The actual cosine projection of the rescaled lapse equation

The transverse weighted integral has two genuine parameter
derivatives. Integrating the transverse divergence gives the
endpoint contribution in the paper's strip inequality, with
the correct sign at both ends. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Interval Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity

namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

def rescaledStrip (T:ℝ):Set OrbitPlane:=Icc 0 1×ˢIcc (-T) T

def stripCosFrequency (T:ℝ):ℝ:=Real.pi/(2*T)

def stripCosProjection (u:OrbitPlane→ℝ)(T x:ℝ):ℝ:=
  ∫ y in -T..T,u (x,y)*Real.cos (stripCosFrequency T*y)

theorem stripCosFrequency_pos {T:ℝ}(hT:0<T):0<stripCosFrequency T:=
  div_pos Real.pi_pos (mul_pos (by norm_num) hT)

theorem stripCosFrequency_mul {T:ℝ}(hT:0<T):stripCosFrequency T*T=Real.pi/2:=by
  unfold stripCosFrequency
  field_simp [hT.ne']

theorem stripCos_nonneg {T y:ℝ}(hT:0<T)(hy:y∈Icc (-T) T):
    0≤Real.cos (stripCosFrequency T*y):=by
  have k0:=(stripCosFrequency_pos hT).le
  apply Real.cos_nonneg_of_mem_Icc
  have L:=mul_le_mul_of_nonneg_left hy.1 k0
  have R:=mul_le_mul_of_nonneg_left hy.2 k0
  rw [mul_neg,stripCosFrequency_mul hT] at L
  rw [stripCosFrequency_mul hT] at R
  exact ⟨L,R⟩

theorem stripCosProjection_hasDerivAt {u:OrbitPlane→ℝ}(hu:ContDiff ℝ ∞ u)
    {T:ℝ}(hT:0<T)(x:ℝ):
    HasDerivAt (stripCosProjection u T) (stripCosProjection (orbD 0 u) T x) x:=by
  let I:=Icc (-T) T
  let : CompactSpace I:=isCompact_iff_compactSpace.mp (show IsCompact I from isCompact_Icc)
  let μI:Measure I:=volume.comap Subtype.val
  let w:ℝ→ℝ:=fun y=>Real.cos (stripCosFrequency T*y)
  have wc:Continuous w:=Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hw : Integrable (fun y:I=>w y.val) μI:=
    (integrableOn_iff_comap_subtypeVal (show MeasurableSet I from measurableSet_Icc)).mp
      (wc.continuousOn.integrableOn_compact isCompact_Icc)
  let g:ℝ×I→ℝ:=fun q=>u (q.1,q.2.val)
  let D:ℝ×I→ℝ:=fun q=>orbD 0 u (q.1,q.2.val)
  have cg:Continuous g:=hu.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have cd:Continuous D:=(orbD_smooth hu 0).continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have H:=TruthMines.Core.MeasureTheory.integral_weightedKernel_hasDerivAt hw g D cg cd
    (fun t y=>sliceX_hasDeriv hu t y.val) x
  have A(f:OrbitPlane→ℝ)(r:ℝ):
      (∫ y:I,w y.val*f (r,y.val) ∂μI)=stripCosProjection f T r:=by
    dsimp [μI,I]
    refine (integral_subtype_comap measurableSet_Icc (fun y:ℝ=>w y*f (r,y))).trans ?_
    unfold stripCosProjection
    rw [intervalIntegral.integral_of_le (by linarith : -T≤T),integral_Icc_eq_integral_Ioc]
    congr 1
    funext y
    exact mul_comm _ _
  change HasDerivAt (fun t=>∫y:I,w y.val*u (t,y.val) ∂μI)
    (∫y:I,w y.val*orbD 0 u (x,y.val) ∂μI) x at H
  rw [show (fun t=>∫y:I,w y.val*u (t,y.val) ∂μI)=stripCosProjection u T from funext (A u),
    A (orbD 0 u) x] at H
  exact H

theorem stripCosProjection_deriv {u:OrbitPlane→ℝ}(hu:ContDiff ℝ ∞ u)
    {T:ℝ}(hT:0<T):deriv (stripCosProjection u T)=stripCosProjection (orbD 0 u) T:=
  funext fun x=>(stripCosProjection_hasDerivAt hu hT x).deriv

theorem stripCosProjection_second_deriv {u:OrbitPlane→ℝ}(hu:ContDiff ℝ ∞ u)
    {T:ℝ}(hT:0<T):
    deriv (deriv (stripCosProjection u T))=stripCosProjection (orbD 0 (orbD 0 u)) T:=by
  rw [stripCosProjection_deriv hu hT,stripCosProjection_deriv (orbD_smooth hu 0) hT]

/-- The actual normal derivative integral controls the projection's
left derivative, uniformly without any one-sign assumption on u_x. -/
theorem stripCosProjection_left_deriv_le_abs {u:OrbitPlane→ℝ}(hu:ContDiff ℝ ∞ u)
    {T:ℝ}(hT:0<T):
    deriv (stripCosProjection u T) 0≤∫y in -T..T,|orbD 0 u (0,y)|:=by
  rw [stripCosProjection_deriv hu hT]
  unfold stripCosProjection
  have A:Continuous (fun y=>orbD 0 u (0,y)):=(orbD_smooth hu 0).continuous.comp
    (continuous_const.prodMk continuous_id)
  have B:Continuous (fun y=>Real.cos (stripCosFrequency T*y)):=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  apply intervalIntegral.integral_mono_on (μ:=volume) (show -T≤T by linarith)
    ((A.mul B).intervalIntegrable _ _) (A.abs.intervalIntegrable _ _)
  intro y _
  change orbD 0 u (0,y)*Real.cos (stripCosFrequency T*y)≤|orbD 0 u (0,y)|
  exact (le_abs_self _).trans (by rw [abs_mul];simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (stripCosFrequency T*y)) (abs_nonneg (orbD 0 u (0,y))))

theorem stripCosProjection_nonneg {u:OrbitPlane→ℝ}{T:ℝ}(hT:0<T)
    (hu:∀p∈rescaledStrip T,0≤u p){x:ℝ}(hx:x∈Icc 0 1):0≤stripCosProjection u T x:=by
  unfold stripCosProjection
  exact intervalIntegral.integral_nonneg (by linarith) (fun y hy=>mul_nonneg (hu (x,y) ⟨hx,hy⟩) (stripCos_nonneg hT hy))

theorem stripCosProjection_zero_left {u:OrbitPlane→ℝ}{T:ℝ}
    (h0:∀y,u (0,y)=0):stripCosProjection u T 0=0:=by
  unfold stripCosProjection
  simp [h0]

/-- The exact transverse endpoint contribution from an explicit
one-variable primitive. This is the two integrations by parts
with the sine boundary terms retained. -/
theorem stripCosProjection_transverse {u:OrbitPlane→ℝ}(hu:ContDiff ℝ ∞ u)
    {T:ℝ}(hT:0<T)(x:ℝ):
    stripCosProjection (orbD 1 (orbD 1 u)) T x+
      stripCosFrequency T^2*stripCosProjection u T x=
        stripCosFrequency T*(u (x,T)+u (x,-T)):=by
  let k:=stripCosFrequency T
  let U:=fun y=>u (x,y)
  let Y:=fun y=>orbD 1 u (x,y)
  let YY:=fun y=>orbD 1 (orbD 1 u) (x,y)
  let B:=fun y=>Y y*Real.cos (k*y)+k*U y*Real.sin (k*y)
  let Q:=fun y=>YY y*Real.cos (k*y)+k^2*(U y*Real.cos (k*y))
  have uc:Continuous U:=hu.continuous.comp (continuous_const.prodMk continuous_id)
  have yc:Continuous Y:=(orbD_smooth hu 1).continuous.comp (continuous_const.prodMk continuous_id)
  have yyc:Continuous YY:=(orbD_smooth (orbD_smooth hu 1) 1).continuous.comp
    (continuous_const.prodMk continuous_id)
  have cosc:Continuous (fun y=>Real.cos (k*y)):=Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have sinc:Continuous (fun y=>Real.sin (k*y)):=Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have bc:Continuous B:=(yc.mul cosc).add ((continuous_const.mul uc).mul sinc)
  have qc:Continuous Q:=(yyc.mul cosc).add (continuous_const.mul (uc.mul cosc))
  have D(y:ℝ):HasDerivAt B (Q y) y:=by
    have dc:=((hasDerivAt_id y).const_mul k).cos
    have ds:=((hasDerivAt_id y).const_mul k).sin
    have dY:HasDerivAt Y (YY y) y:=sliceY_hasDeriv (orbD_smooth hu 1) x y
    have dU:HasDerivAt U (Y y) y:=sliceY_hasDeriv hu x y
    have H:=(dY.mul dc).add ((dU.const_mul k).mul ds)
    change HasDerivAt B _ y at H
    convert H using 1
    simp [Q,id_eq]
    ring
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (show -T≤T by linarith)
    bc.continuousOn (fun y _=>D y) (qc.intervalIntegrable _ _)
  have e:k*T=Real.pi/2:=stripCosFrequency_mul hT
  have en:k*(-T)= -(Real.pi/2):=by rw [mul_neg,e]
  have bt:B T=k*u (x,T):=by simp [B,e,U,Real.cos_pi_div_two,Real.sin_pi_div_two]
  have bn:B (-T)= -k*u (x,-T):=by simp [B,en,U,Real.cos_neg,Real.sin_neg,Real.cos_pi_div_two,Real.sin_pi_div_two]
  change (∫ y in -T..T,YY y*Real.cos (k*y)+k^2*(U y*Real.cos (k*y)))=B T-B (-T) at I
  have h1:IntervalIntegrable (fun y=>YY y*Real.cos (k*y)) volume (-T) T:=(yyc.mul cosc).intervalIntegrable _ _
  have h2:IntervalIntegrable (fun y=>k^2*(U y*Real.cos (k*y))) volume (-T) T:=
    (continuous_const.mul (uc.mul cosc)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 h2,intervalIntegral.integral_const_mul,bt,bn] at I
  change stripCosProjection (orbD 1 (orbD 1 u)) T x+
    stripCosFrequency T^2*stripCosProjection u T x=_ at I
  linarith only [I]

/-- The native projected differential inequality, including both
actual transverse lapse values, without discarding them in the identity. -/
theorem stripCosProjection_equation {u V:OrbitPlane→ℝ}(hu:ContDiff ℝ ∞ u)
    (hV:ContDiff ℝ ∞ V){T:ℝ}(hT:0<T)
    (hpde:∀p∈rescaledStrip T,conformalLaplacian 1 u p= -V p*u p)
    {x:ℝ}(hx:x∈Icc 0 1):
    deriv (deriv (stripCosProjection u T)) x-stripCosFrequency T^2*stripCosProjection u T x=
      -stripCosProjection (fun p=>V p*u p) T x-stripCosFrequency T*(u (x,T)+u (x,-T)):=by
  let k:=stripCosFrequency T
  let a:=fun y=>orbD 0 (orbD 0 u) (x,y)*Real.cos (k*y)
  let b:=fun y=>V (x,y)*u (x,y)*Real.cos (k*y)
  let c:=fun y=>orbD 1 (orbD 1 u) (x,y)*Real.cos (k*y)
  have ca:Continuous a:=((orbD_smooth (orbD_smooth hu 0) 0).continuous.comp
    (continuous_const.prodMk continuous_id)).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have cb:Continuous b:=((hV.mul hu).continuous.comp (continuous_const.prodMk continuous_id)).mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have cc:Continuous c:=((orbD_smooth (orbD_smooth hu 1) 1).continuous.comp
    (continuous_const.prodMk continuous_id)).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have I:(∫y in -T..T,a y)= ∫y in -T..T,-b y-c y:=by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (by linarith : -T≤T)] at hy
    have e:=hpde (x,y) ⟨hx,hy⟩
    change 1⁻¹^2*orbD 0 (orbD 0 u) (x,y)+orbD 1 (orbD 1 u) (x,y)=-V (x,y)*u (x,y) at e
    norm_num at e
    dsimp [a,b,c]
    linear_combination Real.cos (k*y)*e
  have hb:IntervalIntegrable (fun y=> -b y) volume (-T) T:=cb.neg.intervalIntegrable _ _
  have hc:IntervalIntegrable c volume (-T) T:=cc.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hb hc] at I
  rw [intervalIntegral.integral_neg] at I
  change stripCosProjection (orbD 0 (orbD 0 u)) T x=
    -stripCosProjection (fun p=>V p*u p) T x-stripCosProjection (orbD 1 (orbD 1 u)) T x at I
  rw [stripCosProjection_second_deriv hu hT,I]
  linarith only [stripCosProjection_transverse hu hT x]

theorem stripCosProjection_subsolution {u V:OrbitPlane→ℝ}(hu:ContDiff ℝ ∞ u)
    (hV:ContDiff ℝ ∞ V){T:ℝ}(hT:0<T)
    (un:∀p∈rescaledStrip T,0≤u p)(vn:∀p∈rescaledStrip T,0≤V p)
    (hpde:∀p∈rescaledStrip T,conformalLaplacian 1 u p= -V p*u p)
    {x:ℝ}(hx:x∈Icc 0 1):
    deriv (deriv (stripCosProjection u T)) x-stripCosFrequency T^2*stripCosProjection u T x≤0:=by
  rw [stripCosProjection_equation hu hV hT hpde hx]
  have A:0≤stripCosProjection (fun p=>V p*u p) T x:=
    stripCosProjection_nonneg hT (fun p hp=>mul_nonneg (vn p hp) (un p hp)) hx
  have B:0≤stripCosFrequency T*(u (x,T)+u (x,-T)):=
    mul_nonneg (stripCosFrequency_pos hT).le
      (add_nonneg (un (x,T) ⟨hx,⟨by linarith,le_rfl⟩⟩) (un (x,-T) ⟨hx,⟨le_rfl,by linarith⟩⟩))
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
