/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHarmonicGaugeInjectivity
public import TruthMines.Core.Analysis.ParametricIntervalIntegral
import Mathlib.Tactic

/-! # Actual area and time-normalization rows of the moving family

The area is the same nonlinear horizon integral used in the bordered
problem. Its derivative is taken under the compact interval integral,
including the moving modulus before restriction to either end.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace JointRegularFamily

variable (F:JointRegularFamily)

def rawArea (x t:ℝ):ℝ:=
  2*Real.pi*∫y in (0:ℝ)..Real.pi,Real.sin y*Real.exp (F.rawQreg (t,(x,y)))

def rawAreaDensity (x:ℝ)(z:ℝ×ℝ):ℝ:=
  Real.sin z.2*Real.exp (F.rawQreg (z.1,(x,z.2)))

theorem rawAreaDensity_smooth (x:ℝ):ContDiff ℝ ∞ (F.rawAreaDensity x):=
  (Real.contDiff_sin.comp contDiff_snd).mul
    (Real.contDiff_exp.comp (F.rawQreg_smooth.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))))

theorem rawArea_rate (x t:ℝ):
    HasDerivAt (F.rawArea x)
      (2*Real.pi*∫y in (0:ℝ)..Real.pi,F.rawAreaDensity x (t,y)*parameterRate F.rawQreg t (x,y)) t:=by
  let A:=F.rawAreaDensity x
  have As:ContDiff ℝ ∞ A:=F.rawAreaDensity_smooth x
  obtain ⟨H,E⟩:=TruthMines.Core.Analysis.hasFDerivAt_intervalIntegral_local
    (U:=univ) (ε_s:=1) isOpen_univ Real.pi_pos.le zero_lt_one
    (F:=A) ((As.of_le (by simp)).contDiffOn) (mem_univ t)
  have D:=H.hasDerivAt
  rw [←H.fderiv] at D
  have I:=E 1
  rw [I] at D
  have f (y:ℝ):fderiv ℝ A (t,y) (1,0)=A (t,y)*parameterRate F.rawQreg t (x,y):=by
    have path:HasDerivAt (fun s:ℝ=>(s,y)) ((1,0):ℝ×ℝ) t:=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    have K:= (As.differentiable (by simp) (t,y)).hasFDerivAt.comp_hasDerivAt t path
    have L:=((jointSlice_time_rate (F.rawQreg_smooth.differentiable (by simp) (t,(x,y)))).exp).const_mul (Real.sin y)
    change HasDerivAt (fun s=>A (s,y)) _ t at K L
    have R:=K.unique L
    change fderiv ℝ A (t,y) (1,0)=_ at R
    rw [R]
    unfold A rawAreaDensity
    ring
  simp_rw [f] at D
  exact D.const_mul (2*Real.pi)

theorem rawQreg_normal_zero (hrefl:F.ReflectedFamily)(μ:ℝ)(t:ℝ){x y:ℝ}(hx:x=0∨x=Real.pi):
    d μ 0 (fun q=>F.rawQreg (t,q)) (x,y)=0:=by
  have H:Real.sin x=0:=by rcases hx with rfl|rfl <;> simp
  rw [d0]
  change μ⁻¹*orbD 0 (fun q=>F.rawQreg (t,q)) (x,y)=0
  have fs:ContDiff ℝ ∞ (fun q=>F.rawQreg (t,q)):=F.rawQreg_smooth.comp (contDiff_const.prodMk contDiff_id)
  rw [reflected_derivativeX_zero fs (F.rawQreg_reflected hrefl t) H,mul_zero]

theorem nativeArea_rate (S:Space)(Q:GlobalTwist S){t:ℝ}(h:F.AtNative S Q t)(hrefl:F.ReflectedFamily)
    {x:ℝ}(hx:x=0∨x=Real.pi):
    HasDerivAt (F.rawArea x) (horizonAreaDifferential S (F.regularVariation t) x) t:=by
  have D:=F.rawArea_rate x t
  have I:∀y,F.rawAreaDensity x (t,y)*parameterRate F.rawQreg t (x,y)=
      meridianDensity S (x,y)*(F.regularVariation t).s (x,y):=by
    intro y
    have W:F.rawAreaDensity x (t,y)=meridianDensity S (x,y):=by
      unfold rawAreaDensity rawQreg
      rw [h.a_eq,h.b_eq,native_meridian_sine_exp S Q (x,y)]
    have R:parameterRate F.rawQreg t (x,y)=(F.regularVariation t).s (x,y):=by
      rw [F.regularVariation_s_eq,F.movingRate_eq S.μ S.μ_pos.ne' F.rawQreg_smooth h.scale_one,
        F.rawQreg_normal_zero hrefl S.μ t hx,mul_zero,add_zero]
    rw [W,R]
  simp_rw [I] at D
  exact D

def rawNormalization (r₀:OrbitPlane→ℝ)(t:ℝ):ℝ:=
  ∫p in closedOrbitRect2,F.r (t,p)-r₀ p

theorem rawNormalization_rate (r₀:OrbitPlane→ℝ)(rs:ContDiff ℝ ∞ r₀)(t:ℝ):
    HasDerivAt (F.rawNormalization r₀) (∫p in closedOrbitRect2,parameterRate F.r t p) t:=by
  -- Work successively on the two genuine compact intervals.
  let H:JointPoint→ℝ:=fun z=>F.r z-r₀ z.2
  have Hs:ContDiff ℝ ∞ H:=F.r_smooth.sub (rs.comp contDiff_snd)
  let A:ℝ×ℝ→ℝ:=fun z=>∫y in (0:ℝ)..Real.pi,H (z.1,(z.2,y))
  let B:(ℝ×ℝ)×ℝ→ℝ:=fun z=>H (z.1.1,(z.1.2,z.2))
  have Bs:ContDiff ℝ ∞ B:=Hs.comp ((contDiff_fst.comp contDiff_fst).prodMk
    ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
  have As:ContDiff ℝ ∞ A:=by
    rw [←contDiffOn_univ]
    exact TruthMines.Core.Analysis.contDiffOn_intervalIntegral_finiteDim
      (U:=univ) (ε_s:=1) isOpen_univ Real.pi_pos.le zero_lt_one (Bs.contDiffOn)
  obtain ⟨D,E⟩:=TruthMines.Core.Analysis.hasFDerivAt_intervalIntegral_local
    (U:=univ) (ε_s:=1) isOpen_univ Real.pi_pos.le zero_lt_one
    (F:=A) ((As.of_le (by simp)).contDiffOn) (mem_univ t)
  have D1:=D.hasDerivAt
  have De:fderiv ℝ (fun s=>∫x in (0:ℝ)..Real.pi,A (s,x)) t 1=
      ∫x in (0:ℝ)..Real.pi,∫y in (0:ℝ)..Real.pi,parameterRate F.r t (x,y):=by
    rw [E 1]
    apply intervalIntegral.integral_congr
    intro x _
    have K:=TruthMines.Core.Analysis.fderiv_intervalIntegral_eval (U:=univ) (ε_s:=1)
      isOpen_univ Real.pi_pos.le zero_lt_one (F:=B) Bs.contDiffOn (mem_univ (t,x)) (1,0)
    change fderiv ℝ A (t,x) (1,0)=_ at K ⊢
    rw [K]
    apply intervalIntegral.integral_congr
    intro y _
    have path:HasDerivAt (fun s:ℝ=>((s,x),y)) (((1,0),0):(ℝ×ℝ)×ℝ) t:=
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)).prodMk (hasDerivAt_const t y)
    have P:= (Bs.differentiable (by simp) ((t,x),y)).hasFDerivAt.comp_hasDerivAt t path
    have R:HasDerivAt (fun s=>F.r (s,(x,y))-r₀ (x,y))
        (parameterRate F.r t (x,y)) t:=
      (jointSlice_time_rate (F.r_smooth.differentiable (by simp) (t,(x,y)))).sub_const _
    exact P.unique R
  have rect {f:OrbitPlane→ℝ}(fc:Continuous f):
      (∫p in closedOrbitRect2,f p)=∫x in (0:ℝ)..Real.pi,∫y in (0:ℝ)..Real.pi,f (x,y):=by
    have K:IsCompact closedOrbitRect2:=isCompact_Icc.prod isCompact_Icc
    have I:IntegrableOn f closedOrbitRect2 volume:=fc.continuousOn.integrableOn_compact K
    change IntegrableOn f (Icc (0:ℝ) Real.pi ×ˢ Icc (0:ℝ) Real.pi) at I
    change (∫p in Icc (0:ℝ) Real.pi ×ˢ Icc (0:ℝ) Real.pi,f p)=_
    rw [Measure.volume_eq_prod ℝ ℝ] at I ⊢
    rw [setIntegral_prod f I,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le Real.pi_pos.le]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le Real.pi_pos.le]
  have F0:F.rawNormalization r₀=fun s=>∫x in (0:ℝ)..Real.pi,A (s,x):=by
    funext s
    unfold rawNormalization
    exact rect ((F.r_smooth.continuous.comp (continuous_const.prodMk continuous_id)).sub rs.continuous)
  have R0:Continuous (parameterRate F.r t):=(parameterRate_globalSmooth F.r_smooth t).continuous
  rw [←D.fderiv,De] at D1
  rw [F0,rect R0]
  exact D1

end JointRegularFamily

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
