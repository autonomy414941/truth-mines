/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFamilyAxisRates
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMovingResidualTransportRates
import Mathlib.Tactic

/-! # Actual homogeneous rows and the normalized moving-family kernel

This assembles the literal raw residual derivative, two scalar axis
rows, horizon-area derivative, and rectangle normalization derivative.
The two geometric inputs (axisymmetric weighted index and noncritical
horizon twist) remain separate theorems; the analytic kernel step does
not assume any additional gauge trace or moving-coordinate condition.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff BigOperators Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation.JointRegularFamily

variable (F:JointRegularFamily)

theorem rawTarget_atNative_base (S:Space)(Q:GlobalTwist S){t:ℝ}(h:F.AtNative S Q t):
    ∀p∈Exterior,TargetEquationsAt S.μ ((F.rawTarget S.Λ Q.J).slice t) p:=by
  have EQ:(F.rawTarget S.Λ Q.J).slice t=(F.physicalTarget S.Λ Q.J).slice t:=by
    have E:∀p:OrbitPlane,F.movingCoordinate (t,p)=(t,p):=by
      intro p
      simp [movingCoordinate,h.scale_one]
    simp only [JointTarget.slice,rawTarget,physicalTarget,radialFactor,R,A,C,Wm,
      Function.comp_apply,h.scale_one,one_mul,E]
  rw [EQ]
  exact fun p hp=>F.atNative_baseEquations S Q h hp

theorem bordered_kernel_rates_all (S:Space)(Q:GlobalTwist S){t:ℝ}(h:F.AtNative S Q t)
    (hrefl:F.ReflectedFamily)(hidx:HorizonIndexAtMostOne S)
    (hy0:∀y∈Ioo (0:ℝ) Real.pi,d S.μ 1 Q.Y (0,y)≠0)
    (hyπ:∀y∈Ioo (0:ℝ) Real.pi,d S.μ 1 Q.Y (Real.pi,y)≠0)
    (hraw:∀p∈Exterior,∀k:Fin 4,HasDerivAt (fun s=>F.rawResidual S.μ S.Λ Q.J k (s,p)) 0 t)
    (hC:∀x∈Ioo (0:ℝ) Real.pi,∀y,y=0∨y=Real.pi→
      HasDerivAt (fun s=>((F.rawTrial hrefl s).regularConstraint (S.μ/F.scale s) Q.J (x,y)).im) 0 t)
    {x₀:ℝ}(hx₀:x₀∈Icc (0:ℝ) Real.pi)
    (hAxis:∀y,y=0∨y=Real.pi→HasDerivAt (F.rawAxisDefect x₀ y) 0 t)
    (hArea:HasDerivAt (F.rawArea 0) 0 t)
    (hNorm:HasDerivAt (F.rawNormalization (nativeRegularFields S Q).r) 0 t):
    deriv F.scale t=0∧∀p∈closedOrbitRect2,parameterRate F.r t p=0∧
      parameterRate F.a t p=0∧parameterRate F.b t p=0∧parameterRate F.W t p=0:=by
  have E:∀p∈Exterior,EquationsAt S.μ ((F.regularVariation t).fields (actualTargetBackground S Q)) p:=
    fun p hp=>F.atNative_covariantEquations S Q h hp
      (F.physicalResidualRateZero_of_raw S.μ S.Λ Q.J hp h.scale_one (F.rawTarget_atNative_base S Q h) (hraw p hp))
  exact nativeHarmonicGauge_normalized_kernel_all S Q F h hrefl hidx hy0 hyπ E
      (F.nativeAxis_rate_from_scalar_rows S Q h hrefl hx₀ hC hAxis)
      ((F.nativeArea_rate S Q h hrefl (Or.inl rfl)).unique hArea)
      ((F.rawNormalization_rate (nativeRegularFields S Q).r (nativeRegularFields S Q).r_smooth t).unique hNorm)

theorem bordered_kernel_rates (S:Space)(Q:GlobalTwist S){t:ℝ}(h:F.AtNative S Q t)
    (hrefl:F.ReflectedFamily)(hn:¬IsModel S)(hidx:HorizonIndexAtMostOne S)
    (hy0:∀y∈Ioo (0:ℝ) Real.pi,d S.μ 1 Q.Y (0,y)≠0)
    (hyπ:∀y∈Ioo (0:ℝ) Real.pi,d S.μ 1 Q.Y (Real.pi,y)≠0)
    (hraw:∀p∈Exterior,∀k:Fin 4,HasDerivAt (fun s=>F.rawResidual S.μ S.Λ Q.J k (s,p)) 0 t)
    (hC:∀x∈Ioo (0:ℝ) Real.pi,∀y,y=0∨y=Real.pi→
      HasDerivAt (fun s=>((F.rawTrial hrefl s).regularConstraint (S.μ/F.scale s) Q.J (x,y)).im) 0 t)
    {x₀:ℝ}(hx₀:x₀∈Icc (0:ℝ) Real.pi)
    (hAxis:∀y,y=0∨y=Real.pi→HasDerivAt (F.rawAxisDefect x₀ y) 0 t)
    (hArea:HasDerivAt (F.rawArea 0) 0 t)
    (hNorm:HasDerivAt (F.rawNormalization (nativeRegularFields S Q).r) 0 t):
    deriv F.scale t=0∧∀p∈closedOrbitRect2,parameterRate F.r t p=0∧
      parameterRate F.a t p=0∧parameterRate F.b t p=0∧parameterRate F.W t p=0:=by
  by_cases hm:IsModel S
  · exact (hn hm).elim
  · exact F.bordered_kernel_rates_all S Q h hrefl hidx hy0 hyπ hraw hC hx₀ hAxis hArea hNorm

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation.JointRegularFamily
