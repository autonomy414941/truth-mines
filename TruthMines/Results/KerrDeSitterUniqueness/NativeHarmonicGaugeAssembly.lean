/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHarmonicGaugeData
public import TruthMines.Results.KerrDeSitterUniqueness.NativeGaugeTwistTrace
public import TruthMines.Results.KerrDeSitterUniqueness.NativeGaugeKernel
import Mathlib.Tactic

/-! # Two-ended gauge reduction of the actual infinitesimal kernel

The index and horizon twist noncriticality hypotheses are kept explicit.
All boundary trace and gauge conditions are now derived from the moving
family and its genuine fixed-area, fixed-spin linearized equations.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff BigOperators Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem nativeHarmonicGauge_kernel_all (S:Space)(Q:GlobalTwist S)(F:JointRegularFamily){t:ℝ}
    (hbase:F.AtNative S Q t)(hrefl:F.ReflectedFamily)(hidx:HorizonIndexAtMostOne S)
    (hy0:∀y∈Ioo (0:ℝ) Real.pi,d S.μ 1 Q.Y (0,y)≠0)
    (hyπ:∀y∈Ioo (0:ℝ) Real.pi,d S.μ 1 Q.Y (Real.pi,y)≠0)
    (hEq:∀p∈Exterior,EquationsAt S.μ ((F.regularVariation t).fields (actualTargetBackground S Q)) p)
    (hAxis:∀x∈Icc (0:ℝ) Real.pi,∀y,y=0∨y=Real.pi→
      (F.regularVariation t).s (x,y)=2*(F.regularVariation t).P (x,y))
    (hArea:horizonAreaDifferential S (F.regularVariation t) 0=0):
    ∃G:ConformalGauge,∃P:PolarGaugeFactor G,
      GaugeCR S.μ G closedOrbitRect2 ∧
      (∀x,G.η (x,0)=0∧G.η (x,Real.pi)=0) ∧
      (∀y∈Icc (0:ℝ) Real.pi,G.u (0,y)=0∧G.u (Real.pi,y)= -F.movingShift S.μ t Real.pi) ∧
      let R:=(F.regularVariation t).add (regularGaugeVariation S.μ (nativeRegularFields S Q) G P Q.J)
      (∀p∈Exterior,R.P p=0∧R.Z p=0∧R.s p=0)∧
      ∃c:ℝ,∀p∈closedOrbitRect2,R.v p=c*(nativeRegularFields S Q).rho p:=by
  obtain ⟨G,P,hCR,hη,_,_,hD,hchoice⟩:=exists_nativeHarmonicGauge_selected S Q F t hrefl
    (Choice:=NativeGaugeBoundaryChoice S Q)
    (fun D0 Dπ hs0 hsπ=>exists_nativeGaugeBoundaryChoice_shift S Q hidx hs0 hsπ) hEq hAxis hArea
  let L:=F.regularVariation t
  let M:=regularGaugeVariation S.μ (nativeRegularFields S Q) G P Q.J
  let R:=L.add M
  have ext:GaugeCR S.μ G Exterior:=fun p hp=>hCR p ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
  have RE:∀p∈Exterior,EquationsAt S.μ (R.fields (actualTargetBackground S Q)) p:=by
    intro p hp
    apply covariantEquations_add S.μ (actualTargetBackground S Q) L M (isOpen_Ioo.prod isOpen_Ioo)
      (nativeRegularFields S Q).rho_smooth.contDiffOn (nativeRegularFields S Q).logAxial_smoothOn
      Q.smooth.contDiffOn hp (hEq p hp)
    exact nativeGaugeVariation_equations S Q G P ext hp
  have Ax:∀x∈Icc (0:ℝ) Real.pi,∀y,y=0∨y=Real.pi→R.s (x,y)=2*R.P (x,y):=by
    intro x hx y hy
    change L.s (x,y)+M.s (x,y)=2*(L.P (x,y)+M.P (x,y))
    have H:=nativeGauge_axis_preserves S Q G P hCR hx hy
    have HL:=hAxis x hx y hy
    change L.s (x,y)=2*L.P (x,y) at HL
    linarith [H,HL]
  have H0:=nativeGauge_trace S Q F G P hbase hrefl hCR (Or.inl rfl) (hD 0 (Or.inl rfl))
  have Hπ:=nativeGauge_trace S Q F G P hbase hrefl hCR (Or.inr rfl) (hD Real.pi (Or.inr rfl))
  have hJ:=hchoice.1
  have HV:=nativeGauge_target_vanish S Q R H0 Hπ Ax RE hJ
  have hZ:∀p∈Exterior,R.Z p=0:=fun p hp=>(HV p hp).2.1
  have T0:=nativeGauge_twistNormal S Q F G P hbase hrefl hCR (Or.inl rfl) hZ
  have Tπ:=nativeGauge_twistNormal S Q F G P hbase hrefl hCR (Or.inr rfl) hZ
  obtain ⟨V,D0,Dπ,Vr⟩:=nativeGauge_kernel_of_choice S Q R H0 Hπ T0 Tπ hy0 hyπ Ax RE hchoice
  refine ⟨G,P,hCR,hη,?_,V,Vr⟩
  intro y hy
  have A:=D0 y hy
  have B:=Dπ y hy
  simp [gaugeHorizonDisplacement,JointRegularFamily.movingShift] at A B
  constructor
  · exact A
  · unfold JointRegularFamily.movingShift
    linarith

theorem nativeHarmonicGauge_kernel (S:Space)(Q:GlobalTwist S)(F:JointRegularFamily){t:ℝ}
    (hbase:F.AtNative S Q t)(hrefl:F.ReflectedFamily)(hn:¬IsModel S)(hidx:HorizonIndexAtMostOne S)
    (hy0:∀y∈Ioo (0:ℝ) Real.pi,d S.μ 1 Q.Y (0,y)≠0)
    (hyπ:∀y∈Ioo (0:ℝ) Real.pi,d S.μ 1 Q.Y (Real.pi,y)≠0)
    (hEq:∀p∈Exterior,EquationsAt S.μ ((F.regularVariation t).fields (actualTargetBackground S Q)) p)
    (hAxis:∀x∈Icc (0:ℝ) Real.pi,∀y,y=0∨y=Real.pi→
      (F.regularVariation t).s (x,y)=2*(F.regularVariation t).P (x,y))
    (hArea:horizonAreaDifferential S (F.regularVariation t) 0=0):
    ∃G:ConformalGauge,∃P:PolarGaugeFactor G,
      GaugeCR S.μ G closedOrbitRect2 ∧
      (∀x,G.η (x,0)=0∧G.η (x,Real.pi)=0) ∧
      (∀y∈Icc (0:ℝ) Real.pi,G.u (0,y)=0∧G.u (Real.pi,y)= -F.movingShift S.μ t Real.pi) ∧
      let R:=(F.regularVariation t).add (regularGaugeVariation S.μ (nativeRegularFields S Q) G P Q.J)
      (∀p∈Exterior,R.P p=0∧R.Z p=0∧R.s p=0)∧
      ∃c:ℝ,∀p∈closedOrbitRect2,R.v p=c*(nativeRegularFields S Q).rho p:=by
  by_cases hm:IsModel S
  · exact (hn hm).elim
  · exact nativeHarmonicGauge_kernel_all S Q F hbase hrefl hidx hy0 hyπ hEq hAxis hArea

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
