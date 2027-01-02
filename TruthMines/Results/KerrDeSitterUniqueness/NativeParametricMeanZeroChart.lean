/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeParametricReflectedHolder
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMeanZeroHolderChart
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderRegularResidual
import Mathlib.Tactic

/-! The continuous mean-zero operation on genuine periodic Holder
fields. A jointly smooth reflected four-field family is promoted to
the actual normalized chart whenever its literal native values
match up to precisely one constant time-gauge shift. No model
realization or model-locus exhaustion is imposed by this chapter. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

namespace TruthMines.Results.KerrDeSitterUniqueness.TimeScale

local notation "X" => EvenPeriodic2 5 (1/2:ℝ≥0)

/-- The literal normalization of the first logarithmic profile, with
all three other actual fields unchanged. -/
def normalizeRawHolderFields (u:Fin 4→X):Fin 4→X:=
  ![u 0-evenConst (rectangleIntegralCLM (u 0)/Real.pi^2),u 1,u 2,u 3]

set_option backward.isDefEq.respectTransparency true in
theorem normalizeRawHolderFields_continuous:Continuous normalizeRawHolderFields:=by
  have h(i:Fin 4):Continuous (fun u:Fin 4→X=>u i):=continuous_apply i
  have hc:Continuous (evenConst (m:=5) (α:=(1/2:ℝ≥0))):=
    (evenConst_smooth (m:=5) (α:=(1/2:ℝ≥0))).continuous
  have hm:Continuous (fun u:Fin 4→X=>rectangleIntegralCLM (u 0)/Real.pi^2):=
    ((rectangleIntegralCLM (m:=5) (α:=(1/2:ℝ≥0))).continuous.comp (h 0)).div_const _
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun u:Fin 4→X=>u 0-evenConst (rectangleIntegralCLM (u 0)/Real.pi^2))
    exact (h 0).sub (hc.comp hm)
  · exact h 1
  · exact h 2
  · exact h 3

/-- The literal shift in the unnormalized scalar log density is
cancelled by the actual gauge of the frozen Space. -/
theorem normalizeRawHolderFields_eq_actual (S:Space)(T:GlobalTwist S)
    (u:Fin 4→X)(b k:ℝ)(hk:k=S.μ⁻¹)
    (hr:∀p:OrbitPlane,regularRhoLog S p=u 0 p+b)
    (ha:∀p:OrbitPlane,u 1 p=regularLogV S p)
    (hs:∀p:OrbitPlane,u 2 p=S.a p)
    (hw:∀p:OrbitPlane,u 3 p=(nativeRegularFields S T).W p):
    (normalizeRawHolderFields u,k)=meanZeroHolderChart S T:=by
  have H:(∫p in closedOrbitRect2,regularRhoLog S p)=rectangleIntegralCLM (u 0)+b*Real.pi^2:=by
    have K:IsCompact closedOrbitRect2:=isCompact_Icc.prod isCompact_Icc
    have hU:IntegrableOn (u 0:OrbitPlane→ℝ) closedOrbitRect2 volume:=
      (u 0).contDiff.continuous.continuousOn.integrableOn_compact K
    have hb:IntegrableOn (fun _:OrbitPlane=>b) closedOrbitRect2 volume:=
      continuous_const.continuousOn.integrableOn_compact K
    rw [show regularRhoLog S=fun p=>u 0 p+b from funext hr,integral_add hU hb,
      Transition.rectangleIntegral_const,rectangleIntegralCLM_apply]
    ring
  have hM:Real.log (meanZeroScale S)=-(rectangleIntegralCLM (u 0)+b*Real.pi^2)/Real.pi^2:=by
    unfold meanZeroScale
    rw [Real.log_exp,H]
  apply Prod.ext
  · funext i
    apply EvenPeriodic2.ext
    intro p
    obtain ⟨h0,h1,h2,h3⟩:=meanZeroHolderChart_values S T p
    fin_cases i
    · change (u 0-evenConst (rectangleIntegralCLM (u 0)/Real.pi^2):X) p=(meanZeroHolderChart S T).1 0 p
      rw [EvenPeriodic2.sub_apply,evenConst_apply,h0,hM,hr]
      field_simp [Real.pi_ne_zero]; ring
    · exact (ha p).trans h1.symm
    · exact (hs p).trans h2.symm
    · exact (hw p).trans h3.symm
  · exact hk

/-- A genuine reflected jointly smooth raw family and a continuous
inverse modulus give a continuous normalized chart, with a
pointwise identification theorem for every actually matching
physical spacetime. The constant shift may depend on the parameter
and need not itself extend continuously through a confluent point. -/
theorem exists_parametricMeanZeroChart {I:Set ℝ}(hI:IsOpen I)
    (F:Fin 4→ℝ×OrbitPlane→ℝ)(k:ℝ→ℝ)
    (hF:∀i,ContDiffOn ℝ ∞ (F i) (I×ˢuniv))
    (he:∀i t,t∈I→IsReflectedEven2D (fun p=>F i (t,p)))
    (hk:ContinuousOn k I):
    ∃Φ:ℝ→MeanZeroHolderSpace,ContinuousOn Φ I∧
      (∀t∈I,(Φ t).2=k t)∧
      ∀t∈I,∀(S:Space)(T:GlobalTwist S)(b:ℝ),
        k t=S.μ⁻¹→
        (∀p:OrbitPlane,regularRhoLog S p=F 0 (t,p)+b)→
        (∀p:OrbitPlane,F 1 (t,p)=regularLogV S p)→
        (∀p:OrbitPlane,F 2 (t,p)=S.a p)→
        (∀p:OrbitPlane,F 3 (t,p)=(nativeRegularFields S T).W p)→
        Φ t=meanZeroHolderChart S T:=by
  have H(i:Fin 4):∃U:ℝ→X,ContinuousOn U I∧∀t∈I,∀p:OrbitPlane,U t p=F i (t,p):=
    exists_parametricReflectedHolder_continuous 5 (α:=(1/2:ℝ≥0)) (by norm_num)
      hI (F i) (hF i) (he i)
  choose U hU hval using H
  let V:=fun t:ℝ=>fun i:Fin 4=>U i t
  have hV:ContinuousOn V I:=continuousOn_pi.mpr hU
  let Φ:=fun t:ℝ=>(normalizeRawHolderFields (V t),k t)
  refine ⟨Φ,(normalizeRawHolderFields_continuous.comp_continuousOn hV).prodMk hk,
    fun _ _=>rfl,?_⟩
  intro t ht S T b hK hR hA hS hW
  apply normalizeRawHolderFields_eq_actual S T (V t) b (k t) hK
  · intro p
    change regularRhoLog S p=U 0 t p+b
    rw [hval 0 t ht]
    exact hR p
  · intro p
    change U 1 t p=regularLogV S p
    rw [hval 1 t ht]
    exact hA p
  · intro p
    change U 2 t p=S.a p
    rw [hval 2 t ht]
    exact hS p
  · intro p
    change U 3 t p=(nativeRegularFields S T).W p
    rw [hval 3 t ht]
    exact hW p

end TruthMines.Results.KerrDeSitterUniqueness.TimeScale
end
