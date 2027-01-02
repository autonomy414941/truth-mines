/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedCoercivity
public import TruthMines.Results.KerrDeSitterUniqueness.NativePolarNormalizationUpper
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedCoercivity
import Mathlib.Tactic

/-! # Uniform raw regular-field Dirichlet bounds on corner rectangles

The original H and G source masses bound the actual regular
orbit gradients on their corresponding edge patches. No
amplitude normalization is needed for these energy inequalities.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem logCorner_regular_patch_energy_bound (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0 δ B d Mmax a b:ℝ}(hr:0<r0)(hrx:r0≤S.μ*Real.pi/2)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)
    (hb:∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)
    (hMmax:nativePolarNormalization S T r0 δ B d≤Mmax)(ha:0≤a)(hab:a≤b):
    let I:=Icc a b×ˢ Icc 0 (Real.pi/3)
    let J:=Icc a b×ˢ Icc (Real.pi/6) (Real.pi/2)
    let Q:=logCornerQ S left north r0
    let A:=logCornerA S left north r0
    let P:=logCornerP S T left north r0
    let N:ℝ:=((⌈b-a⌉₊:ℝ)+1)*Mmax
    (IntegrableOn Q I∧IntegrableOn (fun z=>conformalDot 1 A A z) I∧
      (∫z in I,Q z)+(∫z in I,conformalDot 1 A A z)≤(10/axisSquareEta B)*N)∧
    (IntegrableOn Q J∧IntegrableOn (fun z=>conformalDot 1 P P z) J∧
      (∫z in J,Q z)+(∫z in J,conformalDot 1 P P z)≤2*N):=by
  dsimp only
  let I:=Icc a b×ˢ Icc 0 (Real.pi/3)
  let J:=Icc a b×ˢ Icc (Real.pi/6) (Real.pi/2)
  let Q:=logCornerQ S left north r0
  let A:=logCornerA S left north r0
  let P:=logCornerP S T left north r0
  let H:=fun z=>-conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B)) z
  let G:=fun z=>-conformalLaplacian 1 (logCornerw S T left north r0) z
  let M:=nativePolarNormalization S T r0 δ B d
  let K:ℝ:=(⌈b-a⌉₊:ℝ)+1
  let N:=K*Mmax
  have hM:0<M:=(by norm_num : (0:ℝ)<1).trans_le (nativePolarNormalization_pos S T r0 δ B d)
  have hK:0≤K:=by dsimp [K];positivity
  have hX:r0<S.μ*Real.pi:=by nlinarith [mul_pos S.μ_pos Real.pi_pos]
  have hY:r0<Real.pi:=by linarith [Real.pi_pos]
  have hB':∀p∈relativeAxisCollar north r0,|nativeAxisNormalizedTwist S T north p|≤B:=by
    intro p hp
    apply hb north p
    cases north
    · change p∈Icc 0 Real.pi×ˢ Icc (Real.pi-r0) Real.pi at hp
      change p∈Icc 0 Real.pi×ˢ Icc (Real.pi-δ) Real.pi
      exact ⟨hp.1,by linarith [hp.2.1],hp.2.2⟩
    · change p∈Icc 0 Real.pi×ˢ Icc 0 r0 at hp
      change p∈Icc 0 Real.pi×ˢ Icc 0 δ
      exact ⟨hp.1,hp.2.1,hp.2.2.trans hrδ⟩
  obtain ⟨_,⟨iH,nH,hH⟩,⟨iG,nG,hG⟩⟩:=nativeLogCorner_normalized_window_bounds S T left north
    hr hrx hry hrδ hδ hδπ hB hd hb ha hab
  have bH:(∫z in I,H z)≤N:=
    ((div_le_iff₀ hM).mp hH).trans (mul_le_mul_of_nonneg_left hMmax hK)
  have bG:(∫z in J,G z)≤N:=
    ((div_le_iff₀ hM).mp hG).trans (mul_le_mul_of_nonneg_left hMmax hK)
  have hI:IsCompact I:=isCompact_Icc.prod isCompact_Icc
  have hJ:IsCompact J:=isCompact_Icc.prod isCompact_Icc
  have hIA:∀z∈I,z.2∈Ioo (-(Real.pi/2)) (Real.pi/2):=fun z hz=>
    ⟨by linarith [hz.2.1,Real.pi_pos],by linarith [hz.2.2,Real.pi_pos]⟩
  have hJP:∀z∈J,z.2∈Ioo 0 Real.pi:=fun z hz=>
    ⟨by linarith [hz.2.1,Real.pi_pos],by linarith [hz.2.2,Real.pi_pos]⟩
  have hAs(z:OrbitPlane)(hz:z∈I):ContDiffAt ℝ ∞ A z:=
    logCornerA_reflected_smoothAt S T left north hr hX hY (ha.trans hz.1.1) (hIA z hz)
  have hPs(z:OrbitPlane)(hz:z∈J):ContDiffAt ℝ ∞ P z:=
    logCornerP_reflected_smoothAt S T left north hr hX hY (ha.trans hz.1.1) (hJP z hz)
  have hQc:Continuous Q:=(logCornerQ_reflected_smooth S left north hr).continuous
  have iQI:IntegrableOn Q I:=hQc.continuousOn.integrableOn_compact hI
  have iQJ:IntegrableOn Q J:=hQc.continuousOn.integrableOn_compact hJ
  have iA:IntegrableOn (fun z=>conformalDot 1 A A z) I:=
    (show ContinuousOn (fun z=>conformalDot 1 A A z) I from
      fun z hz=>(energy_continuousAt (hAs z hz)).continuousWithinAt).integrableOn_compact hI
  have iP:IntegrableOn (fun z=>conformalDot 1 P P z) J:=
    (show ContinuousOn (fun z=>conformalDot 1 P P z) J from
      fun z hz=>(energy_continuousAt (hPs z hz)).continuousWithinAt).integrableOn_compact hJ
  have hiI:MeasurableSet I:=hI.measurableSet
  have hiJ:MeasurableSet J:=hJ.measurableSet
  refine ⟨⟨iQI,iA,?_⟩,⟨iQJ,iP,?_⟩⟩
  · rw [←integral_add iQI iA]
    calc
      (∫z in I,Q z+conformalDot 1 A A z)≤∫z in I,(10/axisSquareEta B)*H z:=
        setIntegral_mono_on (iQI.add iA) (iH.const_mul _) hiI (fun z hz=>
          logCorner_axis_retained_energy S T left north hr hX hY hB hB'
            (ha.trans hz.1.1) (hIA z hz))
      _=(10/axisSquareEta B)*(∫z in I,H z):=by rw [integral_const_mul]
      _≤(10/axisSquareEta B)*N:=mul_le_mul_of_nonneg_left bH (div_nonneg (by norm_num) (axisSquareEta_pos B).le)
  · rw [←integral_add iQJ iP]
    calc
      (∫z in J,Q z+conformalDot 1 P P z)≤∫z in J,2*G z:=
        setIntegral_mono_on (iQJ.add iP) (iG.const_mul _) hiJ (fun z hz=>
          logCorner_horizon_retained_energy S T left north hr hX hY (ha.trans hz.1.1) (hJP z hz))
      _=2*(∫z in J,G z):=by rw [integral_const_mul]
      _≤2*N:=mul_le_mul_of_nonneg_left bG (by norm_num)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
