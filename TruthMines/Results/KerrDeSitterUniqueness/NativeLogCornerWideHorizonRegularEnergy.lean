/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRegularEnergy
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReflectedWindowBounds
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedCoercivity
import Mathlib.Tactic

/-! # Regular horizon energy on the actual reference-containing patch

The common Whitney reference lies below pi/6. The established
wider reflected horizon source bound reaches down to pi/12.
Consequently the genuine pi/10..pi/2 regular horizon patch, which
contains the same reference disk as the axis patch, has a uniform
raw Q and regular-gradient energy bound.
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

theorem logCorner_wideHorizon_regular_energy_bound {B:ℝ}(hB:0≤B):
    ∃C≥0,∀(S:Space)(T:GlobalTwist S)(left north:Bool){r0 δ d Mmax a b:ℝ},
      0<r0→ r0≤S.μ*Real.pi/2→ r0≤Real.pi/2→ r0≤δ→0<δ→δ<Real.pi→0<d→
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)→
      nativePolarNormalization S T r0 δ B d≤Mmax→1≤a→a≤b→
      let J:=Icc a b×ˢ Icc (Real.pi/10) (Real.pi/2)
      let Q:=logCornerQ S left north r0
      let P:=logCornerP S T left north r0
      IntegrableOn Q J∧IntegrableOn (fun z=>conformalDot 1 P P z) J∧
      (∫z in J,Q z)+(∫z in J,conformalDot 1 P P z)≤C*((⌈b-a⌉₊:ℝ)+1)*Mmax:=by
  obtain ⟨C,hC,HC⟩:=nativeLogCorner_wide_reflected_window_bounds hB
  refine ⟨4*C,by linarith,?_⟩
  intro S T left north r0 δ d Mmax a b hr hrx hry hrδ hδ hδπ hd hb hMmax ha hab
  dsimp only
  let J:=Icc a b×ˢ Icc (Real.pi/10) (Real.pi/2)
  let Q:=logCornerQ S left north r0
  let P:=logCornerP S T left north r0
  let G:=fun z=>-conformalLaplacian 1 (logCornerw S T left north r0) z
  let M:=nativePolarNormalization S T r0 δ B d
  let N:ℝ:=(⌈b-a⌉₊:ℝ)+1
  have hN:0≤N:=by dsimp [N];positivity
  have hM:0<M:=(show (0:ℝ)<1 by norm_num).trans_le (nativePolarNormalization_pos S T r0 δ B d)
  obtain ⟨_,hP⟩:=HC S T left north hr hrx hry hrδ hδ hδπ hd hb a b ha hab
  have hsub:J⊆nativeCornerHorizonWideRect a b:=by
    intro z hz
    exact ⟨hz.1,by linarith [hz.2.1,Real.pi_pos],by linarith [hz.2.2,Real.pi_pos]⟩
  have iG:IntegrableOn G J:=hP.sourceIntegrable.mono_set hsub
  have nG:0≤ᵐ[volume.restrict (nativeCornerHorizonWideRect a b)] G:=
    (ae_restrict_mem hP.meas).mono fun z hz=>hP.sourceNonneg z hz
  have bG:(∫z in J,G z)≤2*(C*N)*Mmax:=by
    calc
      (∫z in J,G z)≤∫z in nativeCornerHorizonWideRect a b,G z:=
        setIntegral_mono_set hP.sourceIntegrable nG hsub.eventuallySubset
      _≤2*(C*N)*M:=(div_le_iff₀ hM).mp hP.sourceMass
      _≤2*(C*N)*Mmax:=mul_le_mul_of_nonneg_left hMmax (by positivity)
  have hX:r0<S.μ*Real.pi:=by nlinarith [mul_pos S.μ_pos Real.pi_pos]
  have hY:r0<Real.pi:=by linarith [Real.pi_pos]
  have hJ:IsCompact J:=isCompact_Icc.prod isCompact_Icc
  have hJP:∀z∈J,z.2∈Ioo 0 Real.pi:=fun z hz=>
    ⟨by linarith [hz.2.1,Real.pi_pos],by linarith [hz.2.2,Real.pi_pos]⟩
  have hPs(z:OrbitPlane)(hz:z∈J):ContDiffAt ℝ ∞ P z:=
    logCornerP_reflected_smoothAt S T left north hr hX hY (by linarith [hz.1.1]) (hJP z hz)
  have iQ:IntegrableOn Q J:=(logCornerQ_reflected_smooth S left north hr).continuous.continuousOn.integrableOn_compact hJ
  have iP:IntegrableOn (fun z=>conformalDot 1 P P z) J:=
    (show ContinuousOn (fun z=>conformalDot 1 P P z) J from
      fun z hz=>(energy_continuousAt (hPs z hz)).continuousWithinAt).integrableOn_compact hJ
  refine ⟨iQ,iP,?_⟩
  rw [←integral_add iQ iP]
  calc
    (∫z in J,Q z+conformalDot 1 P P z)≤∫z in J,2*G z:=
      setIntegral_mono_on (iQ.add iP) (iG.const_mul _) hJ.measurableSet (fun z hz=>
        logCorner_horizon_retained_energy S T left north hr hX hY (by linarith [hz.1.1]) (hJP z hz))
    _=2*(∫z in J,G z):=by rw [integral_const_mul]
    _≤2*(2*(C*N)*Mmax):=mul_le_mul_of_nonneg_left bG (by norm_num)
    _=4*C*N*Mmax:=by ring

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
