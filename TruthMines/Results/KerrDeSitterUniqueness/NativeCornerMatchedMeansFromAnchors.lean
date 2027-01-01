/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerReferenceShift
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRegularEnergy
import Mathlib.Tactic

/-! # The actual matched reference means from the raw edge anchors

Both true raw edge potentials have their three-halves moment
around the same Whitney reference mean. Restriction to the actual
compact reference disk gives the needed ordinary L1 moments,
and the already bounded axis source supplies the genuine Q mass.
The two orbit means and the conformal mean then match half the
same logarithmic density normalization.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem abs_le_one_add_threeHalves (x:ℝ):|x|≤1+|x|^(3/2:ℝ):=by
  by_cases h:|x|≤1
  · exact h.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
  · have H:|x|≤|x|^(3/2:ℝ):=by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (le_of_not_ge h) (show (1:ℝ)≤3/2 by norm_num)
    linarith

theorem nativeCornerReferenceL1_of_anchor (t m N:ℝ)(f:OrbitPlane → ℝ){K:Set E₂}
    (hsub:nativeCornerRelativeReferenceDisk⊆K)
    (hs:ContinuousOn (cornerNormalizedPull 1 t f) nativeCornerRelativeReferenceDisk)
    (hi:IntegrableOn (fun z=>|cornerNormalizedPull 1 t f z-m|^(3/2:ℝ)) K)
    (hB:(∫z in K,|cornerNormalizedPull 1 t f z-m|^(3/2:ℝ))≤N):
    (∫p in nativeCornerReferenceDisk t,|f p-m|)≤Real.pi*(Real.pi/512)^2+N:=by
  let D:=nativeCornerRelativeReferenceDisk
  let u:=cornerNormalizedPull 1 t f
  have hD:IsCompact D:=isCompact_closedBall _ _
  have hiD:IntegrableOn (fun z=>|u z-m|) D:=
    ((hs.sub continuousOn_const).abs).integrableOn_compact hD
  have hP:IntegrableOn (fun z=>|u z-m|^(3/2:ℝ)) D:=hi.mono_set hsub
  have hI:IntegrableOn (fun _:E₂=>(1:ℝ)) D:=integrableOn_const hD.measure_ne_top
  have hL:(∫z in D,|u z-m|)≤volume.real D+N:=by
    calc
      (∫z in D,|u z-m|)≤∫z in D,1+|u z-m|^(3/2:ℝ):=
        setIntegral_mono_on hiD (hI.add hP) hD.measurableSet (fun z _=>abs_le_one_add_threeHalves (u z-m))
      _=volume.real D+(∫z in D,|u z-m|^(3/2:ℝ)):=by rw [integral_add hI hP,integral_const,smul_eq_mul,mul_one];simp [measureReal_def]
      _≤volume.real D+N:=add_le_add_right
        ((setIntegral_mono_set hi (Eventually.of_forall fun _=>Real.rpow_nonneg (abs_nonneg _) _) hsub.eventuallySubset).trans hB) _
  have E: (fun z=>|u z-m|)=cornerNormalizedPull 1 t (fun p=>|f p-m|):=by
    funext z
    simp only [u,cornerNormalizedPull,div_one]
  rw [E,nativeCornerReferenceDisk_integral_shift,nativeCornerReferenceDisk_volume_shift t,nativeCornerReferenceDisk_volume t] at hL
  exact hL

theorem nativeCorner_matched_reference_means {Λ B N Mmax:ℝ}
    (hΛ:0<Λ)(hB:0≤B)(hN:0≤N)(hMmax:0≤Mmax):
    ∃C≥0,∀(S:Space)(T:GlobalTwist S)(left north:Bool){r0 δ d t:ℝ},
      S.Λ=Λ → 0<r0 → r0≤S.μ*Real.pi/2 → r0≤Real.pi/2 → r0≤δ → 0<δ → δ<Real.pi → 0<d → 
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) → 
      nativePolarNormalization S T r0 δ B d≤Mmax → 1≤t → 
      let m:=nativeCornerRetainedReference S T left north r0 t
      let W:=cornerNormalizedPull 1 t (logCornerW S T left north r0 (axisSquareEta B))
      let w:=cornerNormalizedPull 1 t (logCornerw S T left north r0)
      let K0:=cornerPackedRect (-1) 1 0 (Real.pi/3)
      let K1:=cornerPackedRect (-1) 1 (Real.pi/10) (Real.pi/2)
      IntegrableOn (fun z=>|W z-m|^(3/2:ℝ)) K0 →  (∫z in K0,|W z-m|^(3/2:ℝ))≤N → 
      IntegrableOn (fun z=>|w z-m|^(3/2:ℝ)) K1 →  (∫z in K1,|w z-m|^(3/2:ℝ))≤N → 
      let D:=nativeCornerRelativeReferenceDisk
      let s:=cornerNormalizedPull 1 t (logCornerSigma S left north r0)
      let a:=cornerNormalizedPull 1 t (logCornerA S left north r0)
      let p:=cornerNormalizedPull 1 t (logCornerP S T left north r0)
      |(∫z in D,s z)/volume.real D-m/2|≤C∧
      |(∫z in D,a z)/volume.real D-m/2|≤C∧
      |(∫z in D,p z)/volume.real D-m/2|≤C∧ Real.exp m≤C:=by
  let v0:=Real.pi*(Real.pi/512)^2
  let Amax:=v0+N
  let E:ℝ:=(10/axisSquareEta B)*(3*Mmax)
  have hv0:0<v0:=by dsimp [v0];positivity
  have hE:0≤E:=mul_nonneg (div_nonneg (by norm_num) (axisSquareEta_pos B).le) (by positivity)
  obtain ⟨C,hC,HC⟩:=logCorner_reference_mean_matching hΛ hB
    (show 0≤Amax by dsimp [Amax];positivity) hE hv0
  refine ⟨C,hC,?_⟩
  intro S T left north r0 δ d t hS hr hrx hry hrδ hδ hδπ hd hb hMmax' ht
  dsimp only
  intro hiW hBW hiw hBw
  let D:=nativeCornerRelativeReferenceDisk
  let m:=nativeCornerRetainedReference S T left north r0 t
  let A:=nativeCornerReferenceDisk t
  let W:=logCornerW S T left north r0 (axisSquareEta B)
  let w:=logCornerw S T left north r0
  let Q:=logCornerQ S left north r0
  let K0:=cornerPackedRect (-1) 1 0 (Real.pi/3)
  let K1:=cornerPackedRect (-1) 1 (Real.pi/10) (Real.pi/2)
  have hX:r0<S.μ*Real.pi:=by nlinarith [mul_pos S.μ_pos Real.pi_pos]
  have hY:r0<Real.pi:=by linarith [Real.pi_pos]
  have hball (upper:Bool):D⊆cornerPackedRect (-1) 1 (cornerAnchorLower upper)
      (cornerAnchorLower upper+cornerAnchorWidth upper):=by
    have H:=closure_minimal (cornerAnchor_reference_disk_subset upper
      (show (-1:ℝ)≤ -(Real.pi/512) by linarith [Real.pi_lt_four])
      (show Real.pi/512≤(1:ℝ) by linarith [Real.pi_lt_four]))
      (cornerPackedRect_compact _ _ _ _).isClosed
    rw [closure_ball (microscopicEuclidean (0,Real.pi/8)) (by positivity : Real.pi/512≠0)] at H
    exact H
  have hD0:D⊆K0:=by
    simpa [K0,cornerAnchorLower,cornerAnchorWidth] using hball false
  have hD1:D⊆K1:=by
    have e:cornerAnchorLower true+cornerAnchorWidth true=Real.pi/2:=by
      simp [cornerAnchorLower,cornerAnchorWidth]
    have H:=hball true
    rw [e] at H
    simpa only [K1,cornerAnchorLower,ite_true] using H
  have hDs(z:E₂)(hz:z∈D):cornerShiftEquiv t z∈A:=by
    change z∈nativeCornerRelativeReferenceDisk at hz
    rw [←nativeCornerReferenceDisk_shift_preimage t] at hz
    exact hz
  have hsW:ContinuousOn (cornerNormalizedPull 1 t W) D:=by
    intro z hz
    have h:=nativeCornerReferenceDisk_subset t (hDs z hz)
    exact (cornerNormalizedPull_smoothAt _ _ (logCornerW_reflected_smoothAt S T left north hr hX hY _
      (by linarith [h.1.1]) ⟨by linarith [h.2.1,Real.pi_pos],by linarith [h.2.2,Real.pi_pos]⟩)).continuousAt.continuousWithinAt
  have hsw:ContinuousOn (cornerNormalizedPull 1 t w) D:=by
    intro z hz
    have h:=nativeCornerReferenceDisk_subset t (hDs z hz)
    exact (cornerNormalizedPull_smoothAt _ _ (logCornerw_reflected_smoothAt S T left north hr hX hY
      (by linarith [h.1.1]) ⟨by linarith [h.2.1,Real.pi_pos],by linarith [h.2.2,Real.pi_pos]⟩)).continuousAt.continuousWithinAt
  have hWmass:=nativeCornerReferenceL1_of_anchor t m N W hD0 hsW hiW hBW
  have hwmass:=nativeCornerReferenceL1_of_anchor t m N w hD1 hsw hiw hBw
  have hphys(z:OrbitPlane)(hz:z∈A):logCornerMap S.μ left north r0 z∈Exterior∧
      |logCornerB S T left north r0 z|≤B:=by
    have h:=nativeCornerReferenceDisk_subset t hz
    have h0:0≤z.1:=by linarith [h.1.1]
    have hθ:z.2∈Ioo 0 (Real.pi/2):=⟨by linarith [h.2.1,Real.pi_pos],by linarith [h.2.2,Real.pi_pos]⟩
    refine ⟨nativeCornerReferenceDisk_interior S left north hr hrx hry ht hz,?_⟩
    apply hb north
    have hc:=logCornerMap_mem_collar S left north hr hX hY h0 hθ
    cases north
    · change _∈Icc 0 Real.pi×ˢ Icc (Real.pi-r0) Real.pi at hc
      change _∈Icc 0 Real.pi×ˢ Icc (Real.pi-δ) Real.pi
      exact ⟨hc.1,by linarith [hc.2.1],hc.2.2⟩
    · change _∈Icc 0 Real.pi×ˢ Icc 0 r0 at hc
      change _∈Icc 0 Real.pi×ˢ Icc 0 δ
      exact ⟨hc.1,hc.2.1,hc.2.2.trans hrδ⟩
  have hvol:v0≤volume.real A:=by rw [nativeCornerReferenceDisk_volume]
  obtain ⟨⟨iQ,iA,hQA⟩,_⟩:=logCorner_regular_patch_energy_bound S T left north hr hrx hry hrδ
    hδ hδπ hB hd hb hMmax' (a:=t-1) (b:=t+1) (by linarith) (by linarith)
  let I:=Icc (t-1) (t+1)×ˢ Icc 0 (Real.pi/3)
  have hAI:A⊆I:=fun z hz=>⟨(nativeCornerReferenceDisk_subset t hz).1,
    (by positivity:0≤Real.pi/10).trans (nativeCornerReferenceDisk_subset t hz).2.1,
    (nativeCornerReferenceDisk_subset t hz).2.2⟩
  have nQ:∀ᵐ z ∂volume.restrict I,0≤Q z:=Eventually.of_forall fun z=>
    mul_nonneg (mul_nonneg (by norm_num) S.Λ_pos.le) (Real.exp_pos _).le
  have hA0:0≤(∫z in I,conformalDot 1 (logCornerA S left north r0) (logCornerA S left north r0) z):=by
    apply integral_nonneg
    intro z
    exact conformalGradientEnergy_nonneg 1 _ z
  have hQI:(∫z in I,Q z)≤E:=by
    change (∫z in I,Q z)+(∫z in I,conformalDot 1 (logCornerA S left north r0) (logCornerA S left north r0) z)≤_ at hQA
    have he:t+1-(t-1)=2:=by ring
    have hc:((⌈(2:ℝ)⌉₊:ℝ)+1)=3:=by norm_num
    rw [he,hc] at hQA
    dsimp [E]
    linarith
  have hQmass:(∫z in A,Q z)≤E:=(setIntegral_mono_set iQ nQ hAI.eventuallySubset).trans hQI
  have hm:m=NativeStrip.referenceMean A (fun z=>Real.log (logCornerR S T left north r0 z)):=
    nativeCornerRetainedReference_eq_referenceMean S T left north r0 t
  have hWmass':(∫z in A,|logCornerW S T left north r0 (axisSquareEta B) z-
      NativeStrip.referenceMean A (fun z=>Real.log (logCornerR S T left north r0 z))|)≤Amax:=by
    rw [←hm]
    exact hWmass
  have hwmass':(∫z in A,|logCornerw S T left north r0 z-
      NativeStrip.referenceMean A (fun z=>Real.log (logCornerR S T left north r0 z))|)≤Amax:=by
    rw [←hm]
    exact hwmass
  obtain ⟨hSigma,hA,hP,hScale⟩:=HC S T hS left north r0 hr A (nativeCornerReferenceDisk_compact t) hvol
    hphys hWmass' hwmass' hQmass
  rw [←hm] at hSigma hA hP hScale
  rw [show A=nativeCornerReferenceDisk t from rfl,nativeCornerReferenceDisk_mean_shift] at hSigma hA hP
  exact ⟨hSigma,hA,hP,hScale⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
