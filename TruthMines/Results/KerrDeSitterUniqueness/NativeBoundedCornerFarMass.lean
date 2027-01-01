/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBoundedCornerAwayAxisH
public import TruthMines.Results.KerrDeSitterUniqueness.NativeBoundedCornerAwayAxisRemainder
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerNormalizedWindows
import Mathlib.Tactic

/-! # True far-wedge mass on bounded logarithmic corner windows

The existing pointwise uniform bounds for the genuine gradient
and two signed sources control their ordinary integrals on the
three actual product rectangles away from the angular axis.
For selected time in a fixed bounded interval the entire unit
window lies in the pointwise range extended by one.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem far_unit_rect_integral_bound {t l u K:ℝ}(hlu:l≤u)
    {f:OrbitPlane→ℝ}(hi:IntegrableOn f (Icc t (t+1)×ˢ Icc l u) volume)
    (hp:∀p∈Icc t (t+1)×ˢ Icc l u,f p≤K):
    (∫p in Icc t (t+1)×ˢ Icc l u,f p)≤K*(u-l):=by
  let E:Set OrbitPlane:=Icc t (t+1)×ˢ Icc l u
  have hE:IsCompact E:=isCompact_Icc.prod isCompact_Icc
  have hI:IntegrableOn (fun _:OrbitPlane=>K) E volume:=
    continuous_const.continuousOn.integrableOn_compact hE
  have hvol:(volume:Measure OrbitPlane).real E=u-l:=by
    dsimp [E]
    rw [Measure.volume_eq_prod ℝ ℝ,measureReal_prod_prod,Real.volume_real_Icc_of_le (by linarith:t≤t+1),
      Real.volume_real_Icc_of_le hlu]
    ring
  calc
    _≤∫p in E,K:=setIntegral_mono_on hi hI hE.measurableSet hp
    _=_:=by
      rw [integral_const,smul_eq_mul,
        show (volume.restrict E).real univ=volume.real E by simp [measureReal_def],hvol,mul_comm]

/-- In the fixed class, the entire genuine far portions of the three
unit-window energies have a uniform unnormalized sum bound for
every selected time in a bounded nonnegative range. The omitted
near-axis portions are not estimated here. -/
theorem fixedSpin_boundedCorner_far_mass_bound {Λ J A r0 δ B d L:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/3)(hrδ:r0≤δ)
    (hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hL:0≤L):
    ∃ C≥0,∀ (S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A → S.horizonAreaRight≤A → r0≤S.μ*Real.pi/2 →
      ∀left north:Bool,(∀north p,p∈relativeAxisCollar north δ→
        |nativeAxisNormalizedTwist S T north p|≤B)→
      ∀t∈Icc 0 L,
      let F:=fun p=>Real.sqrt (conformalDot 1 (logCornerSigma S left north r0) (logCornerSigma S left north r0) p)
      let H:=fun p=> -conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B)) p
      let G:=fun p=> -conformalLaplacian 1 (logCornerw S T left north r0) p
      let Kf:=Icc t (t+1)×ˢ Icc (Real.pi/12) (Real.pi/2)
      let Kh:=Icc t (t+1)×ˢ Icc (Real.pi/12) (Real.pi/3)
      let Kg:=Icc t (t+1)×ˢ Icc (Real.pi/6) (Real.pi/2)
      IntegrableOn F Kf volume∧IntegrableOn H Kh volume∧IntegrableOn G Kg volume∧
      (0≤ᵐ[volume.restrict Kf] F)∧(0≤ᵐ[volume.restrict Kh] H)∧(0≤ᵐ[volume.restrict Kg] G)∧
      (∫p in Kf,F p)+(∫p in Kh,H p)+(∫p in Kg,G p)≤C:=by
  obtain ⟨K,hK,HK⟩:=fixedSpin_boundedCorner_awayAxis_qSigma_bounds (A:=A) (L:=L+1)
    hΛ hJ hr hry (by linarith)
  obtain ⟨N,hN,HN⟩:=fixedSpin_boundedCorner_awayAxis_H_bounds (A:=A) (L:=L+1)
    hΛ hJ hr hry hrδ hδ hδπ hB (by linarith)
  let C:ℝ:=(2*K+N)*(Real.pi/2)
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro S T hS hT hLe hRi hrx left north hb t ht
  let F:OrbitPlane→ℝ:=fun p=>Real.sqrt (conformalDot 1 (logCornerSigma S left north r0) (logCornerSigma S left north r0) p)
  let H:OrbitPlane→ℝ:=fun p=> -conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B)) p
  let G:OrbitPlane→ℝ:=fun p=> -conformalLaplacian 1 (logCornerw S T left north r0) p
  let Kf:=Icc t (t+1)×ˢ Icc (Real.pi/12) (Real.pi/2)
  let Kh:=Icc t (t+1)×ˢ Icc (Real.pi/12) (Real.pi/3)
  let Kg:=Icc t (t+1)×ˢ Icc (Real.pi/6) (Real.pi/2)
  obtain ⟨⟨iF,nF,_⟩,⟨iH,nH,_⟩,⟨iG,nG,_⟩⟩:=nativeLogCorner_normalized_window_bounds
    S T left north hr hrx (by linarith [Real.pi_pos]) hrδ hδ hδπ hB hd hb ht.1 (by linarith:t≤t+1)
  have hsubF:Kf⊆Icc t (t+1)×ˢ Icc 0 (Real.pi/2):=fun p hp=>
    ⟨hp.1,(by positivity:0≤Real.pi/12).trans hp.2.1,hp.2.2⟩
  have hsubH:Kh⊆Icc t (t+1)×ˢ Icc 0 (Real.pi/3):=fun p hp=>
    ⟨hp.1,(by positivity:0≤Real.pi/12).trans hp.2.1,hp.2.2⟩
  have iF':IntegrableOn F Kf volume:=iF.mono_set hsubF
  have iH':IntegrableOn H Kh volume:=iH.mono_set hsubH
  have iG':IntegrableOn G Kg volume:=iG
  have nF':0≤ᵐ[volume.restrict Kf] F:=ae_restrict_of_ae_restrict_of_subset hsubF nF
  have nH':0≤ᵐ[volume.restrict Kh] H:=ae_restrict_of_ae_restrict_of_subset hsubH nH
  have nG':0≤ᵐ[volume.restrict Kg] G:=nG
  have hQpt(p:OrbitPlane)(hx:p.1∈Icc 0 (L+1))(hy:p.2∈Icc (Real.pi/12) (Real.pi/2)):
      G p≤K∧F p≤K:=by
    let z:=microscopicEuclidean p
    have J:=HK S T hS hT hLe hRi hrx left north z hx hy
    have hG:=J.2.1
    have hF:=J.2.2
    rw [logCornerAxisGradient_native S left north hr,microscopicEuclidean_plane] at hF
    change F p≤K at hF
    change -conformalLaplacian 1 (logCornerw S T left north r0) (euclideanPlane z)≤K at hG
    rw [show euclideanPlane z=p from microscopicEuclidean_plane p] at hG
    exact ⟨hG,hF⟩
  have hHpt(p:OrbitPlane)(hx:p.1∈Icc 0 (L+1))(hy:p.2∈Icc (Real.pi/12) (Real.pi/3)):
      H p≤N:=by
    let z:=microscopicEuclidean p
    have J:logCornerAxisSquareDensity S T left north r0 B z≤N:=
      (HN S T hS hT hLe hRi hrx left north (hb north) z hx hy).2
    change -conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B)) (euclideanPlane z)≤N at J
    rw [show euclideanPlane z=p from microscopicEuclidean_plane p] at J
    exact J
  have htime {p:OrbitPlane}(hp:p.1∈Icc t (t+1)):p.1∈Icc 0 (L+1):=
    ⟨ht.1.trans hp.1,by linarith [ht.2,hp.2]⟩
  have hFbound:(∫p in Kf,F p)≤K*(Real.pi/2-Real.pi/12):=
    far_unit_rect_integral_bound (by linarith [Real.pi_pos]) iF'
      (fun p hp=>(hQpt p (htime hp.1) hp.2).2)
  have hHbound:(∫p in Kh,H p)≤N*(Real.pi/3-Real.pi/12):=
    far_unit_rect_integral_bound (by linarith [Real.pi_pos]) iH'
      (fun p hp=>hHpt p (htime hp.1) hp.2)
  have hGbound:(∫p in Kg,G p)≤K*(Real.pi/2-Real.pi/6):=
    far_unit_rect_integral_bound (by linarith [Real.pi_pos]) iG'
      (fun p hp=>(hQpt p (htime hp.1) ⟨by linarith [hp.2.1,Real.pi_pos],hp.2.2⟩).1)
  refine ⟨iF',iH',iG',nF',nH',nG',?_⟩
  change (∫p in Kf,F p)+(∫p in Kh,H p)+(∫p in Kg,G p)≤C
  dsimp only [C]
  nlinarith [mul_nonneg hK Real.pi_pos.le,mul_nonneg hN Real.pi_pos.le]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
