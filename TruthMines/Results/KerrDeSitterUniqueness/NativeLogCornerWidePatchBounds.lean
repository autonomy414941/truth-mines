/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReflectedPatchBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerOverlapDensityBound
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReflectedPatchBounds
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReflectedMeasure
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerIndividualWindows
import Mathlib.Tactic

/-! # Genuine larger reflected patches for escaping corner windows

The original normalized unit-window source integrals reach their
cutoff angles. On a slightly larger interior overlap the other
coercive source controls the original source, modulo the uniformly
bounded actual logarithmic-density gradient. This provides actual
neighborhoods of the original closed patch boundaries, rather than
assuming convergence across an uncontrolled interface. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def nativeCornerAxisWideRect (a b:ℝ):Set OrbitPlane:=
  Icc a b×ˢ Icc (-(5*Real.pi/12)) (5*Real.pi/12)

def nativeCornerHorizonWideRect (a b:ℝ):Set OrbitPlane:=
  Icc a b×ˢ Icc (Real.pi/12) (11*Real.pi/12)

private theorem normalized_overlap_mass {U:Set OrbitPlane}{H G D:OrbitPlane → ℝ}
    {M L K C:ℝ}(hM:0<M)(hL:0≤L)(hU:MeasurableSet U)
    (hH:IntegrableOn H U)(hG:IntegrableOn G U)(hD:IntegrableOn D U)
    (hPoint:∀z∈U,H z≤L*(G z+D z))
    (hGM:(∫z in U,G z)/M≤K)(hDM:(∫z in U,D z)/M≤C*K):
    (∫z in U,H z)/M≤L*(1+C)*K:=by
  have H1:=setIntegral_mono_on hH ((hG.add hD).const_mul L) hU hPoint
  rw [integral_const_mul] at H1
  change (∫z in U,H z)≤L*(∫z in U,G z+D z) at H1
  rw [integral_add hG hD] at H1
  calc (∫z in U,H z)/M≤(L*((∫z in U,G z)+(∫z in U,D z)))/M:=
        div_le_div_of_nonneg_right H1 hM.le
       _=L*((∫z in U,G z)/M+(∫z in U,D z)/M):=by ring
       _≤L*(K+C*K):=mul_le_mul_of_nonneg_left (add_le_add hGM hDM) hL
       _=_:=by ring

/-- The multiplier needed for wider overlap neighborhoods, expressed
in terms of the actual twist bound and middle cutoff energy. -/
def cornerWideMassFactor (B C0:ℝ):ℝ:=
  1+max (40*(11+8*B^2)) (20/axisSquareEta B+2)*(1+C0)

/-- The actual wider patches from one-sided masses on the original
windows and the actual logarithmic-density middle energy. These
explicit mass inputs are supplied by the normalization and cutoff
theorems, separately from the present overlap comparison. -/
theorem logCorner_wide_reflected_patch_of_masses
    (S:Space)(T:GlobalTwist S)(left north:Bool){r0 B M N C0 a b:ℝ}
    (hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi)(hB:0≤B)
    (hb:∀p∈relativeAxisCollar north r0,|nativeAxisNormalizedTwist S T north p|≤B)
    (hM:1≤M)(hN:0≤N)(hC0:0≤C0)(ha:0≤a)
    (hRaw:
      let sigma:=logCornerSigma S left north r0
      let W:=logCornerW S T left north r0 (axisSquareEta B)
      let w:=logCornerw S T left north r0
      let F:=fun z=>Real.sqrt (conformalDot 1 sigma sigma z)
      let H:=fun z=>-conformalLaplacian 1 W z
      let G:=fun z=>-conformalLaplacian 1 w z
      (IntegrableOn F (Icc a b×ˢ Icc 0 (Real.pi/2))∧
        (0≤ᵐ[volume.restrict (Icc a b×ˢ Icc 0 (Real.pi/2))] F)∧
        (∫z in Icc a b×ˢ Icc 0 (Real.pi/2),F z)/M≤N)∧
      (IntegrableOn H (Icc a b×ˢ Icc 0 (Real.pi/3))∧
        (0≤ᵐ[volume.restrict (Icc a b×ˢ Icc 0 (Real.pi/3))] H)∧
        (∫z in Icc a b×ˢ Icc 0 (Real.pi/3),H z)/M≤N)∧
      (IntegrableOn G (Icc a b×ˢ Icc (Real.pi/6) (Real.pi/2))∧
        (0≤ᵐ[volume.restrict (Icc a b×ˢ Icc (Real.pi/6) (Real.pi/2))] G)∧
        (∫z in Icc a b×ˢ Icc (Real.pi/6) (Real.pi/2),G z)/M≤N))
    (hD:
      let f:=fun z=>Real.log (logCornerR S T left north r0 z)
      let R:=Icc a b×ˢ Icc (Real.pi/12) (5*Real.pi/12)
      IntegrableOn (fun z=>conformalDot 1 f f z) R∧
        (∫z in R,conformalDot 1 f f z)≤N*C0):
    let K:=2*(cornerWideMassFactor B C0*N)
    ReflectedCornerPatchBounds M K (axisDefectConstant B) (nativeCornerAxisWideRect a b)
      (logCornerW S T left north r0 (axisSquareEta B)) (logCornerSigma S left north r0) ∧
    ReflectedCornerPatchBounds M K 1 (nativeCornerHorizonWideRect a b)
      (logCornerw S T left north r0) (logCornerSigma S left north r0):=by
  let L:=max (40*(11+8*B^2)) (20/axisSquareEta B+2)
  let C:=cornerWideMassFactor B C0
  have hη:0<axisSquareEta B:=axisSquareEta_pos B
  have hL:0≤L:=(show 0≤40*(11+8*B^2) by positivity).trans (le_max_left _ _)
  have hC1:1≤C:=le_add_of_nonneg_right (mul_nonneg hL (by linarith))
  let sigma:=logCornerSigma S left north r0
  let W:=logCornerW S T left north r0 (axisSquareEta B)
  let w:=logCornerw S T left north r0
  let F:=fun z=>Real.sqrt (conformalDot 1 sigma sigma z)
  let H:=fun z=>-conformalLaplacian 1 W z
  let G:=fun z=>-conformalLaplacian 1 w z
  let f:=fun z=>Real.log (logCornerR S T left north r0 z)
  let D:=fun z=>conformalDot 1 f f z
  let Rall:=Icc a b×ˢ Icc 0 (Real.pi/2)
  let RA:=Icc a b×ˢ Icc 0 (Real.pi/3)
  let RH:=Icc a b×ˢ Icc (Real.pi/6) (Real.pi/2)
  let RM:=Icc a b×ˢ Icc (Real.pi/12) (5*Real.pi/12)
  let EA:=Icc a b×ˢ Icc (Real.pi/3) (5*Real.pi/12)
  let EH:=Icc a b×ˢ Icc (Real.pi/12) (Real.pi/6)
  have hMp:0<M:=by linarith
  have hCN:N≤C*N:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC1 hN
  obtain ⟨⟨hFI,hF0,hFM⟩,⟨hHI,hH0,hHM⟩,⟨hGI,hG0,hGM⟩⟩:=hRaw
  obtain ⟨hDI,hDB⟩:=hD
  have hDBM:(∫z in RM,D z)/M≤C0*N:=by
    calc (∫z in RM,D z)/M≤(N*C0)/M:=div_le_div_of_nonneg_right hDB hMp.le
         _≤N*C0:=div_le_self (mul_nonneg hN hC0) hM
         _=_:=by ring
  have hD0:∀ᵐ z ∂volume.restrict RM,0≤D z:=
    Eventually.of_forall (conformalGradientEnergy_nonneg 1 f)
  have hEAM:EA⊆RM:=by
    intro z hz
    exact ⟨hz.1,⟨by linarith [hz.2.1,Real.pi_pos],hz.2.2⟩⟩
  have hEHM:EH⊆RM:=by
    intro z hz
    exact ⟨hz.1,⟨hz.2.1,by linarith [hz.2.2,Real.pi_pos]⟩⟩
  have hEARH:EA⊆RH:=by
    intro z hz
    exact ⟨hz.1,⟨by linarith [hz.2.1,Real.pi_pos],by linarith [hz.2.2,Real.pi_pos]⟩⟩
  have hEHRA:EH⊆RA:=by
    intro z hz
    exact ⟨hz.1,⟨by linarith [hz.2.1,Real.pi_pos],by linarith [hz.2.2,Real.pi_pos]⟩⟩
  obtain ⟨hDA,hDAM⟩:=normalized_mass_subset hMp hDI hD0 hEAM hDBM
  obtain ⟨hDH,hDHM⟩:=normalized_mass_subset hMp hDI hD0 hEHM hDBM
  obtain ⟨hGA,hGAM⟩:=normalized_mass_subset hMp hGI hG0 hEARH hGM
  obtain ⟨hHH,hHHM⟩:=normalized_mass_subset hMp hHI hH0 hEHRA hHM
  have hHA:IntegrableOn H EA:=by
    have hc:ContinuousOn H EA:=fun p hp=>(conformalLaplacian_continuousAt' 1
      (logCornerW_reflected_smoothAt S T left north hr hrx hry _ (ha.trans hp.1.1)
        ⟨by linarith [hp.2.1,Real.pi_pos],by linarith [hp.2.2,Real.pi_pos]⟩)).neg.continuousWithinAt
    exact hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hGH:IntegrableOn G EH:=by
    have hc:ContinuousOn G EH:=fun p hp=>(conformalLaplacian_continuousAt' 1
      (logCornerw_reflected_smoothAt S T left north hr hrx hry (ha.trans hp.1.1)
        ⟨by linarith [hp.2.1,Real.pi_pos],by linarith [hp.2.2,Real.pi_pos]⟩)).neg.continuousWithinAt
    exact hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hComp(p:OrbitPlane)(hp:p∈RM):H p≤L*(G p+D p)∧G p≤L*(H p+D p):=by
    have hp0:0≤p.1:=ha.trans hp.1.1
    have hθ:p.2∈Ioo 0 (Real.pi/2):=⟨by linarith [hp.2.1,Real.pi_pos],by linarith [hp.2.2,Real.pi_pos]⟩
    have he:=logCornerMap_interior S.μ_pos hr hrx hry left north hp0 hθ
    have hbc:=hb _ (logCornerMap_mem_collar S left north hr hrx hry hp0 hθ)
    obtain ⟨hA,hG⟩:=logCorner_overlap_densities_compare S T left north hr hB he hbc
    have hHpos:0≤H p:=neg_nonneg.mpr (logCornerW_reflected_superharmonic S T left north hr hrx hry hB hb
      hp0 ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩)
    have hGpos:0≤G p:=neg_nonneg.mpr (logCornerw_reflected_superharmonic S T left north hr hrx hry
      hp0 ⟨hθ.1,by linarith [hθ.2,Real.pi_pos]⟩)
    have hDpos:0≤D p:=conformalGradientEnergy_nonneg 1 f p
    exact ⟨hA.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hGpos hDpos)),
      hG.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hHpos hDpos))⟩
  have hHAM:(∫z in EA,H z)/M≤L*(1+C0)*N:=
    normalized_overlap_mass hMp hL (measurableSet_Icc.prod measurableSet_Icc)
      hHA hGA hDA (fun p hp=>(hComp p (hEAM hp)).1) hGAM hDAM
  have hGHM:(∫z in EH,G z)/M≤L*(1+C0)*N:=
    normalized_overlap_mass hMp hL (measurableSet_Icc.prod measurableSet_Icc)
      hGH hHH hDH (fun p hp=>(hComp p (hEHM hp)).2) hHHM hDHM
  obtain ⟨hHW,hHWeq⟩:=theta_band_split H (show (0:ℝ)≤Real.pi/3 by positivity)
    (show Real.pi/3≤5*Real.pi/12 by linarith [Real.pi_pos]) hHI hHA
  obtain ⟨hGW,hGWeq⟩:=theta_band_split G (show Real.pi/12≤Real.pi/6 by linarith [Real.pi_pos])
    (show Real.pi/6≤Real.pi/2 by linarith [Real.pi_pos]) hGH hGI
  have hHWM:(∫z in Icc a b×ˢ Icc 0 (5*Real.pi/12),H z)/M≤C*N:=by
    rw [hHWeq,add_div]
    calc _ ≤ N+L*(1+C0)*N:=add_le_add hHM hHAM
         _ = _:=by dsimp [C,cornerWideMassFactor,L];ring
  have hGWM:(∫z in Icc a b×ˢ Icc (Real.pi/12) (Real.pi/2),G z)/M≤C*N:=by
    rw [hGWeq,add_div]
    calc _ ≤ L*(1+C0)*N+N:=add_le_add hGHM hGM
         _ = _:=by dsimp [C,cornerWideMassFactor,L];ring
  have hsubA:Icc a b×ˢ Icc 0 (5*Real.pi/12)⊆Rall:=by
    intro p hp
    exact ⟨hp.1,hp.2.1,by linarith [hp.2.2,Real.pi_pos]⟩
  have hsubH:Icc a b×ˢ Icc (Real.pi/12) (Real.pi/2)⊆Rall:=by
    intro p hp
    exact ⟨hp.1,(by positivity:0≤Real.pi/12).trans hp.2.1,hp.2.2⟩
  obtain ⟨hFA,hFAM⟩:=normalized_mass_subset hMp hFI hF0 hsubA hFM
  obtain ⟨hFH,hFHM⟩:=normalized_mass_subset hMp hFI hF0 hsubH hFM
  have hCN0:0≤C*N:=mul_nonneg (by linarith) hN
  refine ⟨logCornerAxis_reflected_patch_of_half S T left north hr hrx hry hB hb hM hCN0 ha
    (by positivity) (by linarith [Real.pi_pos]) hFA hHW (hFAM.trans hCN) hHWM,?_⟩
  have HH:=logCornerHorizon_reflected_patch_of_half S T left north hr hrx hry hM hCN0 ha
    (by positivity:0<Real.pi/12) (by linarith [Real.pi_pos]) hFH hGW (hFHM.trans hCN) hGWM
  rw [show Real.pi-Real.pi/12=11*Real.pi/12 by ring] at HH
  exact HH

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
