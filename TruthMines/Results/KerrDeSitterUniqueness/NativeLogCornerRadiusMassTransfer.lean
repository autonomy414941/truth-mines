/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRadiusReparam
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReflectedDefects
import Mathlib.Tactic

/-! # Transfer of the actual masses under a change of corner radius

The exact radius reparameterization is a measure-preserving time
translation. The actual normalized Euclidean potential pullbacks
are identical; thus the physical conformal gradient magnitude
and the signed source are identical under this translation.
Ordinary integrability and both integrals are preserved.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def logCornerTimeTranslate (τ:ℝ):OrbitPlane≃ᵐ OrbitPlane:=
  microscopicMeasureEquiv.trans (cornerShiftEquiv τ)

theorem logCornerTimeTranslate_apply (τ:ℝ)(p:OrbitPlane):
    logCornerTimeTranslate τ p=(p.1+τ,p.2):=by
  change cornerShiftEquiv τ (microscopicEuclidean p)=_
  rw [cornerShiftEquiv_apply]
  exact Prod.ext (add_comm _ _) rfl

theorem logCornerTimeTranslate_preserving (τ:ℝ):
    MeasurePreserving (logCornerTimeTranslate τ) volume volume:=
  (cornerShiftEquiv_preserving τ).comp microscopicMeasureEquiv_preserving

theorem logCornerTimeTranslate_smooth (τ:ℝ):ContDiff ℝ ∞ (logCornerTimeTranslate τ):=by
  rw [show (logCornerTimeTranslate τ:OrbitPlane→OrbitPlane)=fun p=>(p.1+τ,p.2) from
    funext (logCornerTimeTranslate_apply τ)]
  exact (contDiff_fst.add contDiff_const).prodMk contDiff_snd

theorem logCornerTimeTranslate_preimage (τ a b u:ℝ):
    logCornerTimeTranslate τ ⁻¹' (Icc (a+τ) (b+τ)×ˢ Icc 0 u)=Icc a b×ˢ Icc 0 u:=by
  ext p
  change logCornerTimeTranslate τ p∈Icc (a+τ) (b+τ)×ˢ Icc 0 u↔p∈Icc a b×ˢ Icc 0 u
  rw [logCornerTimeTranslate_apply]
  constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨⟨by linarith [h1.1],by linarith [h1.2]⟩,h2⟩

theorem logCorner_radius_shift_densities {k:ℝ}(hk:0<k)(S:Space)(T:GlobalTwist S)
    (left north:Bool){r0 η:ℝ}(hr:0<r0)(p:OrbitPlane)
    (hW:ContDiffAt ℝ ∞ (logCornerW S T left north (k*r0) η) (logCornerTimeTranslate (Real.log k) p)):
    let f:=logCornerSigma S left north r0
    let f':=logCornerSigma S left north (k*r0)
    let W:=logCornerW S T left north r0 η
    let W':=logCornerW S T left north (k*r0) η
    let p':=logCornerTimeTranslate (Real.log k) p
    Real.sqrt (conformalDot 1 f' f' p')=Real.sqrt (conformalDot 1 f f p) ∧
      -conformalLaplacian 1 W' p' = -conformalLaplacian 1 W p:=by
  let f:=logCornerSigma S left north r0
  let f':=logCornerSigma S left north (k*r0)
  let W:=logCornerW S T left north r0 η
  let W':=logCornerW S T left north (k*r0) η
  let p':=logCornerTimeTranslate (Real.log k) p
  let z:=microscopicEuclidean p
  have h0:cornerShiftEquiv 0 z=p:=by rw [show z=microscopicEuclidean p from rfl,cornerShiftEquiv_apply,zero_add];rfl
  have h1:cornerShiftEquiv (Real.log k) z=p':=rfl
  have hW':W=W'∘logCornerTimeTranslate (Real.log k):=by
    funext x
    change W x=W' (logCornerTimeTranslate (Real.log k) x)
    rw [logCornerTimeTranslate_apply]
    exact (logCornerFields_mul_timeShift hk S T left north r0 η x).2.1.symm
  have hWo:ContDiffAt ℝ ∞ W p:=by
    rw [hW']
    exact hW.comp p (logCornerTimeTranslate_smooth (Real.log k)).contDiffAt
  obtain ⟨ef,eW,_⟩:=cornerNormalizedPull_mul_radius_timeShift hk S T left north r0 η 1 0
  rw [zero_add] at ef eW
  have g0:‖planarGradient (cornerNormalizedPull 1 0 f) z‖=Real.sqrt (conformalDot 1 f f p):=by
    rw [cornerNormalizedPull_planarGradient_norm (by norm_num:0<(1:ℝ)) 0
      ((logCornerSigma_smooth_reflected S left north hr).differentiable (by simp) _),h0,div_one]
  have g1:‖planarGradient (cornerNormalizedPull 1 (Real.log k) f') z‖=Real.sqrt (conformalDot 1 f' f' p'):=by
    rw [cornerNormalizedPull_planarGradient_norm (by norm_num:0<(1:ℝ)) (Real.log k)
      ((logCornerSigma_smooth_reflected S left north (mul_pos hk hr)).differentiable (by simp) _),h1,div_one]
  have l0:Laplacian.laplacian (cornerNormalizedPull 1 0 W) z=conformalLaplacian 1 W p:=by
    have ho:ContDiffAt ℝ ∞ W (cornerShiftEquiv 0 z):=by rwa [h0]
    rw [cornerNormalizedPull_laplacian 1 0 ho,h0,div_one]
  have l1:Laplacian.laplacian (cornerNormalizedPull 1 (Real.log k) W') z=conformalLaplacian 1 W' p':=by
    have ho:ContDiffAt ℝ ∞ W' (cornerShiftEquiv (Real.log k) z):=by rwa [h1]
    rw [cornerNormalizedPull_laplacian 1 (Real.log k) ho,h1,div_one]
  have Ee:cornerNormalizedPull 1 (Real.log k) f'=cornerNormalizedPull 1 0 f:=ef
  have Ew:cornerNormalizedPull 1 (Real.log k) W'=cornerNormalizedPull 1 0 W:=eW
  rw [Ee,g0] at g1
  rw [Ew,l0] at l1
  exact ⟨g1.symm,congrArg Neg.neg l1.symm⟩

theorem logCorner_radius_shift_half_masses {k:ℝ}(hk:0<k)(S:Space)(T:GlobalTwist S)
    (left north:Bool){r0 η a b u:ℝ}(hr:0<r0)
    (hW:∀p∈Icc (a+Real.log k) (b+Real.log k)×ˢ Icc 0 u,
      ContDiffAt ℝ ∞ (logCornerW S T left north (k*r0) η) p)
    (hF:IntegrableOn (fun p=>Real.sqrt (conformalDot 1 (logCornerSigma S left north r0)
      (logCornerSigma S left north r0) p)) (Icc a b×ˢ Icc 0 u))
    (hH:IntegrableOn (fun p=>-conformalLaplacian 1 (logCornerW S T left north r0 η) p)
      (Icc a b×ˢ Icc 0 u)):
    let I:=Icc a b×ˢ Icc 0 u
    let J:=Icc (a+Real.log k) (b+Real.log k)×ˢ Icc 0 u
    let F:=fun p=>Real.sqrt (conformalDot 1 (logCornerSigma S left north r0) (logCornerSigma S left north r0) p)
    let G:=fun p=>Real.sqrt (conformalDot 1 (logCornerSigma S left north (k*r0)) (logCornerSigma S left north (k*r0)) p)
    let H:=fun p=>-conformalLaplacian 1 (logCornerW S T left north r0 η) p
    let P:=fun p=>-conformalLaplacian 1 (logCornerW S T left north (k*r0) η) p
    IntegrableOn G J ∧ IntegrableOn P J ∧
      (∫p in J,G p)=∫p in I,F p ∧ (∫p in J,P p)=∫p in I,H p:=by
  dsimp only
  let e:=logCornerTimeTranslate (Real.log k)
  let I:=Icc a b×ˢ Icc 0 u
  let J:=Icc (a+Real.log k) (b+Real.log k)×ˢ Icc 0 u
  let F:=fun p=>Real.sqrt (conformalDot 1 (logCornerSigma S left north r0) (logCornerSigma S left north r0) p)
  let G:=fun p=>Real.sqrt (conformalDot 1 (logCornerSigma S left north (k*r0)) (logCornerSigma S left north (k*r0)) p)
  let H:=fun p=>-conformalLaplacian 1 (logCornerW S T left north r0 η) p
  let P:=fun p=>-conformalLaplacian 1 (logCornerW S T left north (k*r0) η) p
  have hpre:e ⁻¹' J=I:=logCornerTimeTranslate_preimage _ _ _ _
  have he(p:OrbitPlane)(hp:p∈I):G (e p)=F p∧P (e p)=H p:=
    logCorner_radius_shift_densities hk S T left north hr p
      (hW _ (show e p∈J from by rw [←hpre] at hp;exact hp))
  have hi:MeasurableSet I:=measurableSet_Icc.prod measurableSet_Icc
  have hG:IntegrableOn (G∘e) I:=hF.congr_fun (fun p hp=>(he p hp).1.symm) hi
  have hP:IntegrableOn (P∘e) I:=hH.congr_fun (fun p hp=>(he p hp).2.symm) hi
  have hp:=logCornerTimeTranslate_preserving (Real.log k)
  refine ⟨hp.integrableOn_comp_preimage e.measurableEmbedding |>.mp (by rwa [hpre]),
    hp.integrableOn_comp_preimage e.measurableEmbedding |>.mp (by rwa [hpre]),?_,?_⟩
  · rw [←hp.setIntegral_preimage_emb e.measurableEmbedding G J,hpre]
    exact setIntegral_congr_fun hi fun p hp=>(he p hp).1
  · rw [←hp.setIntegral_preimage_emb e.measurableEmbedding P J,hpre]
    exact setIntegral_congr_fun hi fun p hp=>(he p hp).2

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
