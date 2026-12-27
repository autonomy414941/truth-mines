module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SacrificialAngular
public import TruthMines.Results.SubextremalKerrHorizonGluing.OpticalCoordinateChange

/-!
# Tensorial covariance and determinant derivative on the sacrificial tail
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

variable {s : ℕ} (pack : WindowPack ℝ s 2) (b : ℝ)

lemma sacRaw_stereo (c : Bool) (ε : ℝ) {z : Vec4} (hp : normSq2 (angle z)≠0) :
    pullAngular (angle z) (sacRaw pack b (!c) ε (stereoTransition4 z))=sacRaw pack b c ε z := by
  unfold sacRaw
  rw [pullAngular_sub,pullAngular_add,angle_stereo,reference_stereo b hp,
    ← pack.shape_stereo c ε hp,roundMetric_pull hp]

lemma sacAngular_stereo (c : Bool) (ε : ℝ) {z : Vec4} (hp : normSq2 (angle z)≠0)
    (hd : angularDet (sacRaw pack b (!c) ε (stereoTransition4 z))≠0) :
    pullAngular (angle z) (fun i=>sacAngular pack b (!c) ε i (stereoTransition4 z))=
      fun i=>sacAngular pack b c ε i z := by
  let G:=fun i=>referenceComponent b i (angle (stereoTransition4 z))
  have hG : pullAngular (angle z) G=fun i=>referenceComponent b i (angle z) := by
    unfold G
    rw [angle_stereo,reference_stereo b hp]
  have hgd : angularDet G=referenceDet b (stereoTransition4 z) := unitKerrHor_det_eq b _
  have hgt : angularDet (pullAngular (angle z) G)=referenceDet b z := by
    rw [hG]
    exact unitKerrHor_det_eq b _
  have H := normAngular_pull (angle z) (sacRaw pack b (!c) ε (stereoTransition4 z)) G hp hd
  rw [hgd,hgt,sacRaw_stereo pack b c ε hp] at H
  exact H

lemma sacAngular_turn (h : ∀ i,(pack.W i).EvenAmplitudes) (c : Bool) (ε : ℝ) (i : Fin 3) (z : Vec4) :
    sacAngular pack b c ε i (halfTurnPolar4 z)=sacAngular pack b c ε i z := by
  have hR : sacRaw pack b c ε (halfTurnPolar4 z)=sacRaw pack b c ε z := by
    simp only [sacRaw,pack.shape_turn h,angle_turn,reference_turn]
    have he : halfTurn2 (angle z)= -(angle z) := rfl
    rw [he]
    simp [roundMetric,roundAreaWeight2,normSq2]
  unfold sacAngular
  rw [hR]
  simp [referenceDet,angle_turn,unitKerrHorDet,Disk.norm_turn]

theorem sacAngular_det (h : ∀ i,(pack.W i).A 0=0 ∧ (pack.W i).B 0=0) (c : Bool) :
    ∀ᶠ ε : ℝ in 𝓝 0,∀ z∈cylH4 (sacPatch c).lo (sacPatch c).hi,
      sacAngular pack b c ε 0 z*sacAngular pack b c ε 2 z-
        (sacAngular pack b c ε 1 z)^2=referenceDet b z := by
  filter_upwards [near_iff.mp (sacRaw_lower pack b h c).pos] with ε hε z hz
  have hd := hε (projH4 z) (Patch.project (P:=sacPatch c) hz)
  rw [sacRaw_proj] at hd
  exact normalizeAngular_det (unitKerrHorDet_pos b _) hd

theorem sacAngular_det_deriv {Ω : Collar.Field ℝ}
    (h : ∀ i,(pack.W i).A 0=0 ∧ (pack.W i).B 0=0) (c : Bool)
    (hΩ : Rep (sacPatch c) s Ω) (hp : Lower (sacPatch c) Ω) :
    ∀ᶠ ε : ℝ in 𝓝 0,∀ z∈cylH4 (sacPatch c).lo (sacPatch c).hi,
      sacAngular pack b c ε 2 z*pderiv4 1 (sacAngular pack b c ε 0) z+
      sacAngular pack b c ε 0 z*pderiv4 1 (sacAngular pack b c ε 2) z-
      2*sacAngular pack b c ε 1 z*pderiv4 1 (sacAngular pack b c ε 1) z=0 := by
  have hh := (sacAngular_seed pack b h c hΩ hp).projected
  filter_upwards [sacAngular_det pack b h c,hh.xx.smooth (k:=1) (by omega),
    hh.xy.smooth (k:=1) (by omega),hh.yy.smooth (k:=1) (by omega)] with x he h₁ h₂ h₃
  intro z hz
  let l:=sacAngular pack b c x 0
  let m:=sacAngular pack b c x 1
  let n:=sacAngular pack b c x 2
  have ho := (isOpen_cylH4 _ _).mem_nhds hz
  have hl := (show ContDiffOn ℝ 1 l _ from by simpa [sacAngular_proj,l] using h₁).contDiffAt ho
  have hm := (show ContDiffOn ℝ 1 m _ from by simpa [sacAngular_proj,m] using h₂).contDiffAt ho
  have hn := (show ContDiffOn ℝ 1 n _ from by simpa [sacAngular_proj,n] using h₃).contDiffAt ho
  have dl := hl.differentiableAt one_ne_zero
  have dm := hm.differentiableAt one_ne_zero
  have dn := hn.differentiableAt one_ne_zero
  have he' : (fun w=>l w*n w-m w*m w)=ᶠ[𝓝 z] liftPt2_4 (unitKerrHorDet b) := by
    filter_upwards [ho] with w hw
    simpa [pow_two,l,m,n,referenceDet,liftPt2_4,angle] using he w hw
  have hd := pderiv4_eq_of_eventuallyEq he' 1
  rw [pderiv4_one_liftPt2_4,pderiv4_sub (dl.fun_mul dn) (dm.fun_mul dm),
    pderiv4_mul dl dn,pderiv4_mul dm dm] at hd
  change n z*pderiv4 1 l z+l z*pderiv4 1 n z-2*m z*pderiv4 1 m z=0
  linear_combination hd

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
