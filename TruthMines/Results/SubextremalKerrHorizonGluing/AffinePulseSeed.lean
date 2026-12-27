module

public import TruthMines.Results.SubextremalKerrHorizonGluing.AffinePulseClip

/-!
# The actual late affine free data

The compactly supported native angular controls are reparametrised,
and the reference affine lapse is constant. Both data families retain
the full Sobolev order, including at the zero affine cut.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff TruthMines.SubextremalKerrHorizonGluing.Correction

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Superposition TruthMines.BlackHoleUniqueness Collar Pulse Optics

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (b : ℝ) (hb : |b|<1) (s : ℕ) (c : Bool)
variable (R : X →L[ℝ] Potentials (s+8))

abbrev affinePatch := affinePulsePatch (unitKerrKappa b) c

def affineAngular (x : Correction.State X s) (i : Fin 3) (z : Vec4) :=
  pulseAngular b hb s c R x i (generatorChange (clippedAffineTime (unitKerrKappa b)) z)

def affineLapse (x : Correction.State X s) (z : Vec4) :=
  Real.exp ((1/2:ℝ)*Waveform.first (unitKerrKappa b)
    (clippedAffineTime (unitKerrKappa b) (z 1)-1)*lapseAngular b hb s c x (angle z))/
      Real.sqrt (unitKerrKappa b)

@[simp] lemma affineLapse_proj (x : Correction.State X s) (z : Vec4) :
    affineLapse b hb s c x (projH4 z)=affineLapse b hb s c x z := by
  simp [affineLapse,angle]

@[simp] lemma affineAngular_proj (x : Correction.State X s) (i : Fin 3) (z : Vec4) :
    affineAngular b hb s c R x i (projH4 z)=affineAngular b hb s c R x i z := by
  simp [affineAngular,generatorChange_proj]

lemma affineLapse_rep :
    Rep (affinePatch b c) (s+1) (affineLapse b hb s c : Correction.State X s→Vec4→ℝ) := by
  have hκ := unitKerrKappa_pos hb
  have hF : ContDiff ℝ ∞ (fun v=>Waveform.first (unitKerrKappa b)
      (clippedAffineTime (unitKerrKappa b) v-1)) :=
    (Waveform.first _).smooth.comp ((clippedAffineTime_smooth hκ).sub contDiff_const)
  have hφ := (Rep.scalar (P:=affinePatch b c) (s:=s+1)
    (a:=fun q:Correction.State X s×ℝ=>Waveform.first (unitKerrKappa b)
      (clippedAffineTime (unitKerrKappa b) q.2-1)) (hF.comp contDiff_snd)).scale (1/2)
  have h := (hφ.mul ((lapseAngular_rep (X:=X) b hb s c).slab (affinePatch b c) rfl)).exp
  exact h.scale (Real.sqrt (unitKerrKappa b))⁻¹ |>.congr
    (Eventually.of_forall fun q=>by simp [affineLapse,div_eq_mul_inv,mul_comm])

lemma affineAngular_rep (i : Fin 3) :
    Rep (affinePatch b c) (s+1) (fun x=>affineAngular b hb s c R x i) := by
  have h := pulseCoeff (X:=X) b hb s c R
  have hκ := unitKerrKappa_pos hb
  fin_cases i
  · exact h.xx.timeCompose (Q:=affinePatch b c) rfl (clippedAffineTime_smooth hκ) (clippedAffineTime_maps hκ c)
  · exact h.xy.timeCompose (Q:=affinePatch b c) rfl (clippedAffineTime_smooth hκ) (clippedAffineTime_maps hκ c)
  · exact h.yy.timeCompose (Q:=affinePatch b c) rfl (clippedAffineTime_smooth hκ) (clippedAffineTime_maps hκ c)

@[simp] lemma affineLapse_zero (z : Vec4) :
    affineLapse b hb s c (0:Correction.State X s) z=1/Real.sqrt (unitKerrKappa b) := by
  simp [affineLapse,lapseAngular]

@[simp] lemma affineAngular_zero (i : Fin 3) (z : Vec4) :
    affineAngular b hb s c R (0:Correction.State X s) i z=referenceComponent b i (angle z) := by
  simp [affineAngular,pulseAngular_zero,angle]

lemma affinePatch_order : (affinePatch b c).lo<(affinePatch b c).hi :=
  lt_trans (by norm_num [affinePatch,affinePulsePatch]) (Real.exp_pos _)

theorem affineAngular_seed :
    Seed (affinePatch b c) (s+1)
      (affineLapse b hb s c : Correction.State X s→Vec4→ℝ)
      (fun x=>affineAngular b hb s c R x 0)
      (fun x=>affineAngular b hb s c R x 1)
      (fun x=>affineAngular b hb s c R x 2) := by
  have h := pulseCoeff (X:=X) b hb s c R
  have hκ := unitKerrKappa_pos hb
  have hmap := clippedAffineTime_maps hκ c
  have hΩ := affineLapse_rep (X:=X) b hb s c
  have hΩp : Lower (affinePatch b c) (affineLapse b hb s c : Correction.State X s→Vec4→ℝ) := by
    apply hΩ.lower_of_base (affinePatch_order b c) (d:=1/(2*Real.sqrt (unitKerrKappa b)))
      (div_pos zero_lt_one (mul_pos (by norm_num) (Real.sqrt_pos.mpr hκ)))
    intro z hz
    rw [affineLapse_zero]
    field_simp [(Real.sqrt_pos.mpr hκ).ne']
    norm_num
  exact ⟨Order.of_rep hΩ le_rfl (by omega),
    Order.of_rep (affineAngular_rep b hb s c R 0) le_rfl (by omega),
    Order.of_rep (affineAngular_rep b hb s c R 1) le_rfl (by omega),
    Order.of_rep (affineAngular_rep b hb s c R 2) le_rfl (by omega),hΩp,
    h.elliptic.timeCompose hmap,h.det.timeCompose hmap⟩

theorem affinePulseCoeff :
    Coeff (affinePatch b c) (s+1)
      (affineLapse b hb s c : Correction.State X s→Vec4→ℝ)
      (fun x=>affineAngular b hb s c R x 0)
      (fun x=>affineAngular b hb s c R x 1)
      (fun x=>affineAngular b hb s c R x 2) := by
  simpa only [affineLapse_proj,affineAngular_proj] using
    (affineAngular_seed (X:=X) b hb s c R).projected

lemma affineAngular_det :
    ∀ᶠ x : Correction.State X s in 𝓝 0,
      ∀ z∈cylH4 (affinePatch b c).lo (affinePatch b c).hi,
        affineAngular b hb s c R x 0 z*affineAngular b hb s c R x 2 z-
          (affineAngular b hb s c R x 1 z)^2=referenceDet b z := by
  have hκ := unitKerrKappa_pos hb
  filter_upwards [pulseAngular_det (X:=X) b hb s c R] with x hx z hz
  let w := generatorChange (clippedAffineTime (unitKerrKappa b)) z
  have hw : w∈strip := ⟨clippedAffineTime_mem hκ hz.1.2,by simpa [w] using hz.2⟩
  simpa [affineAngular,w,referenceDet,angle] using hx w hw

lemma affineAngular_det_deriv :
    ∀ᶠ x : Correction.State X s in 𝓝 0,
      ∀ z∈cylH4 (affinePatch b c).lo (affinePatch b c).hi,
        affineAngular b hb s c R x 2 z*pderiv4 1 (affineAngular b hb s c R x 0) z+
        affineAngular b hb s c R x 0 z*pderiv4 1 (affineAngular b hb s c R x 2) z-
        2*affineAngular b hb s c R x 1 z*pderiv4 1 (affineAngular b hb s c R x 1) z=0 := by
  have hh := affinePulseCoeff (X:=X) b hb s c R
  filter_upwards [affineAngular_det (X:=X) b hb s c R,
    hh.xx.smooth (k:=1) (by omega),hh.xy.smooth (k:=1) (by omega),
    hh.yy.smooth (k:=1) (by omega)] with x he h₁ h₂ h₃
  intro z hz
  let l := affineAngular b hb s c R x 0
  let m := affineAngular b hb s c R x 1
  let n := affineAngular b hb s c R x 2
  have ho := (isOpen_cylH4 _ _).mem_nhds hz
  have hl := (show ContDiffOn ℝ 1 l _ from by simpa [affineAngular_proj,l] using h₁).contDiffAt ho
  have hm := (show ContDiffOn ℝ 1 m _ from by simpa [affineAngular_proj,m] using h₂).contDiffAt ho
  have hn := (show ContDiffOn ℝ 1 n _ from by simpa [affineAngular_proj,n] using h₃).contDiffAt ho
  have dl := hl.differentiableAt one_ne_zero
  have dm := hm.differentiableAt one_ne_zero
  have dn := hn.differentiableAt one_ne_zero
  have he' : (fun w=>l w*n w-m w*m w)=ᶠ[𝓝 z] liftPt2_4 (unitKerrHorDet b) := by
    filter_upwards [ho] with w hw
    simpa [pow_two,l,m,n,referenceDet,liftPt2_4,angle] using he w hw
  have h := pderiv4_eq_of_eventuallyEq he' 1
  rw [pderiv4_one_liftPt2_4,pderiv4_sub (dl.fun_mul dn) (dm.fun_mul dm),
    pderiv4_mul dl dn,pderiv4_mul dm dm] at h
  change n z*pderiv4 1 l z+l z*pderiv4 1 n z-2*m z*pderiv4 1 m z=0
  linear_combination h

end TruthMines.SubextremalKerrHorizonGluing.Correction
