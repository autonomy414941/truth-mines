module

public import TruthMines.Results.SubextremalKerrHorizonGluing.AffineRadiusNative
public import TruthMines.Results.SubextremalKerrHorizonGluing.OpticalMotionCovariance

/-!
# Compatibility of the full affine pulse including the zero generator cut

Clipping leaves the angular chart maps unchanged. Intrinsic optical
transport then gives the same solution through V=0 in both charts.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff TruthMines.SubextremalKerrHorizonGluing.Correction

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Superposition Collar Pulse Optics TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (b : ℝ) (hb : |b|<1) (s : ℕ) (R : X→L[ℝ] Potentials (s+8))

lemma generatorChange_stereo (f : ℝ→ℝ) (z : Vec4) :
    generatorChange f (stereoTransition4 z)=stereoTransition4 (generatorChange f z) := by
  ext i; fin_cases i <;> simp [generatorChange,stereoTransition4]

lemma generatorChange_turn (f : ℝ→ℝ) (z : Vec4) :
    generatorChange f (halfTurnPolar4 z)=halfTurnPolar4 (generatorChange f z) := by
  ext i; fin_cases i <;> simp [generatorChange,halfTurnPolar4]

lemma affineLapse_stereo (x : Correction.State X s) {z : Vec4}
    (hp : 1/4≤normSq2 (angle z)) (hq : normSq2 (angle z)≤4) :
    affineLapse b hb s true x z=affineLapse b hb s false x (stereoTransition4 z) := by
  have he : lapseAngular b hb s false x (stereoTransition2 (angle z))=lapseAngular b hb s true x (angle z) := by
    unfold lapseAngular
    simpa only [eval_apply] using evalChartH_transition (s+6) (by omega)
      (speed b hb s x.2.1.2) hp hq
  rw [affineLapse,affineLapse,angle_stereo,he]
  simp [stereoTransition4]

lemma affineLapse_turn (c : Bool) (x : Correction.State X s) {z : Vec4}
    (hp : normSq2 (angle z)<4) :
    affineLapse b hb s c x (halfTurnPolar4 z)=affineLapse b hb s c x z := by
  have he : angle (halfTurnPolar4 z)=halfTurn2 (angle z) := by simp [angle,halfTurnPolar4,halfTurn2]
  rw [affineLapse,affineLapse,he]
  unfold lapseAngular
  rw [speed_halfTurn b hb s c hp]
  simp [halfTurnPolar4]

lemma affineAngular_turn (c : Bool) (x : Correction.State X s) (i : Fin 3) {z : Vec4}
    (hp : normSq2 (angle z)<4) :
    affineAngular b hb s c R x i (halfTurnPolar4 z)=affineAngular b hb s c R x i z := by
  unfold affineAngular
  rw [generatorChange_turn]
  apply pulseAngular_turn
  simpa [angle] using hp

theorem affineAngular_stereo :
    ∀ᶠ x : Correction.State X s in 𝓝 0,∀ z∈annulusCylH4 (affinePatch b true).lo (affinePatch b true).hi (1/4),
      pullAngular (angle z) (fun i=>affineAngular b hb s false R x i (stereoTransition4 z))=
        fun i=>affineAngular b hb s true R x i z := by
  filter_upwards [pulseAngular_stereo (X:=X) b hb s R] with x hx z hz
  let f:=clippedAffineTime (unitKerrKappa b)
  let w:=generatorChange f z
  have hw : w∈strip := ⟨clippedAffineTime_mem (unitKerrKappa_pos hb) hz.1.1.2,by simpa [w,angle] using hz.1.2⟩
  have hp : 1/4<normSq2 (angle w) := by simpa [w,angle,normSq2] using hz.2
  have he := hx w hw hp
  have hangle : angle w=angle z := by simp [w,angle]
  rw [hangle] at he
  simpa only [affineAngular,generatorChange_stereo,w,f] using he

lemma affineRadius_motion (c : Bool) {x : Correction.State X s}
    (h : RadiusSolution (affinePatch b c).lo (affinePatch b c).hi (affineTerminal b) (s+2)
      (affineLapse b hb s c x) (affineAngular b hb s c R x 0)
      (affineAngular b hb s c R x 1) (affineAngular b hb s c R x 2) (fun _=>1)
      (affineRadius b hb s c R x)) :
    RadiusMotion (affinePatch b c).lo (affinePatch b c).hi (affineTerminal b) (s+2)
      (affineLapse b hb s c x) (affineAngular b hb s c R x 0)
      (affineAngular b hb s c R x 1) (affineAngular b hb s c R x 2) (fun _=>![1,0])
      (affineRadius b hb s c R x) := by
  refine ⟨h.regular,h.projected,fun z hz ht=>?_,h.first,h.second⟩
  rw [h.terminal z hz ht]
  ext i; fin_cases i <;> simp [initialRadius]

theorem affineRadius_stereo :
    ∀ᶠ x : Correction.State X s in 𝓝 0,∀ z∈annulusCylH4 (affinePatch b true).lo (affinePatch b true).hi (1/4),
      affineRadius b hb s true R x z=affineRadius b hb s false R x (stereoTransition4 z) := by
  filter_upwards [affineRadius_solution (X:=X) b hb s true R,affineRadius_solution (X:=X) b hb s false R,
    affineRegular (X:=X) b hb s true R (k:=1) (by omega),affineRegular (X:=X) b hb s false R (k:=1) (by omega),
    affinePositive (X:=X) b hb s true R,affinePositive (X:=X) b hb s false R,
    affineAngular_stereo (X:=X) b hb s R] with x hY hZ hN hS hNp hSp hcov
  intro z hz
  exact (affineRadius_motion b hb s R true hY).stereo (by omega)
    (affineRadius_motion b hb s R false hZ) (affineTerminal_mem b hb true)
    hN.1 hS.1 hN.2 hS.2 hNp.1 hNp.2.2 hSp.2.2
    (fun w hw=>affineLapse_stereo b hb s x (by exact le_of_lt hw.2) (by exact le_of_lt hw.1.2))
    hcov (fun _ _ _ _=>rfl) hz

theorem affineRadius_turn (c : Bool) :
    ∀ᶠ x : Correction.State X s in 𝓝 0,∀ z∈cylH4 (affinePatch b c).lo (affinePatch b c).hi,
      affineRadius b hb s c R x (halfTurnPolar4 z)=affineRadius b hb s c R x z := by
  filter_upwards [affineRadius_solution (X:=X) b hb s c R,affineRegular (X:=X) b hb s c R (k:=1) (by omega),
    affinePositive (X:=X) b hb s c R] with x hY hr hp
  intro z hz
  exact (affineRadius_motion b hb s R c hY).turn (by omega) (affineTerminal_mem b hb c)
    hr.1 hr.2 hp.1 hp.2.2 (fun w hw=>affineLapse_turn b hb s c x hw.2)
    (fun w hw i=>affineAngular_turn b hb s R c x i hw.2) (fun _ _ _ _=>rfl) hz

end TruthMines.SubextremalKerrHorizonGluing.Correction
