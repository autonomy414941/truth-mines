module

public import TruthMines.Results.SubextremalKerrHorizonGluing.OpticalCoordinateChange

/-!
# Compatibility of the actual two-chart optical solution

The positive angular seed transforms exactly, and so does its
generator derivative. The same terminal-value ODE determines the
area radius in both charts and under the half-turn.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff TruthMines.SubextremalKerrHorizonGluing.Correction

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Superposition TruthMines.BlackHoleUniqueness Collar Pulse Optics

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (b : ℝ) (hb : |b|<1) (s : ℕ) (R : X→L[ℝ] Potentials (s+8))

structure OpticalReg (c : Bool) (x : Correction.State X s) : Prop where
  lapse : ContDiffOn ℝ ((1:ℕ):WithTop ℕ∞) (pulseLapse b hb s c x) strip
  angular : ∀ i,ContDiffOn ℝ ((1:ℕ):WithTop ℕ∞) (pulseAngular b hb s c R x i) strip
  pos : ∀ z∈strip,0<pulseLapse b hb s c x z
  det : ∀ z∈strip,0<pulseAngular b hb s c R x 0 z*pulseAngular b hb s c R x 2 z-
      (pulseAngular b hb s c R x 1 z)^2

lemma pulseOpticalReg (c : Bool) :
    ∀ᶠ x : Correction.State X s in 𝓝 0,OpticalReg b hb s R c x := by
  have h := pulseCoeff (X:=X) b hb s c R
  filter_upwards [h.lapse.smooth (k:=1) (by omega),h.xx.smooth (k:=1) (by omega),
    h.xy.smooth (k:=1) (by omega),h.yy.smooth (k:=1) (by omega),near_iff.mp h.pos.pos,
    near_iff.mp h.det.pos] with x hΩ h₁ h₂ h₃ hp hd
  refine ⟨?_,fun i=>?_,fun z hz=>?_,fun z hz=>?_⟩
  · simpa only [pulseLapse_proj,Collar.center] using hΩ
  · fin_cases i
    · change ContDiffOn ℝ ((1:ℕ):WithTop ℕ∞) (pulseAngular b hb s c R x 0) strip
      simpa only [pulseAngular_proj,Collar.center] using h₁
    · change ContDiffOn ℝ ((1:ℕ):WithTop ℕ∞) (pulseAngular b hb s c R x 1) strip
      simpa only [pulseAngular_proj,Collar.center] using h₂
    · change ContDiffOn ℝ ((1:ℕ):WithTop ℕ∞) (pulseAngular b hb s c R x 2) strip
      simpa only [pulseAngular_proj,Collar.center] using h₃
  · simpa only [pulseLapse_proj] using hp _ (Patch.project (P:=Collar.center c) hz)
  · simpa only [area,pulseAngular_proj] using hd _ (Patch.project (P:=Collar.center c) hz)

lemma OpticalReg.matrix {c : Bool} {x : Correction.State X s} (h : OpticalReg b hb s R c x) :
    ContinuousOn (radiusMatrix (pulseLapse b hb s c x) (pulseAngular b hb s c R x 0)
      (pulseAngular b hb s c R x 1) (pulseAngular b hb s c R x 2)) strip := by
  exact (radiusMatrix_reg (r:=0) h.lapse (h.angular 0) (h.angular 1) (h.angular 2) h.pos h.det).continuousOn

lemma OpticalReg.ldiff {c : Bool} {x : Correction.State X s} (h : OpticalReg b hb s R c x)
    {z : Vec4} (hz : z∈strip) : DifferentiableAt ℝ (pulseLapse b hb s c x) z :=
  (h.lapse.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz)).differentiableAt (by norm_num)

lemma OpticalReg.adiff {c : Bool} {x : Correction.State X s} (h : OpticalReg b hb s R c x)
    {z : Vec4} (hz : z∈strip) (i : Fin 3) : DifferentiableAt ℝ (pulseAngular b hb s c R x i) z :=
  ((h.angular i).contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz)).differentiableAt (by norm_num)

private lemma stripNorm {z : Vec4} (hz : z∈strip) : normSq2 (angle z)<4 := by
  simpa only [normSq2,angle] using hz.2

private lemma annNorm {z : Vec4} (hz : z∈annulusCylH4 (1/2) (3/2) (1/4)) :
    (1/4:ℝ)<normSq2 (angle z) := by simpa only [normSq2,angle] using hz.2

theorem pulseRadius_stereo :
    ∀ᶠ x : Correction.State X s in 𝓝 0,∀ z∈annulusCylH4 (1/2) (3/2) (1/4),
      pulseRadius b hb s true R x z=pulseRadius b hb s false R x (stereoTransition4 z) := by
  filter_upwards [pulseRadius_solution (X:=X) b hb s true R,pulseRadius_solution (X:=X) b hb s false R,
    pulseOpticalReg (X:=X) b hb s R true,pulseOpticalReg (X:=X) b hb s R false,
    pulseAngular_stereo (X:=X) b hb s R] with x hY hZ hN hS hcov
  let W := annulusCylH4 (1/2) (3/2) (1/4)
  have hT : ContDiffOn ℝ 1 stereoTransition4 W :=
    contDiffOn_stereoTransition4.mono fun _ hz=>ne_of_gt (by linarith [hz.2])
  have hcoeff (z : Vec4) (hz : z∈W) :
      speedCoefficient (pulseLapse b hb s true x) z=
        speedCoefficient (pulseLapse b hb s false x) (stereoTransition4 z) ∧
      shearCoefficient (pulseAngular b hb s true R x 0) (pulseAngular b hb s true R x 1)
        (pulseAngular b hb s true R x 2) z=
        shearCoefficient (pulseAngular b hb s false R x 0) (pulseAngular b hb s false R x 1)
          (pulseAngular b hb s false R x 2) (stereoTransition4 z) := by
    have hs' : stereoTransition4 z∈strip := (stereoTransition4_mem_cylH4_of_annulus hz).1
    have hp := annNorm hz
    have hp₂ := stripNorm hz.1
    have htd := (hT.contDiffAt ((isOpen_annulusCylH4 _ _ _).mem_nhds hz)).differentiableAt (by norm_num)
    have hΩ := pulseLapse_stereo b hb s x hp.le hp₂.le
    have hΩe : pulseLapse b hb s true x=ᶠ[𝓝 z] fun w=>pulseLapse b hb s false x (stereoTransition4 w) := by
      filter_upwards [(isOpen_annulusCylH4 _ _ _).mem_nhds hz] with w hw
      exact (pulseLapse_stereo b hb s x (annNorm hw).le (stripNorm hw.1).le).symm
    constructor
    · rw [speedCoefficient,speedCoefficient,hΩ,pderiv4_eq_of_eventuallyEq hΩe,
        pderiv4_comp_shift (stereo_shift_v z) (hS.ldiff b hb s R hs') htd]
    · let M := pulseAngular b hb s false R x
      let L := pulseAngular b hb s true R x
      have hval := hcov z hz.1 hp
      have he : ∀ᶠ w in 𝓝 z,pullAngular (angle w) (fun i=>M i (stereoTransition4 w))=fun i=>L i w := by
        filter_upwards [(isOpen_annulusCylH4 _ _ _).mem_nhds hz] with w hw
        exact hcov w hw.1 (annNorm hw)
      have hder := angular_deriv_stereo (hN.adiff b hb s R hz.1) (hS.adiff b hb s R hs') he
      have hdet : angularDet (fun i=>M i (stereoTransition4 z))≠0 := (hS.det _ hs').ne'
      have hsq := angularShearSq_pull (angle z) (m:=fun i=>M i (stereoTransition4 z))
        (v:=fun i=>pderiv4 1 (M i) (stereoTransition4 z)) (by linarith) hdet
      change pullAngular (angle z) (fun i=>M i (stereoTransition4 z))=fun i=>L i z at hval
      rw [hval,hder] at hsq
      have hvec (f : Fin 3→ℝ) : ![f 0,f 1,f 2]=f := by funext j; fin_cases j <;> rfl
      simp only [shearCoefficient,shearSq_as_angular,hvec]
      exact congrArg ((1/8:ℝ)*·) hsq
  intro z hz
  apply hY.coordinate_change (by omega) hZ (W:=W) (isOpen_annulusCylH4 _ _ _)
    (fun _ hw=>hw.1) hT (fun _ hw=>(stereoTransition4_mem_cylH4_of_annulus hw).1)
    (fun w hw=>⟨projH4_mem_cylH4.mpr hw.1,by simpa using hw.2⟩)
    (fun w _=>(projH4_stereoTransition4 w).symm)
    (fun w _ hw=>by simp [stereoTransition4,hw]) (fun w _=>by simp [stereoTransition4])
    (fun w _=>stereo_shift_v w) ((hN.matrix b hb s R).mono fun _ hw=>hw.1) hcoeff hz
  intro t ht
  refine ⟨rayToZ4_mem_cylH4 (by norm_num) ht hz.1,?_⟩
  simpa [rayToZ4_eq_mkVec4] using hz.2

end TruthMines.SubextremalKerrHorizonGluing.Correction
