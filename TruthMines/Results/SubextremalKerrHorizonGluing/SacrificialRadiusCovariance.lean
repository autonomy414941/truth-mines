module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SacrificialRadius

/-!
# A single positive entrance radius and speed on the two-chart sphere
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

variable {s : ℕ} (pack : WindowPack ℝ s 2) (b : ℝ)

theorem sacRadius_stereo (h : ∀ i,(pack.W i).A 0=0 ∧ (pack.W i).B 0=0)
    {κ : ℝ} (hκ : 0≤κ) (c : Bool) :
    ∀ᶠ x : ℝ in 𝓝 0,∀ z∈annulusCylH4 17 21 (1/4),
      sacRadius pack b κ c x z=sacRadius pack b κ (!c) x (stereoTransition4 z) := by
  filter_upwards [sacRadius_solution pack b h hκ c,sacRadius_solution pack b h hκ (!c),
    sacRegular pack b h hκ c (k:=1) (by omega),sacRegular pack b h hκ (!c) (k:=1) (by omega),
    sacPositive pack b h hκ c,sacPositive pack b h hκ (!c),
    near_iff.mp (sacRaw_lower pack b h (!c)).pos] with x hY hZ hN hS hNp hSp hraw
  let W:=annulusCylH4 17 21 (1/4)
  have hT : ContDiffOn ℝ 1 stereoTransition4 W :=
    contDiffOn_stereoTransition4.mono fun _ hz=>ne_of_gt (by linarith [hz.2])
  have hcoeff (z : Vec4) (hz : z∈W) :
      speedCoefficient (sacLapse κ) z=speedCoefficient (sacLapse κ) (stereoTransition4 z) ∧
      shearCoefficient (sacAngular pack b c x 0) (sacAngular pack b c x 1) (sacAngular pack b c x 2) z=
        shearCoefficient (sacAngular pack b (!c) x 0) (sacAngular pack b (!c) x 1)
          (sacAngular pack b (!c) x 2) (stereoTransition4 z) := by
    have hs' : stereoTransition4 z∈cylH4 17 21 := (stereoTransition4_mem_cylH4_of_annulus hz).1
    have hp : 1/4<normSq2 (angle z) := hz.2
    have htd := (hT.contDiffAt ((isOpen_annulusCylH4 _ _ _).mem_nhds hz)).differentiableAt one_ne_zero
    have hΩ : sacLapse κ z=sacLapse κ (stereoTransition4 z) := by simp [sacLapse,stereoTransition4]
    have hΩe : sacLapse κ=ᶠ[𝓝 z] fun w=>sacLapse κ (stereoTransition4 w) :=
      Eventually.of_forall fun w=>by simp [sacLapse,stereoTransition4]
    constructor
    · rw [speedCoefficient,speedCoefficient,hΩ,pderiv4_eq_of_eventuallyEq hΩe,
        pderiv4_comp_shift (stereo_shift_v z)
          ((hS.1.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hs')).differentiableAt one_ne_zero) htd]
    · let M:=sacAngular pack b (!c) x
      let L:=sacAngular pack b c x
      have hcov (w : Vec4) (hw : w∈W) :
          pullAngular (angle w) (fun i=>M i (stereoTransition4 w))=fun i=>L i w := by
        have hw' : stereoTransition4 w∈cylH4 17 21 :=
          (stereoTransition4_mem_cylH4_of_annulus hw).1
        have hp' : normSq2 (angle w)≠0 := by have := hw.2; change 1/4<normSq2 (angle w) at this; linarith
        have hr := hraw (projH4 (stereoTransition4 w)) (Patch.project (P:=sacPatch (!c)) hw')
        rw [sacRaw_proj] at hr
        exact sacAngular_stereo pack b c x hp' hr.ne'
      have he : ∀ᶠ w in 𝓝 z,pullAngular (angle w) (fun i=>M i (stereoTransition4 w))=fun i=>L i w := by
        filter_upwards [(isOpen_annulusCylH4 _ _ _).mem_nhds hz] with w hw
        exact hcov w hw
      have hl (i : Fin 3) := ((hN.2 i).contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz.1)).differentiableAt one_ne_zero
      have hm (i : Fin 3) := ((hS.2 i).contDiffAt ((isOpen_cylH4 _ _).mem_nhds hs')).differentiableAt one_ne_zero
      have hder := angular_deriv_stereo hl hm he
      have hdet : angularDet (fun i=>M i (stereoTransition4 z))≠0 := (hSp.2 _ hs').ne'
      have hsq := angularShearSq_pull (angle z) (m:=fun i=>M i (stereoTransition4 z))
        (v:=fun i=>pderiv4 1 (M i) (stereoTransition4 z)) (by linarith : normSq2 (angle z)≠0) hdet
      rw [hcov z hz,hder] at hsq
      have hvec (f : Fin 3→ℝ) : ![f 0,f 1,f 2]=f := by funext j; fin_cases j <;> rfl
      simp only [shearCoefficient,shearSq_as_angular,hvec]
      exact congrArg ((1/8:ℝ)*·) hsq
  intro z hz
  apply hY.coordinate_change (by omega) hZ (W:=W) (isOpen_annulusCylH4 _ _ _)
    (fun _ hw=>hw.1) hT (fun _ hw=>(stereoTransition4_mem_cylH4_of_annulus hw).1)
    (fun w hw=>⟨projH4_mem_cylH4.mpr hw.1,by simpa using hw.2⟩)
    (fun w _=>(projH4_stereoTransition4 w).symm)
    (fun w _ hw=>by simp [stereoTransition4,hw]) (fun w _=>by simp [stereoTransition4])
    (fun w _=>stereo_shift_v w) (((radiusMatrix_reg (r:=0) hN.1 (hN.2 0) (hN.2 1)
      (hN.2 2) (fun _ _=>Real.exp_pos _) hNp.2).continuousOn).mono fun _ hw=>hw.1) hcoeff hz
  intro t ht
  refine ⟨rayToZ4_mem_cylH4 (by norm_num) ht hz.1,?_⟩
  simpa [rayToZ4_eq_mkVec4] using hz.2

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
