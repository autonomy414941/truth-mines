module

public import TruthMines.Results.SubextremalKerrHorizonGluing.GeneralBackwardOptics

/-!
# Coordinate covariance of arbitrary terminal optical data
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics

open Superposition Collar Correction Pulse TruthMines.BlackHoleUniqueness

theorem RadiusMotion.stereo {a b t : ℝ} {r : ℕ} (hr : 1≤r)
    {Ω L : Vec4→ℝ} {A B : Fin 3→Vec4→ℝ} {I J Y Z : Vec4→Fin 2→ℝ}
    (hY : RadiusMotion a b t r Ω (A 0) (A 1) (A 2) I Y)
    (hZ : RadiusMotion a b t r L (B 0) (B 1) (B 2) J Z)
    (ht : t∈Ioo a b)
    (hΩ : ContDiffOn ℝ 1 Ω (cylH4 a b)) (hL : ContDiffOn ℝ 1 L (cylH4 a b))
    (hA : ∀ i,ContDiffOn ℝ 1 (A i) (cylH4 a b))
    (hB : ∀ i,ContDiffOn ℝ 1 (B i) (cylH4 a b))
    (hΩp : ∀ z∈cylH4 a b,0<Ω z)
    (hAd : ∀ z∈cylH4 a b,0<angularDet (fun i=>A i z))
    (hBd : ∀ z∈cylH4 a b,0<angularDet (fun i=>B i z))
    (hLap : ∀ z∈annulusCylH4 a b (1/4),Ω z=L (stereoTransition4 z))
    (hAng : ∀ z∈annulusCylH4 a b (1/4),pullAngular (angle z) (fun i=>B i (stereoTransition4 z))=fun i=>A i z)
    (hI : ∀ w∈annulusCylH4 a b (1/4),w 0=0→w 1=t→
      I (mkVec4 0 t (w 2) (w 3))=J (mkVec4 0 t (stereoTransition4 w 2) (stereoTransition4 w 3)))
    {z : Vec4} (hz : z∈annulusCylH4 a b (1/4)) :
    Y z=Z (stereoTransition4 z) := by
  let W:=annulusCylH4 a b (1/4)
  have hT : ContDiffOn ℝ 1 stereoTransition4 W :=
    contDiffOn_stereoTransition4.mono fun _ hz=>ne_of_gt (by linarith [hz.2])
  have hcoeff (w : Vec4) (hw : w∈W) :
      speedCoefficient Ω w=speedCoefficient L (stereoTransition4 w) ∧
      shearCoefficient (A 0) (A 1) (A 2) w=
        shearCoefficient (B 0) (B 1) (B 2) (stereoTransition4 w) := by
    have hw' : stereoTransition4 w∈cylH4 a b := (stereoTransition4_mem_cylH4_of_annulus hw).1
    have hp : 1/4<normSq2 (angle w) := hw.2
    have htd := (hT.contDiffAt ((isOpen_annulusCylH4 _ _ _).mem_nhds hw)).differentiableAt one_ne_zero
    have hΩe : Ω=ᶠ[𝓝 w] fun u=>L (stereoTransition4 u) := by
      filter_upwards [(isOpen_annulusCylH4 _ _ _).mem_nhds hw] with u hu
      exact hLap u hu
    constructor
    · rw [speedCoefficient,speedCoefficient,hLap w hw,pderiv4_eq_of_eventuallyEq hΩe,
        pderiv4_comp_shift (stereo_shift_v w)
          ((hL.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hw')).differentiableAt one_ne_zero) htd]
    · have he : ∀ᶠ u in 𝓝 w,pullAngular (angle u) (fun i=>B i (stereoTransition4 u))=fun i=>A i u := by
        filter_upwards [(isOpen_annulusCylH4 _ _ _).mem_nhds hw] with u hu
        exact hAng u hu
      have hl (i : Fin 3) := ((hA i).contDiffAt ((isOpen_cylH4 _ _).mem_nhds hw.1)).differentiableAt one_ne_zero
      have hm (i : Fin 3) := ((hB i).contDiffAt ((isOpen_cylH4 _ _).mem_nhds hw')).differentiableAt one_ne_zero
      have hder := angular_deriv_stereo hl hm he
      have hsq := angularShearSq_pull (angle w) (m:=fun i=>B i (stereoTransition4 w))
        (v:=fun i=>pderiv4 1 (B i) (stereoTransition4 w)) (by linarith : normSq2 (angle w)≠0)
        (hBd _ hw').ne'
      rw [hAng w hw,hder] at hsq
      have hvec (f : Fin 3→ℝ) : ![f 0,f 1,f 2]=f := by funext j; fin_cases j <;> rfl
      simp only [shearCoefficient,shearSq_as_angular,hvec]
      exact congrArg ((1/8:ℝ)*·) hsq
  apply hY.coordinate_change hr hZ (W:=W) (isOpen_annulusCylH4 _ _ _)
    (fun _ hw=>hw.1) hT (fun _ hw=>(stereoTransition4_mem_cylH4_of_annulus hw).1)
    (fun w hw=>⟨projH4_mem_cylH4.mpr hw.1,by simpa using hw.2⟩)
    (fun w _=>(projH4_stereoTransition4 w).symm)
    (fun w _ hw=>by simp [stereoTransition4,hw]) (fun w _=>by simp [stereoTransition4])
    (fun w _=>stereo_shift_v w) (((radiusMatrix_reg (r:=0) hΩ (hA 0) (hA 1)
      (hA 2) hΩp hAd).continuousOn).mono fun _ hw=>hw.1) hcoeff hI hz
  intro u hu
  refine ⟨rayToZ4_mem_cylH4 ht hu hz.1,?_⟩
  simpa [rayToZ4_eq_mkVec4] using hz.2

theorem RadiusMotion.turn {a b t : ℝ} {r : ℕ} (hr : 1≤r)
    {Ω : Vec4→ℝ} {A : Fin 3→Vec4→ℝ} {I Y : Vec4→Fin 2→ℝ}
    (hY : RadiusMotion a b t r Ω (A 0) (A 1) (A 2) I Y)
    (ht : t∈Ioo a b)
    (hΩ : ContDiffOn ℝ 1 Ω (cylH4 a b))
    (hA : ∀ i,ContDiffOn ℝ 1 (A i) (cylH4 a b))
    (hΩp : ∀ z∈cylH4 a b,0<Ω z)
    (hAd : ∀ z∈cylH4 a b,0<angularDet (fun i=>A i z))
    (hLap : ∀ z∈cylH4 a b,Ω (halfTurnPolar4 z)=Ω z)
    (hAng : ∀ z∈cylH4 a b,∀ i,A i (halfTurnPolar4 z)=A i z)
    (hI : ∀ w∈cylH4 a b,w 0=0→w 1=t→
      I (mkVec4 0 t (w 2) (w 3))=I (mkVec4 0 t (halfTurnPolar4 w 2) (halfTurnPolar4 w 3)))
    {z : Vec4} (hz : z∈cylH4 a b) :
    Y (halfTurnPolar4 z)=Y z := by
  let W:=cylH4 a b
  have hT : ContDiffOn ℝ 1 halfTurnPolar4 W := contDiff_halfTurnPolar4.contDiffOn
  have hcoeff (w : Vec4) (hw : w∈W) :
      speedCoefficient Ω w=speedCoefficient Ω (halfTurnPolar4 w) ∧
      shearCoefficient (A 0) (A 1) (A 2) w=shearCoefficient (A 0) (A 1) (A 2) (halfTurnPolar4 w) := by
    have hw' : halfTurnPolar4 w∈W := halfTurnPolar4_mem_cylH4.mpr hw
    have htd := (hT.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hw)).differentiableAt one_ne_zero
    have he : Ω=ᶠ[𝓝 w] fun u=>Ω (halfTurnPolar4 u) := by
      filter_upwards [(isOpen_cylH4 _ _).mem_nhds hw] with u hu
      exact (hLap u hu).symm
    have hx (i : Fin 3) : A i=ᶠ[𝓝 w] fun u=>A i (halfTurnPolar4 u) := by
      filter_upwards [(isOpen_cylH4 _ _).mem_nhds hw] with u hu
      exact (hAng u hu i).symm
    have hd (i : Fin 3) : pderiv4 1 (A i) w=pderiv4 1 (A i) (halfTurnPolar4 w) := by
      rw [pderiv4_eq_of_eventuallyEq (hx i),pderiv4_comp_shift (turn_shift_v w)
        (((hA i).contDiffAt ((isOpen_cylH4 _ _).mem_nhds hw')).differentiableAt one_ne_zero) htd]
    have hv (i : Fin 3) : A i w=A i (halfTurnPolar4 w) := (hx i).self_of_nhds
    constructor
    · unfold speedCoefficient
      rw [he.self_of_nhds,pderiv4_eq_of_eventuallyEq he,
        pderiv4_comp_shift (turn_shift_v w)
          ((hΩ.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hw')).differentiableAt one_ne_zero) htd]
    · simp only [shearCoefficient,sphereMetricVShearSq4,hd,hv]
  symm
  apply hY.coordinate_change hr hY (W:=W) (isOpen_cylH4 _ _) Subset.rfl hT
    (fun _ hw=>halfTurnPolar4_mem_cylH4.mpr hw) (fun _ hw=>projH4_mem_cylH4.mpr hw)
    (fun w _=>(projH4_halfTurnPolar4 w).symm) (fun w _ hw=>by simp [halfTurnPolar4,hw])
    (fun w _=>by simp [halfTurnPolar4]) (fun w _=>turn_shift_v w)
    (radiusMatrix_reg (r:=0) hΩ (hA 0) (hA 1) (hA 2) hΩp hAd).continuousOn hcoeff hI hz
  exact fun u hu=>rayToZ4_mem_cylH4 ht hu hz

end TruthMines.SubextremalKerrHorizonGluing.Optics
