module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrPulseSeed

/-!
# Uniformly admissible nonlinear Kerr angular controls

The reference Kerr block has a positive lower eigenvalue margin on
both complete stereographic disks. The full nonlinear Sobolev family
therefore has positive lapse, positive first principal minor and
strictly positive angular determinant on a common neighborhood of
the origin in the control space.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff TruthMines.SubextremalKerrHorizonGluing.Correction

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch}
    {s : ℕ} {f : Field X}

lemma Rep.freezeControl (h : Rep P s f) : Rep P s (fun (_ : X) z=>f 0 z) := by
  obtain ⟨U,hU,he⟩ := h
  refine ⟨fun q=>U (0,q.2),hU.comp (contDiff_const.prodMk contDiff_snd),?_⟩
  apply near_iff.mpr
  exact Eventually.of_forall fun _ z hz=>(near_iff.mp he).self_of_nhds z hz

end TruthMines.SubextremalKerrHorizonGluing.Collar

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Superposition TruthMines.BlackHoleUniqueness Collar Pulse Optics

private lemma chart_margin {f : Pt2→ℝ} (hf : Continuous f) (hp : ∀ p,0<f p) :
    ∃ d>0,∀ p,normSq2 p<4 → 2*d≤f p := by
  let K := Icc (-2:ℝ) 2 ×ˢ Icc (-2:ℝ) 2
  have hn : K.Nonempty := ⟨(0,0),by norm_num [K]⟩
  obtain ⟨p,hpK,hmin⟩ := ((isCompact_Icc : IsCompact (Icc (-2:ℝ) 2)).prod
    (isCompact_Icc : IsCompact (Icc (-2:ℝ) 2))).exists_isMinOn hn hf.continuousOn
  refine ⟨f p/2,half_pos (hp p),?_⟩
  intro q hq
  have hqK : q∈K := mem_box2_of_normSq2_le_four hq.le
  have h : f p≤f q := hmin hqK
  linarith

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (b : ℝ) (hb : |b|<1) (s : ℕ) (c : Bool)
variable (R : X →L[ℝ] Potentials (s+8))

lemma rawArea_zero (z : Vec4) :
    area (fun x : Correction.State X s=>rawAngular b hb s c R x 0)
      (fun x=>rawAngular b hb s c R x 1) (fun x=>rawAngular b hb s c R x 2) 0 z=
      referenceDet b z := by
  simp only [area,rawAngular_zero,referenceDet]
  change unitKerrHorG22 b (angle z)*unitKerrHorG33 b (angle z)-(unitKerrHorG23 b (angle z))^2=unitKerrHorDet b (angle z)
  exact unitKerrHor_det_eq b (angle z)

include hb R in
lemma referenceDet_rep :
    Rep (Collar.center c) (s+1) (fun (_ : Correction.State X s) z=>referenceDet b z) := by
  have h₁ := (rawAngular_rep (X:=X) b hb s c R 0).freezeControl
  have h₂ := (rawAngular_rep (X:=X) b hb s c R 1).freezeControl
  have h₃ := (rawAngular_rep (X:=X) b hb s c R 2).freezeControl
  apply ((h₁.mul h₃).sub h₂.squared).congr
  exact Eventually.of_forall fun q=>rawArea_zero (X:=X) b hb s c R q.2

lemma referenceDet_margin : ∃ d>0,∀ z∈(Collar.center c).face,2*d≤referenceDet b z := by
  obtain ⟨h₁,h₂,h₃⟩ := contDiff_unitKerrHorG b
  have he : unitKerrHorDet b=fun p=>unitKerrHorG22 b p*unitKerrHorG33 b p-(unitKerrHorG23 b p)^2 :=
    funext fun p=>(unitKerrHor_det_eq b p).symm
  have hc : Continuous (unitKerrHorDet b) := by
    rw [he]
    exact (h₁.continuous.mul h₃.continuous).sub (h₂.continuous.pow 2)
  obtain ⟨d,hd,h⟩ := chart_margin hc (unitKerrHorDet_pos b)
  exact ⟨d,hd,fun z hz=>h (angle z) hz.1.2⟩

lemma rawAngular_margin : ∃ d>0,∀ z∈(Collar.center c).face,
    2*d≤rawAngular b hb s c R (0:Correction.State X s) 0 z := by
  obtain ⟨d,hd,h⟩ := chart_margin (contDiff_unitKerrHorG b).1.continuous (unitKerrHorG22_pos b)
  refine ⟨d,hd,fun z hz=>?_⟩
  rw [rawAngular_zero]
  exact h (angle z) hz.1.2

lemma pulseLapse_lower :
    Lower (Collar.center c) (pulseLapse b hb s c : Correction.State X s→Vec4→ℝ) := by
  let d := Real.exp (-unitKerrKappa b/4)/2
  apply (pulseLapse_rep (X:=X) b hb s c).lower_of_base
    (d:=d) (by norm_num [Collar.center]) (half_pos (Real.exp_pos _))
  intro z hz
  rw [pulseLapse_zero]
  change 2*(Real.exp (-unitKerrKappa b/4)/2)≤Real.exp ((1/2:ℝ)*unitKerrKappa b*(z 1-1))
  have hh : 2*(Real.exp (-unitKerrKappa b/4)/2)=Real.exp (-unitKerrKappa b/4) := by ring
  rw [hh]
  apply Real.exp_le_exp.mpr
  have hκ := unitKerrKappa_pos hb
  have hv : (1/2:ℝ)<z 1 := hz.1.1.1
  nlinarith [mul_nonneg hκ.le (sub_nonneg.mpr hv.le)]

theorem pulseAngular_seed :
    Seed (Collar.center c) (s+1)
      (pulseLapse b hb s c : Correction.State X s→Vec4→ℝ)
      (fun x=>pulseAngular b hb s c R x 0)
      (fun x=>pulseAngular b hb s c R x 1)
      (fun x=>pulseAngular b hb s c R x 2) := by
  have h₁ := rawAngular_rep (X:=X) b hb s c R 0
  have h₂ := rawAngular_rep (X:=X) b hb s c R 1
  have h₃ := rawAngular_rep (X:=X) b hb s c R 2
  have hD := referenceDet_rep (X:=X) b hb s c R
  have harea := (h₁.mul h₃).sub h₂.squared
  have hP : (Collar.center c).lo<(Collar.center c).hi := by norm_num [Collar.center]
  obtain ⟨a,ha,ham⟩ := referenceDet_margin b c
  obtain ⟨d,hd,hdm⟩ := rawAngular_margin (X:=X) b hb s c R
  have hDp := hD.lower_of_base hP ha ham
  have hap := harea.lower_of_base hP ha fun z hz=>by
    rw [show rawAngular b hb s c R (0:Correction.State X s) 0 z*
      rawAngular b hb s c R 0 2 z-(rawAngular b hb s c R 0 1 z)^2=referenceDet b z from
        rawArea_zero (X:=X) b hb s c R z]
    exact ham z hz
  exact normalizedAngular_seed hP (pulseLapse_rep (X:=X) b hb s c)
    (pulseLapse_lower (X:=X) b hb s c) hD h₁ h₂ h₃ hDp hap hd
    (fun z _=>(rawArea_zero (X:=X) b hb s c R z).symm) hdm

end TruthMines.SubextremalKerrHorizonGluing.Correction
