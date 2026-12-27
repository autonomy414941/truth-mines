module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PolarizedTorsionMemory

/-!
# Two-quadrature polarization controls

A zero weighted moment and its time derivative give an exact force
proportional to the solved coefficient times a fixed gradient, plus
the gradients of two scalar quadratic fluxes. Their optical costs
have no mixed term.
-/
@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Pulse TruthMines.BlackHoleUniqueness

def quadGain (o : ℝ) := Real.exp o*Waveform.flux Waveform.loop Waveform.loop

lemma quadGain_pos (o : ℝ) : 0<quadGain o :=
  mul_pos (Real.exp_pos _) Waveform.flux_pos

lemma loop_diff_zero : Waveform.loop.diff.L (-1)=0 := by
  rw [Waveform.L_diff,Waveform.loop_zero,mul_zero]

def quadPotential (o : ℝ) (A B : Pt2→ℝ) (p : Pt2) :=
  scalarFlux Waveform.loop o A p+scalarFlux Waveform.loop.diff o B p

variable {A B : Pt2→ℝ} (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)

include hA hB

lemma quadPotential_x (o : ℝ) (p : Pt2) :
    pderivX (quadPotential o A B) p=
      Real.exp o*Waveform.flux Waveform.loop Waveform.loop*A p*pderivX A p+
      Real.exp o*Waveform.flux Waveform.loop.diff Waveform.loop.diff*B p*pderivX B p := by
  have h₁ : DifferentiableAt ℝ (scalarFlux Waveform.loop o A) p := by
    unfold scalarFlux
    have hd : DifferentiableAt ℝ (fun q : Pt2=>A q^2) p := (hA.differentiable (by norm_num) p).pow 2
    have hc : DifferentiableAt ℝ (fun _ : Pt2=>Real.exp o*Waveform.flux Waveform.loop Waveform.loop/2) p := differentiableAt_const _
    convert hc.fun_mul hd using 1
    funext q; ring
  have h₂ : DifferentiableAt ℝ (scalarFlux Waveform.loop.diff o B) p := by
    unfold scalarFlux
    have hd : DifferentiableAt ℝ (fun q : Pt2=>B q^2) p := (hB.differentiable (by norm_num) p).pow 2
    have hc : DifferentiableAt ℝ (fun _ : Pt2=>Real.exp o*Waveform.flux Waveform.loop.diff Waveform.loop.diff/2) p := differentiableAt_const _
    convert hc.fun_mul hd using 1
    funext q; ring
  unfold quadPotential
  rw [pderivX_add h₁ h₂,scalarFlux_x hA,scalarFlux_x hB]

lemma quadPotential_y (o : ℝ) (p : Pt2) :
    pderivY (quadPotential o A B) p=
      Real.exp o*Waveform.flux Waveform.loop Waveform.loop*A p*pderivY A p+
      Real.exp o*Waveform.flux Waveform.loop.diff Waveform.loop.diff*B p*pderivY B p := by
  have h₁ : DifferentiableAt ℝ (scalarFlux Waveform.loop o A) p := by
    unfold scalarFlux
    have hd : DifferentiableAt ℝ (fun q : Pt2=>A q^2) p := (hA.differentiable (by norm_num) p).pow 2
    have hc : DifferentiableAt ℝ (fun _ : Pt2=>Real.exp o*Waveform.flux Waveform.loop Waveform.loop/2) p := differentiableAt_const _
    convert hc.fun_mul hd using 1
    funext q; ring
  have h₂ : DifferentiableAt ℝ (scalarFlux Waveform.loop.diff o B) p := by
    unfold scalarFlux
    have hd : DifferentiableAt ℝ (fun q : Pt2=>B q^2) p := (hB.differentiable (by norm_num) p).pow 2
    have hc : DifferentiableAt ℝ (fun _ : Pt2=>Real.exp o*Waveform.flux Waveform.loop.diff Waveform.loop.diff/2) p := differentiableAt_const _
    convert hc.fun_mul hd using 1
    funext q; ring
  unfold quadPotential
  rw [pderivY_add h₁ h₂,scalarFlux_y hA,scalarFlux_y hB]

theorem quadratureGradient_x (E : Polarization) (Ω : Vec4→ℝ) (o : ℝ) (p : Pt2)
    (hΩ : ∀ t∈uIcc (-(1/4):ℝ) (1/4),
      (E.window Ω (mixedPulse Waveform.loop Waveform.loop.diff A B o)).logD 1=ᶠ[𝓝 (windowPoint o t p)]
      expense (mixedPulse Waveform.loop Waveform.loop.diff A B o)) :
    let U := E.window Ω (mixedPulse Waveform.loop Waveform.loop.diff A B o)
    (∫ t in (-(1/4):ℝ)..1/4,U.gradient density 2 (U.xx 1) (U.yx 1) (windowPoint o t p))=
      -quadGain o*B p*pderivX A p+pderivX (quadPotential o A B) p := by
  dsimp only
  rw [gradient_integral_x hA hB E Ω Waveform.loop Waveform.loop.diff Waveform.loop_zero loop_diff_zero o p hΩ,
    Waveform.quadrature_flux,quadPotential_x hA hB]
  unfold quadGain
  ring

theorem quadratureGradient_y (E : Polarization) (Ω : Vec4→ℝ) (o : ℝ) (p : Pt2)
    (hΩ : ∀ t∈uIcc (-(1/4):ℝ) (1/4),
      (E.window Ω (mixedPulse Waveform.loop Waveform.loop.diff A B o)).logD 1=ᶠ[𝓝 (windowPoint o t p)]
      expense (mixedPulse Waveform.loop Waveform.loop.diff A B o)) :
    let U := E.window Ω (mixedPulse Waveform.loop Waveform.loop.diff A B o)
    (∫ t in (-(1/4):ℝ)..1/4,U.gradient density 3 (U.xy 1) (U.yy 1) (windowPoint o t p))=
      -quadGain o*B p*pderivY A p+pderivY (quadPotential o A B) p := by
  dsimp only
  rw [gradient_integral_y hA hB E Ω Waveform.loop Waveform.loop.diff Waveform.loop_zero loop_diff_zero o p hΩ,
    Waveform.quadrature_flux,quadPotential_y hA hB]
  unfold quadGain
  ring

/-- The true additional logarithmic-lapse expense of a mixed window. -/
theorem expense_cost (f g : Waveform) (o : ℝ) (p : Pt2) :
    (∫ t in (-(1/4):ℝ)..1/4,(expense (mixedPulse f g A B o) (windowPoint o t p)-1/4))=
      Waveform.cost (Waveform.mix f g (A p) (B p)) (Waveform.mix f g (A p) (B p)) := by
  unfold Waveform.cost Waveform.pair Waveform.L
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  unfold expense
  rw [mixedPulse_time f g hA hB]
  simp [mixedPulse,windowPoint,Waveform.pair,Waveform.prod,Waveform.mix_diff]
  ring

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
