module

public import TruthMines.Results.SubextremalKerrHorizonGluing.WindowImpulseIntegral
public import TruthMines.Results.SubextremalKerrHorizonGluing.TorsionInverse

/-!
# First-order torsion control with an exact scalar remainder

A single compact nonzero-moment polarized pulse produces the weighted
divergence of its trace-free amplitude, together with the gradient of
its square. Unlike a rotation-only construction, this directly uses
the genuine one-derivative-gaining planar Poisson right inverse.
-/
@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse.Waveform

lemma mix_zero_right (f g : Waveform) (a : ℝ) : mix f g a 0=f.scale a := by
  apply same
  intro t
  simp [mix,scale,add]

lemma diff_scale (f : Waveform) (a : ℝ) : (f.scale a).diff=f.diff.scale a := by
  apply same
  intro t
  exact ((f.derivative t).const_mul a).deriv

lemma flux_scalars (f g : Waveform) (a b : ℝ) :
    flux (f.scale a) (g.scale b)=a*b*flux f g := by
  unfold flux
  simp only [diff_scale,pair_scale]
  rw [pair_symm (-1) (f.diff.scale a) g,pair_scale,pair_symm (-1) g f.diff,
    pair_symm (-1) (f.diff.scale a) g.diff,pair_scale,pair_symm (-1) g.diff f.diff]
  ring

end TruthMines.SubextremalKerrHorizonGluing.Pulse.Waveform

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Pulse TruthMines.BlackHoleUniqueness

def singlePulse (f : Waveform) (A : Pt2→ℝ) (o : ℝ) :=
  mixedPulse f f A (fun _=>0) o

def gain (f : Waveform) (o : ℝ) := Real.exp o*f.L (-1)/2

def scalarFlux (f : Waveform) (o : ℝ) (A : Pt2→ℝ) (p : Pt2) :=
  Real.exp o*Waveform.flux f f*(A p)^2/2

def weightedX (A : Pt2→ℝ) (p : Pt2) :=
  pderivX A p+pderivX roundAreaWeight2 p/roundAreaWeight2 p*A p

def weightedY (A : Pt2→ℝ) (p : Pt2) :=
  pderivY A p+pderivY roundAreaWeight2 p/roundAreaWeight2 p*A p

lemma gain_seed_pos (o : ℝ) : 0<gain Waveform.seed o :=
  div_pos (mul_pos (Real.exp_pos _) (Waveform.seed_pos _)) (by norm_num)

variable {A : Pt2→ℝ} (hA : ContDiff ℝ 2 A)
include hA

lemma scalarFlux_x (f : Waveform) (o : ℝ) (p : Pt2) :
    pderivX (scalarFlux f o A) p=Real.exp o*Waveform.flux f f*A p*pderivX A p := by
  have h := hasDerivAt_pderivX (x:=p.1) (y:=p.2) (hA.differentiable (by norm_num) p)
  have hs : DifferentiableAt ℝ (scalarFlux f o A) p := by
    unfold scalarFlux
    have hC : DifferentiableAt ℝ (fun _ : Pt2=>Real.exp o*Waveform.flux f f/2) p := differentiableAt_const _
    have hQ : DifferentiableAt ℝ (fun q : Pt2=>A q^2) p := (hA.differentiable (by norm_num) p).pow 2
    convert hC.fun_mul hQ using 1
    funext q; ring
  apply (hasDerivAt_pderivX hs).unique
  convert (((h.pow 2).const_mul (Real.exp o*Waveform.flux f f)).div_const (2:ℝ)) using 1
  · funext t; unfold scalarFlux; simp
  · ring

lemma scalarFlux_y (f : Waveform) (o : ℝ) (p : Pt2) :
    pderivY (scalarFlux f o A) p=Real.exp o*Waveform.flux f f*A p*pderivY A p := by
  have h := hasDerivAt_pderivY (x:=p.1) (y:=p.2) (hA.differentiable (by norm_num) p)
  have hs : DifferentiableAt ℝ (scalarFlux f o A) p := by
    unfold scalarFlux
    have hC : DifferentiableAt ℝ (fun _ : Pt2=>Real.exp o*Waveform.flux f f/2) p := differentiableAt_const _
    have hQ : DifferentiableAt ℝ (fun q : Pt2=>A q^2) p := (hA.differentiable (by norm_num) p).pow 2
    convert hC.fun_mul hQ using 1
    funext q; ring
  apply (hasDerivAt_pderivY hs).unique
  convert (((h.pow 2).const_mul (Real.exp o*Waveform.flux f f)).div_const (2:ℝ)) using 1
  · funext t; unfold scalarFlux; simp
  · ring

theorem singleImpulse (f : Waveform) (o : ℝ) (p : Pt2) (i : Fin 4) (hi : i=2 ∨ i=3) (α β : ℝ) :
    (∫ t in (-(1/4):ℝ)..1/4,impulse (singlePulse f A o) i α β (windowPoint o t p))=
      gain f o*(α*weightedX A p+β*weightedY A p)+
        (if i=2 then pderivX (scalarFlux f o A) p else pderivY (scalarFlux f o A) p) := by
  unfold singlePulse
  rw [impulse_integral_full hA contDiff_const f f o p i hi α β]
  simp only [pderivX_const,pderivY_const,Waveform.mix_zero_right,Waveform.L_scale]
  rcases hi with rfl|rfl
  · simp only [↓reduceIte,Waveform.flux_scalars,scalarFlux_x hA]
    unfold gain weightedX weightedY
    ring
  · simp only [show (3:Fin 4)≠2 by decide,↓reduceIte,Waveform.flux_scalars,scalarFlux_y hA]
    unfold gain weightedX weightedY
    ring

theorem singleGradient_x (E : Polarization) (Ω : Vec4→ℝ) (f : Waveform) (o : ℝ) (p : Pt2)
    (hΩ : ∀ t∈uIcc (-(1/4):ℝ) (1/4),
      (E.window Ω (singlePulse f A o)).logD 1=ᶠ[𝓝 (windowPoint o t p)] expense (singlePulse f A o)) :
    let U := E.window Ω (singlePulse f A o)
    (∫ t in (-(1/4):ℝ)..1/4,U.gradient density 2 (U.xx 1) (U.yx 1) (windowPoint o t p))=
      gain f o*(E.x*weightedX A p+E.y*weightedY A p)+pderivX (scalarFlux f o A) p := by
  intro U
  have he (t : ℝ) (ht : t∈uIcc (-(1/4):ℝ) (1/4)) : U.gradient density 2 (U.xx 1) (U.yx 1) (windowPoint o t p)=
      impulse (singlePulse f A o) 2 E.x E.y (windowPoint o t p) :=
    E.gradient_x ((mixedPulse_smooth f f hA contDiff_const o).contDiffAt)
      (hΩ t ht)
  rw [intervalIntegral.integral_congr he]
  simpa using singleImpulse hA f o p 2 (Or.inl rfl) E.x E.y

theorem singleGradient_y (E : Polarization) (Ω : Vec4→ℝ) (f : Waveform) (o : ℝ) (p : Pt2)
    (hΩ : ∀ t∈uIcc (-(1/4):ℝ) (1/4),
      (E.window Ω (singlePulse f A o)).logD 1=ᶠ[𝓝 (windowPoint o t p)] expense (singlePulse f A o)) :
    let U := E.window Ω (singlePulse f A o)
    (∫ t in (-(1/4):ℝ)..1/4,U.gradient density 3 (U.xy 1) (U.yy 1) (windowPoint o t p))=
      gain f o*(E.y*weightedX A p-E.x*weightedY A p)+pderivY (scalarFlux f o A) p := by
  intro U
  have he (t : ℝ) (ht : t∈uIcc (-(1/4):ℝ) (1/4)) : U.gradient density 3 (U.xy 1) (U.yy 1) (windowPoint o t p)=
      impulse (singlePulse f A o) 3 E.y (-E.x) (windowPoint o t p) :=
    E.gradient_y ((mixedPulse_smooth f f hA contDiff_const o).contDiffAt)
      (hΩ t ht)
  rw [intervalIntegral.integral_congr he]
  have h := singleImpulse hA f o p 3 (Or.inr rfl) E.y (-E.x)
  rw [if_neg (by decide : (3:Fin 4)≠2)] at h
  rw [h]
  ring

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
