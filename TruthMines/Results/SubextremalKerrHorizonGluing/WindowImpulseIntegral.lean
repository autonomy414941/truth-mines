module

public import TruthMines.Results.SubextremalKerrHorizonGluing.WindowExactQuadrature

/-!
# Integration of the actual nonlinear polarized angular constraint

For a genuine window satisfying the optical lapse equation, compact
quadrature waveforms of zero weighted mean eliminate all linear
divergence terms. The surviving integral equals the exact nonlinear
weighted flux, separately for both physical covector components.
-/
@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Pulse TruthMines.BlackHoleUniqueness

def windowPoint (o t : ℝ) (p : Pt2) := mkVec4 0 (o+t) p.1 p.2

lemma volumeD_x (z : Vec4) : volumeD 2 z =
    pderivX roundAreaWeight2 (z 2,z 3)/roundAreaWeight2 (z 2,z 3) := by
  unfold volumeD
  rw [show roundWeight4=liftPt2_4 roundAreaWeight2 from rfl,
    pderiv4_two_liftPt2_4 contDiff_roundAreaWeight2]
  rfl

lemma volumeD_y (z : Vec4) : volumeD 3 z =
    pderivY roundAreaWeight2 (z 2,z 3)/roundAreaWeight2 (z 2,z 3) := by
  unfold volumeD
  rw [show roundWeight4=liftPt2_4 roundAreaWeight2 from rfl,
    pderiv4_three_liftPt2_4 contDiff_roundAreaWeight2]
  rfl

variable {a b : Pt2→ℝ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)

include ha hb

theorem impulse_integral_full (f g : Waveform)
    (o : ℝ) (p : Pt2) (i : Fin 4) (hi : i=2 ∨ i=3) (α β : ℝ) :
    let ρ := mixedPulse f g a b o
    let u := Waveform.mix f g (a p) (b p)
    let vx := Waveform.mix f g (pderivX a p) (pderivX b p)
    let vy := Waveform.mix f g (pderivY a p) (pderivY b p)
    (∫ t in (-(1/4):ℝ)..1/4,impulse ρ i α β (windowPoint o t p))=
      Real.exp o*(Waveform.flux u (if i=2 then vx else vy)+
        α/2*(vx.L (-1)+pderivX roundAreaWeight2 p/roundAreaWeight2 p*u.L (-1))+
        β/2*(vy.L (-1)+pderivY roundAreaWeight2 p/roundAreaWeight2 p*u.L (-1))) := by
  let ρ := mixedPulse f g a b o
  let u := Waveform.mix f g (a p) (b p)
  let vx := Waveform.mix f g (pderivX a p) (pderivX b p)
  let vy := Waveform.mix f g (pderivY a p) (pderivY b p)
  let v := if i=2 then vx else vy
  let X := pderivX roundAreaWeight2 p/roundAreaWeight2 p
  let Y := pderivY roundAreaWeight2 p/roundAreaWeight2 p
  have hv (t : ℝ) : pderiv4 1 ρ (windowPoint o t p)=u.diff t := by
    rw [show ρ=mixedPulse f g a b o from rfl,mixedPulse_time f g ha hb,
      Waveform.mix_diff]
    simp [mixedPulse,windowPoint,u]
  have hx (t : ℝ) : pderiv4 2 ρ (windowPoint o t p)=vx t := by
    rw [show ρ=mixedPulse f g a b o from rfl,mixedPulse_angle f g ha hb _ _ 2 (by decide),
      show pderiv4 2 (liftPt2_4 a)=liftPt2_4 (pderivX a) from funext fun z=>(pderiv4_two_three_liftPt2_of_diff (ha.differentiable (by norm_num)) z).1,show pderiv4 2 (liftPt2_4 b)=liftPt2_4 (pderivX b) from funext fun z=>(pderiv4_two_three_liftPt2_of_diff (hb.differentiable (by norm_num)) z).1]
    simp [windowPoint,vx,liftPt2_4]
  have hy (t : ℝ) : pderiv4 3 ρ (windowPoint o t p)=vy t := by
    rw [show ρ=mixedPulse f g a b o from rfl,mixedPulse_angle f g ha hb _ _ 3 (by decide),
      show pderiv4 3 (liftPt2_4 a)=liftPt2_4 (pderivY a) from funext fun z=>(pderiv4_two_three_liftPt2_of_diff (ha.differentiable (by norm_num)) z).2,show pderiv4 3 (liftPt2_4 b)=liftPt2_4 (pderivY b) from funext fun z=>(pderiv4_two_three_liftPt2_of_diff (hb.differentiable (by norm_num)) z).2]
    simp [windowPoint,vy,liftPt2_4]
  have hdX (t : ℝ) : pderiv4 2 (pderiv4 1 ρ) (windowPoint o t p)=vx.diff t := by
    rw [show ρ=mixedPulse f g a b o from rfl,mixedPulse_lateral f g ha hb _ _ 2 (by decide),
      show pderiv4 2 (liftPt2_4 a)=liftPt2_4 (pderivX a) from funext fun z=>(pderiv4_two_three_liftPt2_of_diff (ha.differentiable (by norm_num)) z).1,show pderiv4 2 (liftPt2_4 b)=liftPt2_4 (pderivX b) from funext fun z=>(pderiv4_two_three_liftPt2_of_diff (hb.differentiable (by norm_num)) z).1]
    simp [windowPoint,liftPt2_4,vx,Waveform.mix_diff]
  have hdY (t : ℝ) : pderiv4 3 (pderiv4 1 ρ) (windowPoint o t p)=vy.diff t := by
    rw [show ρ=mixedPulse f g a b o from rfl,mixedPulse_lateral f g ha hb _ _ 3 (by decide),
      show pderiv4 3 (liftPt2_4 a)=liftPt2_4 (pderivY a) from funext fun z=>(pderiv4_two_three_liftPt2_of_diff (ha.differentiable (by norm_num)) z).2,show pderiv4 3 (liftPt2_4 b)=liftPt2_4 (pderivY b) from funext fun z=>(pderiv4_two_three_liftPt2_of_diff (hb.differentiable (by norm_num)) z).2]
    simp [windowPoint,liftPt2_4,vy,Waveform.mix_diff]
  have he (t : ℝ) : impulse ρ i α β (windowPoint o t p)=
      Real.exp o*(Real.exp t/2*
        (u.diff t*(v t+2*v.diff t)-α*(vx.diff t+X*u.diff t)-
          β*(vy.diff t+Y*u.diff t))) := by
    unfold impulse work lateral density
    rw [hv,hdX,hdY,volumeD_x,volumeD_y]
    have hExp : Real.exp ((windowPoint o t p) 1)=Real.exp o*Real.exp t := by
      simp [windowPoint,Real.exp_add]
    rw [hExp]
    rcases hi with rfl|rfl
    · simp only [v,↓reduceIte]
      rw [hx,hdX]
      simp [windowPoint,X,Y]
      ring
    · simp only [v,show (3:Fin 4)≠2 by decide,↓reduceIte]
      rw [hy,hdY]
      simp [windowPoint,X,Y]
      ring
  change (∫ t in (-(1/4):ℝ)..1/4,impulse ρ i α β (windowPoint o t p))=Real.exp o*(Waveform.flux u v+α/2*(vx.L (-1)+X*u.L (-1))+β/2*(vy.L (-1)+Y*u.L (-1)))
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,Waveform.impulse_moment_full]

theorem impulse_integral (f g : Waveform) (hf : f.L (-1)=0) (hg : g.L (-1)=0)
    (o : ℝ) (p : Pt2) (i : Fin 4) (hi : i=2 ∨ i=3) (α β : ℝ) :
    let ρ := mixedPulse f g a b o
    let u := Waveform.mix f g (a p) (b p)
    let vx := Waveform.mix f g (pderivX a p) (pderivX b p)
    let vy := Waveform.mix f g (pderivY a p) (pderivY b p)
    (∫ t in (-(1/4):ℝ)..1/4,impulse ρ i α β (windowPoint o t p))=
      Real.exp o*Waveform.flux u (if i=2 then vx else vy) := by
  dsimp only
  rw [impulse_integral_full ha hb f g o p i hi α β]
  rw [Waveform.mix_zero_moment hf hg,Waveform.mix_zero_moment hf hg,Waveform.mix_zero_moment hf hg]
  ring

theorem gradient_integral_x (E : Polarization) (Ω : Vec4→ℝ)
    (f g : Waveform) (hf : f.L (-1)=0) (hg : g.L (-1)=0) (o : ℝ) (p : Pt2)
    (hΩ : ∀ t∈uIcc (-(1/4):ℝ) (1/4),
      (E.window Ω (mixedPulse f g a b o)).logD 1=ᶠ[𝓝 (windowPoint o t p)] expense (mixedPulse f g a b o)) :
    let ρ := mixedPulse f g a b o
    let A := E.window Ω ρ
    (∫ t in (-(1/4):ℝ)..1/4,A.gradient density 2 (A.xx 1) (A.yx 1) (windowPoint o t p))=
      Real.exp o*Waveform.flux (Waveform.mix f g (a p) (b p))
        (Waveform.mix f g (pderivX a p) (pderivX b p)) := by
  intro ρ A
  have he (t : ℝ) (ht : t∈uIcc (-(1/4):ℝ) (1/4)) : A.gradient density 2 (A.xx 1) (A.yx 1) (windowPoint o t p)=
      impulse ρ 2 E.x E.y (windowPoint o t p) :=
    E.gradient_x ((mixedPulse_smooth f g ha hb o).contDiffAt)
      (hΩ t ht)
  rw [intervalIntegral.integral_congr he]
  simpa using impulse_integral ha hb f g hf hg o p 2 (Or.inl rfl) E.x E.y

theorem gradient_integral_y (E : Polarization) (Ω : Vec4→ℝ)
    (f g : Waveform) (hf : f.L (-1)=0) (hg : g.L (-1)=0) (o : ℝ) (p : Pt2)
    (hΩ : ∀ t∈uIcc (-(1/4):ℝ) (1/4),
      (E.window Ω (mixedPulse f g a b o)).logD 1=ᶠ[𝓝 (windowPoint o t p)] expense (mixedPulse f g a b o)) :
    let ρ := mixedPulse f g a b o
    let A := E.window Ω ρ
    (∫ t in (-(1/4):ℝ)..1/4,A.gradient density 3 (A.xy 1) (A.yy 1) (windowPoint o t p))=
      Real.exp o*Waveform.flux (Waveform.mix f g (a p) (b p))
        (Waveform.mix f g (pderivY a p) (pderivY b p)) := by
  intro ρ A
  have he (t : ℝ) (ht : t∈uIcc (-(1/4):ℝ) (1/4)) : A.gradient density 3 (A.xy 1) (A.yy 1) (windowPoint o t p)=
      impulse ρ 3 E.y (-E.x) (windowPoint o t p) :=
    E.gradient_y ((mixedPulse_smooth f g ha hb o).contDiffAt)
      (hΩ t ht)
  rw [intervalIntegral.integral_congr he]
  simpa using impulse_integral ha hb f g hf hg o p 3 (Or.inr rfl) E.y (-E.x)

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
