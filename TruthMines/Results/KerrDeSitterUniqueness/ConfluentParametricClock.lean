/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationClock
public import TruthMines.Core.Analysis.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # Jointly smooth native angle clocks

The derivative and normalization in the actual Clock identify it with
the positive-speed integral. The normalized inverse follows from the
local implicit function theorem at every parameter and angle.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Real MeasureTheory
open scoped ContDiff Topology Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
open TruthMines.Results.KerrDeSitterUniqueness.SmoothAxisDivision
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization

variable {I : Set ℝ} {f : OrbitPlane→ℝ} {m M : ℝ→ℝ}
variable (C : ∀d : ℝ, Clock (fun x=>f (d,x)) (m d) (M d))

def parametricClockTime (p : OrbitPlane) : ℝ := (C p.1).time p.2
def parametricClockScale (d : ℝ) : ℝ := clockScale (C d)
def parametricClockAngle (p : OrbitPlane) : ℝ := clockAngle (C p.1) p.2
def parametricClockQuot (p : OrbitPlane) : ℝ := clockSineQuot (C p.1) p.2

theorem parametricClockTime_integral (d x : ℝ) (hf : Continuous (fun y=>f (d,y)))
    (hpos : ∀y,0<f (d,y)) :
    parametricClockTime C (d,x) = x * ∫ t in (0:ℝ)..1,(f (d,t*x))⁻¹ := by
  have hder (t : ℝ) : HasDerivAt (fun t=>(C d).time (t*x)) ((f (d,t*x))⁻¹*x) t :=
    ((C d).derivative (t*x)).comp t (by simpa using (hasDerivAt_id t).mul_const x)
  have hcont : Continuous (fun t=>(f (d,t*x))⁻¹*x) :=
    ((hf.comp (continuous_id.mul continuous_const)).inv₀
      (fun t=>(hpos (t*x)).ne')).mul continuous_const
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _=>hder t) (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_mul_const,one_mul,zero_mul,(C d).zero,sub_zero] at e
  have ee := e.symm
  change (C d).time x = _
  rw [ee]
  ring

private theorem parametric_integral_smooth (hI : IsOpen I)
    {g : OrbitPlane×ℝ→ℝ}
    (hg : ContDiffOn ℝ ∞ g ((I×ˢ (univ:Set ℝ))×ˢ (univ:Set ℝ))) :
    ContDiffOn ℝ ∞ (fun p=>∫ t in (0:ℝ)..1,g (p,t)) (I×ˢ (univ:Set ℝ)) :=
  TruthMines.Core.Analysis.contDiffOn_intervalIntegral_finiteDim
    (hI.prod isOpen_univ) zero_le_one (show (0:ℝ)<1 by norm_num)
    (hg.mono (prod_mono Subset.rfl (subset_univ _)))

theorem parametricClockTime_smooth (hI : IsOpen I)
    (hf : ContDiffOn ℝ ∞ f (I×ˢ (univ:Set ℝ)))
    (hpos : ∀p∈I×ˢ (univ:Set ℝ),0<f p) :
    ContDiffOn ℝ ∞ (parametricClockTime C) (I×ˢ (univ:Set ℝ)) := by
  have hg : ContDiffOn ℝ ∞ (fun z : OrbitPlane×ℝ => (f (z.1.1,z.2*z.1.2))⁻¹)
      ((I×ˢ (univ:Set ℝ))×ˢ (univ:Set ℝ)) :=
    (hf.inv (fun p hp=>(hpos p hp).ne')).comp
      (by fun_prop : ContDiff ℝ ∞ (fun z : OrbitPlane×ℝ => (z.1.1,z.2*z.1.2))).contDiffOn
      (fun z hz=>⟨hz.1.1,mem_univ _⟩)
  refine (contDiff_snd.contDiffOn.mul (parametric_integral_smooth hI hg)).congr ?_
  intro p hp
  exact parametricClockTime_integral C p.1 p.2
    (continuousOn_univ.mp (hf.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun y _=>⟨hp.1,mem_univ _⟩)))
    (fun y=>hpos _ ⟨hp.1,mem_univ _⟩)

theorem parametricClockScale_smooth (hI : IsOpen I)
    (hf : ContDiffOn ℝ ∞ f (I×ˢ (univ:Set ℝ)))
    (hpos : ∀p∈I×ˢ (univ:Set ℝ),0<f p) :
    ContDiffOn ℝ ∞ (parametricClockScale C) I :=
  ((parametricClockTime_smooth C hI hf hpos).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun d hd=>show (d,π)∈I×ˢ (univ:Set ℝ) from ⟨hd,mem_univ _⟩)).div_const _

theorem parametricClockAngle_equation (p : OrbitPlane) :
    parametricClockTime C (p.1,parametricClockAngle C p) =
      parametricClockScale C p.1*p.2 := by
  exact (C p.1).time.apply_symm_apply _

theorem parametricClockAngle_smooth (hI : IsOpen I)
    (hf : ContDiffOn ℝ ∞ f (I×ˢ (univ:Set ℝ)))
    (hpos : ∀p∈I×ˢ (univ:Set ℝ),0<f p) :
    ContDiffOn ℝ ∞ (parametricClockAngle C) (I×ˢ (univ:Set ℝ)) := by
  let U := I×ˢ (univ:Set ℝ)
  have hU : IsOpen U := hI.prod isOpen_univ
  have htime := parametricClockTime_smooth C hI hf hpos
  have hscale := parametricClockScale_smooth C hI hf hpos
  intro p hp
  let t := parametricClockAngle C p
  let F := fun z : OrbitPlane×ℝ =>
    parametricClockTime C (z.1.1,z.2)-parametricClockScale C z.1.1*z.1.2
  have hFt : ContDiffAt ℝ ∞ F (p,t) := by
    have H := htime.contDiffAt (hU.mem_nhds (show (p.1,t)∈U from ⟨hp.1,mem_univ _⟩))
    have H' := hscale.contDiffAt (hI.mem_nhds hp.1)
    exact (H.comp (p,t) (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub
      ((H'.comp (p,t) contDiffAt_fst.fst).mul contDiffAt_fst.snd)
  have hzero : F (p,t)=0 := sub_eq_zero.mpr (parametricClockAngle_equation C p)
  have hder : HasDerivAt (fun y=>F (p,y)) (f (p.1,t))⁻¹ t := by
    simpa [F,parametricClockTime] using
      ((C p.1).derivative t).sub_const (parametricClockScale C p.1*p.2)
  have hd := (hFt.differentiableAt (by simp)).hasFDerivAt.comp t
    (hasFDerivAt_prodMk_right p t)
  have he : ((fderiv ℝ F (p,t)).comp (ContinuousLinearMap.inr ℝ OrbitPlane ℝ)) =
      ContinuousLinearMap.toSpanSingleton ℝ (f (p.1,t))⁻¹ := hd.unique hder.hasFDerivAt
  have hi : ((fderiv ℝ F (p,t)).comp (ContinuousLinearMap.inr ℝ OrbitPlane ℝ)).IsInvertible := by
    rw [he]
    let e := (LinearEquiv.smulOfNeZero ℝ ℝ (f (p.1,t))⁻¹
      (inv_ne_zero (hpos (p.1,t) ⟨hp.1,mem_univ _⟩).ne')).toContinuousLinearEquiv
    exact ⟨e,by ext; simp [e,LinearEquiv.smulOfNeZero_apply]⟩
  let ψ := hFt.implicitFunction (by simp) hi
  have hψ : ContDiffAt ℝ ∞ ψ p := hFt.contDiffAt_implicitFunction (by simp) hi
  have hψeq := hFt.eventually_apply_implicitFunction (by simp) hi
  have ev : parametricClockAngle C =ᶠ[𝓝 p] ψ := by
    filter_upwards [hψeq] with z hz
    have H : F (z,ψ z)=0 := hz.trans hzero
    have e : parametricClockTime C (z.1,ψ z) =
      parametricClockScale C z.1*z.2 := sub_eq_zero.mp H
    exact (C z.1).time.injective ((parametricClockAngle_equation C z).trans e.symm)
  exact (hψ.congr_of_eventuallyEq ev).contDiffWithinAt

/-- Joint smoothness of the exact sine quotient, including the
dependent clock's derivative values at every reflected axis. -/
theorem parametricClockQuot_smooth (hI : IsOpen I)
    (hf : ContDiffOn ℝ ∞ f (I×ˢ (univ:Set ℝ)))
    (hpos : ∀p∈I×ˢ (univ:Set ℝ),0<f p)
    (he : ∀d∈I,∀x,f (d,-x)=f (d,x))
    (hr : ∀d∈I,∀x,f (d,2*π-x)=f (d,x)) :
    ContDiffOn ℝ ∞ (parametricClockQuot C) (I×ˢ (univ:Set ℝ)) := by
  let U := I×ˢ (univ:Set ℝ)
  have hU : IsOpen U := hI.prod isOpen_univ
  have hθ := parametricClockAngle_smooth C hI hf hpos
  have hs := parametricClockScale_smooth C hI hf hpos
  intro p hp
  have hd := hp.1
  have hθp := hθ.contDiffAt (hU.mem_nhds hp)
  by_cases h : sin p.2=0
  · let G := fun z : OrbitPlane=> cos (parametricClockAngle C z) *
        (parametricClockScale C z.1*f (z.1,parametricClockAngle C z))
    have hG : ContDiffOn ℝ ∞ G U :=
      (contDiff_cos.comp_contDiffOn hθ).mul
        ((hs.comp contDiff_fst.contDiffOn (fun z hz=>hz.1)).mul
          (hf.comp (contDiff_fst.contDiffOn.prodMk hθ) (fun z hz=>⟨hz.1,mem_univ _⟩)))
    let γ := fun z:OrbitPlane×ℝ => (z.1.1,p.2+z.2*(z.1.2-p.2))
    have hγ : ContDiff ℝ ∞ γ := by unfold γ; fun_prop
    have hγU : MapsTo γ (U×ˢ (univ:Set ℝ)) U := fun z hz=>⟨hz.1.1,mem_univ _⟩
    let A := fun z=>∫ t in (0:ℝ)..1,G (γ (z,t))
    let B := fun z=>∫ t in (0:ℝ)..1,cos (γ (z,t)).2
    have hA : ContDiffOn ℝ ∞ A U :=
      parametric_integral_smooth hI (hG.comp hγ.contDiffOn hγU)
    have hB : ContDiffOn ℝ ∞ B U :=
      parametric_integral_smooth hI (contDiff_cos.comp hγ.snd).contDiffOn
    have hB0 (d : ℝ) : B (d,p.2)=cos p.2 := by simp [B,γ]
    have hA0 (d : ℝ) : A (d,p.2)=G (d,p.2) := by simp [A,γ]
    have hBp : B p≠0 := by
      rw [show B p=B (p.1,p.2) by congr 1, hB0]
      intro h0
      nlinarith [sin_sq_add_cos_sq p.2]
    have hBp' := hB.contDiffAt (hU.mem_nhds hp)
    have hnear : ∀ᶠ z in 𝓝 p, B z≠0 := hBp'.continuousAt.eventually_ne hBp
    have hnum (z : OrbitPlane) (hz : z∈U) :
        sin (parametricClockAngle C z) = (z.2-p.2)*A z := by
      have dγ (t:ℝ) : HasDerivAt (fun t=>p.2+t*(z.2-p.2)) (z.2-p.2) t := by
        simpa using ((hasDerivAt_id t).mul_const (z.2-p.2)).const_add p.2
      have d (t:ℝ) : HasDerivAt
          (fun t=>sin (parametricClockAngle C (γ (z,t)))) (G (γ (z,t))*(z.2-p.2)) t := by
        have D : HasDerivAt (fun y:ℝ=>sin (clockAngle (C z.1) y))
            (G (γ (z,t))) (p.2+t*(z.2-p.2)) := by
          exact (clockAngle_rate (C z.1) (p.2+t*(z.2-p.2))).sin
        have H := D.comp t (dγ t)
        exact H
      have hcont : Continuous (fun t=>G (γ (z,t))*(z.2-p.2)) :=
        (continuousOn_univ.mp (hG.continuousOn.comp
          (by fun_prop : Continuous (fun t:ℝ=>γ (z,t))).continuousOn (fun t _=>⟨hz.1,mem_univ _⟩))).mul continuous_const
      have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>d t)
        (hcont.intervalIntegrable 0 1)
      have hv : sin (clockAngle (C z.1) p.2)=0 :=
        odd_periodic_vanish (clockAngle_sin_periodic (C z.1) (he z.1 hz.1) (hr z.1 hz.1))
          (clockAngle_sin_odd (C z.1) (he z.1 hz.1)) h
      rw [intervalIntegral.integral_mul_const] at e
      simp only [γ,one_mul,zero_mul,add_zero,add_sub_cancel, parametricClockAngle] at e
      rw [hv,sub_zero] at e
      change _ = (z.2-p.2)*A z
      rw [mul_comm]
      exact e.symm
    have hden (z : OrbitPlane) : sin z.2=(z.2-p.2)*B z := by
      have dγ (t:ℝ) : HasDerivAt (fun t=>p.2+t*(z.2-p.2)) (z.2-p.2) t := by
        simpa using ((hasDerivAt_id t).mul_const (z.2-p.2)).const_add p.2
      have d (t:ℝ) : HasDerivAt (fun t=>sin (γ (z,t)).2)
          (cos (γ (z,t)).2*(z.2-p.2)) t := (dγ t).sin
      have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>d t)
        ((by fun_prop : Continuous (fun t:ℝ=>cos (γ (z,t)).2*(z.2-p.2))).intervalIntegrable 0 1)
      rw [intervalIntegral.integral_mul_const] at e
      simp only [γ,one_mul,zero_mul,add_zero,add_sub_cancel,h,sub_zero] at e
      rw [mul_comm]
      exact e.symm
    have H : ContDiffAt ℝ ∞ (fun z=>A z/B z) p :=
      (hA.contDiffAt (hU.mem_nhds hp)).div hBp' hBp
    apply (H.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hU.mem_nhds hp,hnear] with z hz hb
    by_cases hz0 : sin z.2=0
    · have hz' : z.2=p.2 := sub_eq_zero.mp ((mul_eq_zero.mp ((hden z).symm.trans hz0)).resolve_right hb)
      change clockSineQuot (C z.1) z.2 = A z/B z
      rw [show z=(z.1,p.2) by ext <;> simp [hz'],hA0,hB0]
      simp [clockSineQuot,h,G,parametricClockAngle,parametricClockScale]
    · change clockSineQuot (C z.1) z.2 = A z/B z
      rw [clockSineQuot,ite_eq_right hz0]
      change sin (parametricClockAngle C z)/sin z.2=A z/B z
      rw [hnum z hz,hden z]
      have hn : z.2-p.2≠0 := by
        intro e
        exact hz0 (by rw [hden z,e,zero_mul])
      field_simp [hn,hb]
  · have hS : ContDiffAt ℝ ∞ (fun z=>sin z.2) p := (Real.contDiff_sin.contDiffAt : ContDiffAt ℝ ∞ sin p.2).comp p contDiffAt_snd
    have H : ContDiffAt ℝ ∞ (fun z=>sin (parametricClockAngle C z)/sin z.2) p :=
      ((Real.contDiff_sin.contDiffAt : ContDiffAt ℝ ∞ sin (parametricClockAngle C p)).comp p hθp).div hS h
    apply (H.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hS.continuousAt.eventually_ne h] with z hz
    simp [parametricClockQuot,clockSineQuot,hz,parametricClockAngle]

theorem parametricClockQuot_positive {d x : ℝ} (hd : d∈I)
    (hpos : ∀p∈I×ˢ (univ:Set ℝ),0<f p)
    (he : ∀d∈I,∀x,f (d,-x)=f (d,x))
    (hr : ∀d∈I,∀x,f (d,2*π-x)=f (d,x)) :
    0<parametricClockQuot C (d,x) := by
  obtain ⟨y,hy,eq⟩ := reflected_fold
    (clockSineQuot_even_zero (C d) (he d hd)) (clockSineQuot_even_pi (C d) (hr d hd)) x
  change 0<clockSineQuot (C d) x
  rw [←eq]
  exact clockSineQuot_pos (C d) (fun y=>hpos _ ⟨hd,mem_univ _⟩) hy

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
end
