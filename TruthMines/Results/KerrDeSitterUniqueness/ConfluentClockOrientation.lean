/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentParametricClock
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! The normalized native clock is unique. The constant-speed and reflected
speed identities give the genuine confluent and negative-separation clocks. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Real
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
open TruthMines.Results.KerrDeSitterUniqueness.SmoothAxisDivision
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization

theorem clock_time_unique {f : ℝ→ℝ} {m M m' M' : ℝ}
    (C : Clock f m M) (D : Clock f m' M') (x : ℝ) : C.time x=D.time x := by
  let F:=fun t=>C.time t-D.time t
  have hd (t:ℝ) : HasDerivAt F 0 t := by
    simpa using (C.derivative t).fun_sub (D.derivative t)
  have e := is_const_of_deriv_eq_zero (f:=F) (fun t=>(hd t).differentiableAt)
    (fun t=>(hd t).deriv) x 0
  exact sub_eq_zero.mp (by simpa [F,C.zero,D.zero] using e)

theorem clock_constant_speed {f : ℝ→ℝ} {m M v : ℝ}
    (C : Clock f m M) (hv : 0<v) (hf : ∀x,f x=v) :
    (∀x,C.time x=x/v) ∧ clockScale C=v⁻¹ ∧
      (∀x,clockAngle C x=x) ∧ ∀x,clockSineQuot C x=1 := by
  have htime (x : ℝ) : C.time x=x/v := by
    let F:=fun t=>C.time t-t/v
    have hd (t:ℝ) : HasDerivAt F 0 t := by
      have d := (C.derivative t).fun_sub ((hasDerivAt_id t).div_const v)
      simpa [F,hf,div_eq_mul_inv] using d
    have e := is_const_of_deriv_eq_zero (f:=F) (fun t=>(hd t).differentiableAt)
      (fun t=>(hd t).deriv) x 0
    exact sub_eq_zero.mp (by simpa [F,C.zero] using e)
  have hc : clockScale C=v⁻¹ := by
    rw [clockScale,htime]
    field_simp [pi_ne_zero,hv.ne']
  have ha (x : ℝ) : clockAngle C x=x := by
    apply C.time.injective
    rw [clockAngle,C.time.apply_symm_apply,hc,htime]
    ring
  refine ⟨htime,hc,ha,?_⟩
  intro x
  unfold clockSineQuot
  rw [ha,hf,hc,inv_mul_cancel₀ hv.ne',mul_one]
  split
  · exact div_self (by intro e; nlinarith [sin_sq_add_cos_sq x])
  · exact div_self (by assumption)

theorem clock_reflected_speed_pair {f g : ℝ→ℝ} {m M m' M' : ℝ}
    (C : Clock f m M) (D : Clock g m' M') (hrev : ∀t,g t=f (π-t)) :
    clockScale D=clockScale C ∧
      (∀x,clockAngle D x=π-clockAngle C (π-x)) ∧
      ∀x,clockSineQuot D x=clockSineQuot C (π-x) := by
  have htime (x:ℝ) : D.time x=C.time π-C.time (π-x) := by
    let F:=fun t=>D.time t-(C.time π-C.time (π-t))
    have hd (t:ℝ) : HasDerivAt F 0 t := by
      have d : HasDerivAt (fun t=>π-t) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub π
      have D' := ((C.derivative (π-t)).comp t d).const_sub (C.time π)
      have H := (D.derivative t).fun_sub D'
      simpa [F,hrev] using H
    have e := is_const_of_deriv_eq_zero (f:=F) (fun t=>(hd t).differentiableAt)
      (fun t=>(hd t).deriv) x 0
    exact sub_eq_zero.mp (by simpa [F,D.zero] using e)
  have hc : clockScale D=clockScale C := by
    simp [clockScale,htime,C.zero]
  have ha (x:ℝ) : clockAngle D x=π-clockAngle C (π-x) := by
    apply D.time.injective
    rw [clockAngle,D.time.apply_symm_apply,hc,htime,
      show π-(π-clockAngle C (π-x))=clockAngle C (π-x) by ring,
      clockAngle,C.time.apply_symm_apply]
    unfold clockScale
    field_simp [pi_ne_zero]
    ring
  refine ⟨hc,ha,?_⟩
  intro x
  unfold clockSineQuot
  rw [ha,hc,hrev,show π-(π-clockAngle C (π-x))=clockAngle C (π-x) by ring,
    Real.sin_pi_sub,Real.sin_pi_sub,Real.cos_pi_sub,Real.cos_pi_sub]
  by_cases h : sin x=0
  · simp [h,div_neg,neg_div]
  · simp [h]

/-- A positive continuous reflected speed has positive lower and upper
bounds on the entire real line, by compactness and reflected folding. -/
theorem clock_exists_reflected {f : ℝ→ℝ} (hf : Continuous f)
    (hpos : ∀x,0<f x) (he : ∀x,f (-x)=f x) (hr : ∀x,f (2*π-x)=f x) :
    ∃m M : ℝ,Nonempty (Clock f m M) := by
  obtain ⟨a,ha,hma⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr pi_pos.le) hf.continuousOn
  obtain ⟨b,hb,hmb⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr pi_pos.le) hf.continuousOn
  refine ⟨f a,f b,clock_exists hf (hpos a) ?_⟩
  intro x
  obtain ⟨y,hy,e⟩ := reflected_fold he hr x
  rw [←e]
  exact ⟨hma hy,hmb hy⟩

/-- Outside the parameter interval the harmless constant extension is
used only to form total functions. The actual speed is unchanged on I. -/
def extendedClockSpeed (I : Set ℝ) (f : OrbitPlane→ℝ) (p:OrbitPlane) : ℝ := by
  classical
  exact if p.1∈I then f p else 1

theorem extendedClockSpeed_on {I : Set ℝ} {f : OrbitPlane→ℝ}
    (hf : ContDiffOn ℝ ∞ f (I×ˢ (univ:Set ℝ))) :
    ContDiffOn ℝ ∞ (extendedClockSpeed I f) (I×ˢ (univ:Set ℝ)) :=
  hf.congr (fun p hp=>by simp [extendedClockSpeed,hp.1])

theorem exists_parametric_clocks {I : Set ℝ} {f : OrbitPlane→ℝ}
    (hf : ContDiffOn ℝ ∞ f (I×ˢ (univ:Set ℝ)))
    (hpos : ∀p∈I×ˢ (univ:Set ℝ),0<f p)
    (he : ∀d∈I,∀x,f (d,-x)=f (d,x))
    (hr : ∀d∈I,∀x,f (d,2*π-x)=f (d,x)) :
    ∃m M : ℝ→ℝ, Nonempty (∀d,Clock (fun x=>extendedClockSpeed I f (d,x)) (m d) (M d)) := by
  have H (d:ℝ) : ∃m M : ℝ, Nonempty (Clock (fun x=>extendedClockSpeed I f (d,x)) m M) := by
    by_cases hd : d∈I
    · have hcont : Continuous (fun x=>f (d,x)) :=
        continuousOn_univ.mp (hf.continuousOn.comp
          (continuous_const.prodMk continuous_id).continuousOn (fun x _=>⟨hd,mem_univ _⟩))
      simpa [extendedClockSpeed,hd] using
        clock_exists_reflected hcont (fun x=>hpos (d,x) ⟨hd,mem_univ _⟩) (he d hd) (hr d hd)
    · refine ⟨1,1,?_⟩
      simpa [extendedClockSpeed,hd] using clock_exists (f:=fun _=>1) continuous_const
        (by norm_num : (0:ℝ)<1) (fun _=>⟨le_rfl,le_rfl⟩)
  choose m M h using H
  exact ⟨m,M,⟨fun d=>(h d).some⟩⟩

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
end
