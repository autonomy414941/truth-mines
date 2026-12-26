module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudeEuler
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Boundary form of the fourth derivative
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Latitude
open Filter Set Topology
open scoped ContDiff RealInnerProductSpace


abbrev second (f : Fn) := slope (slope f)
abbrev third (f : Fn) := slope (second f)
abbrev fourth (f : Fn) := slope (third f)

lemma slope_regular {f : Fn} (hf : Regular f) : Regular (slope f) :=
  hf.derivWithin (uniqueDiffOn_Icc (by norm_num)) (by simp)

def flat (f : Fn) (x : ℝ) : Prop :=
  f x = 0 ∧ slope f x = 0 ∧ second f x = 0 ∧ third f x = 0

def flux (f g : Fn) : Fn := fun z =>
  third f z * star (g z) - second f z * star (slope g z) +
    slope f z * star (second g z) - f z * star (third g z)

def balance (f g : Fn) : Fn := fun z =>
  fourth f z * star (g z) - f z * star (fourth g z)

variable {f g : Fn} (hf : Regular f) (hg : Regular g)

include hf hg in
theorem flux_deriv {x : ℝ} (hx : x ∈ inside) :
    HasDerivAt (flux f g) (balance f g x) x := by
  have hf₁ := slope_regular hf
  have hf₂ := slope_regular hf₁
  have hf₃ := slope_regular hf₂
  have hg₁ := slope_regular hg
  have hg₂ := slope_regular hg₁
  have hg₃ := slope_regular hg₂
  have h := ((((derivative hf₃ hx).mul (derivative hg hx).star).sub
    ((derivative hf₂ hx).mul (derivative hg₁ hx).star)).add
      ((derivative hf₁ hx).mul (derivative hg₂ hx).star)).sub
        ((derivative hf hx).mul (derivative hg₃ hx).star)
  convert h using 1
  · rfl
  · unfold balance fourth third second
    ring

include hf hg in
lemma flux_continuous : ContinuousOn (flux f g) segment := by
  have hf₁ := slope_regular hf
  have hf₂ := slope_regular hf₁
  have hf₃ := slope_regular hf₂
  have hg₁ := slope_regular hg
  have hg₂ := slope_regular hg₁
  have hg₃ := slope_regular hg₂
  exact (((hf₃.continuousOn.mul hg.continuousOn.star).sub
    (hf₂.continuousOn.mul hg₁.continuousOn.star)).add
      (hf₁.continuousOn.mul hg₂.continuousOn.star)).sub
        (hf.continuousOn.mul hg₃.continuousOn.star)

include hf hg in
theorem balance_rigidity (h₁ : flat f 1) (h₂ : flat g (-1)) (b : ℝ)
    (h : ∀ x ∈ inside, b * (balance f g x).im ≤ 0) :
    ∀ x ∈ inside, b * (balance f g x).im = 0 := by
  let J := fun z => b * (flux f g z).im
  have hj : ContinuousOn J segment := continuousOn_const.mul
    (Complex.imCLM.continuous.comp_continuousOn (flux_continuous hf hg))
  have hd (x : ℝ) (hx : x ∈ inside) :
      HasDerivAt J (b * (balance f g x).im) x :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (flux_deriv hf hg hx)).const_mul b
  have hm : AntitoneOn J segment := antitoneOn_of_deriv_nonpos (convex_Icc _ _) hj
    (by
      rw [interior_Icc]
      exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (by
      rw [interior_Icc]
      exact fun x hx => (hd x hx).deriv.le.trans (h x hx))
  have hL : J (-1) = 0 := by simp [J, flux, h₂.1, h₂.2.1, h₂.2.2.1, h₂.2.2.2]
  have hR : J 1 = 0 := by simp [J, flux, h₁.1, h₁.2.1, h₁.2.2.1, h₁.2.2.2]
  have he : EqOn J (fun _ => 0) segment := fun x hx =>
    le_antisymm ((hm (left_mem_Icc.mpr (by norm_num)) hx hx.1).trans hL.le)
      (hR.ge.trans (hm hx (right_mem_Icc.mpr (by norm_num)) hx.2))
  intro x hx
  exact (hd x hx).unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    (he.eventuallyEq_of_mem (Icc_mem_nhds hx.1 hx.2)))

end TruthMines.SubextremalKerrHorizonGluing.Latitude
