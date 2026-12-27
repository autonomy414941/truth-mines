module

public import TruthMines.Results.SubextremalKerrHorizonGluing.WindowShear

/-!
# Forcing terms on a polarized interval of exponential area
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


namespace Polarization

variable {E : Polarization} {Ω ρ : Vec4 → ℝ} {z : Vec4}

def expense (ρ : Vec4 → ℝ) (z : Vec4) := (1 + pderiv4 1 ρ z ^ 2)/4

def work (ρ : Vec4 → ℝ) (i : Fin 4) (z : Vec4) :=
  pderiv4 1 ρ z * (pderiv4 i ρ z + 2 * pderiv4 i (pderiv4 1 ρ) z)

def impulse (ρ : Vec4 → ℝ) (i : Fin 4) (a b : ℝ) (z : Vec4) :=
  density z / 2 * (work ρ i z - a * lateral ρ 2 z - b * lateral ρ 3 z)

lemma charge (hρ : ContDiffAt ℝ 2 ρ z)
    (h : (E.window Ω ρ).logD 1 =ᶠ[𝓝 z] expense ρ) (i : Fin 4) :
    pderiv4 i ((E.window Ω ρ).logD 1) z = pderiv4 1 ρ z * pderiv4 i (pderiv4 1 ρ) z / 2 := by
  have hp := PD.of_diff i ((contDiffAt_pderiv4 (n := 1) 1 hρ
    (by decide)).differentiableAt one_ne_zero)
  have ha := (((PD.const 1).add (hp.mul hp)).div (PD.const 4) (by norm_num)).eq
  simp only [← sq] at ha
  rw [pderiv4_eq_of_eventuallyEq h]
  unfold expense
  rw [ha]
  ring

theorem gradient_x (hρ : ContDiffAt ℝ 2 ρ z)
    (h : (E.window Ω ρ).logD 1 =ᶠ[𝓝 z] expense ρ) :
    let A := E.window Ω ρ
    A.gradient density 2 (A.xx 1) (A.yx 1) z = impulse ρ 2 E.x E.y z := by
  have ht := (E.columns_on_window Ω hρ).2.2.2.2
  dsimp only [Base.gradient,impulse,work]
  rw [pderiv4_eq_of_eventuallyEq ht,pderiv4_const,charge hρ h,E.divergence_x Ω hρ]
  ring

theorem gradient_y (hρ : ContDiffAt ℝ 2 ρ z)
    (h : (E.window Ω ρ).logD 1 =ᶠ[𝓝 z] expense ρ) :
    let A := E.window Ω ρ
    A.gradient density 3 (A.xy 1) (A.yy 1) z = impulse ρ 3 E.y (-E.x) z := by
  have ht := (E.columns_on_window Ω hρ).2.2.2.2
  dsimp only [Base.gradient,impulse,work]
  rw [pderiv4_eq_of_eventuallyEq ht,pderiv4_const,charge hρ h,E.divergence_y Ω hρ]
  ring

end Polarization

end TruthMines.SubextremalKerrHorizonGluing.Optics
