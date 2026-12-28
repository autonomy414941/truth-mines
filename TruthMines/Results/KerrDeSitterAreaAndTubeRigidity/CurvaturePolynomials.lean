module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.BackgroundRiccati
import Mathlib.Tactic

/-! # Unshifted principal curvature of the exact Kerr–de Sitter exterior

The identities below are the denominator-free forms of the real and imaginary curvature equations and Gauss equation. Here z=r+iau, Σ=|z|², E=M/z³. Multiplication by z is safe throughout the exterior because r>0; the curvature E itself is never inverted.
-/
@[expose] public section
noncomputable section
open Complex
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
open Radial

theorem exact_gauss_numerator (l M a r u : ℝ) :
    let Z:ℂ:=⟨r,a*u⟩
    let S:ℂ:=r^2+a^2*u^2
    ((delta l M a r-a^2*angular l a u:ℝ):ℂ)*Z-
      ((slope l M a r:ℂ)+I*a*angularSlope l a u)*Z^2/2 =
      (l:ℂ)*S*Z^3-M*S := by
  dsimp only
  apply Complex.ext <;>
    simp [Radial.delta,Radial.slope,angular,angularSlope,Complex.add_re,Complex.add_im,Complex.sub_re,
      Complex.sub_im,Complex.mul_re,Complex.mul_im,pow_succ,div_eq_mul_inv] <;> ring

theorem exact_area_potential (l a r u : ℝ) :
    radialSecond l a r + angularSecond l a u = -12*l*(r^2+a^2*u^2) := by
  unfold radialSecond angularSecond
  ring

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
