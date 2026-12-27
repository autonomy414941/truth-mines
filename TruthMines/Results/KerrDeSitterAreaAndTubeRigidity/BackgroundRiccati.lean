module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.PrincipalFrame
import Mathlib.Tactic

/-! # Both principal-frame equations on the actual Kerr–de Sitter reference

The sign of the angular square root selects the chirality. After
differentiation along the oriented isothermal chart, the mass-dependent
and angular terms cancel by one real polynomial identity between the
radial and angular potentials. -/
@[expose] public section
noncomputable section
open Complex
open scoped ComplexConjugate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
open Radial Gauge

def angular (l a u : ℝ) := (1-u^2)*(1+l*a^2*u^2)
def angularSlope (l a u : ℝ) := -2*u*(1+l*a^2*(2*u^2-1))
def angularSecond (l a u : ℝ) := -2+2*l*a^2-12*l*a^2*u^2
def radialSecond (l a r : ℝ) := 2-2*l*a^2-12*l*r^2

/-- The separated Einstein identity after clearing the denominators of
the principal-frame Riccati equations, with no spin expansion. -/
theorem radial_angular_cancellation (l M a r u : ℝ) :
    4*(r*Radial.slope l M a r-a^2*u*angularSlope l a u)-
      4*(delta l M a r-a^2*angular l a u)-
      (radialSecond l a r-angularSecond l a u)*(r^2+a^2*u^2)=0 := by
  unfold Radial.slope Radial.delta angularSlope angular radialSecond angularSecond
  ring

/-- Signed angular root: taking `q` or `-q` gives both chiral equations.
Here `x,y` are the radial and angular half-logarithmic derivatives, and
`j` is the real mixed derivative of the logarithmic density. -/
theorem signed_riccati {a r u k q x y j : ℝ} (hr : r^2+a^2*u^2≠0)
    (balance : (r^2+a^2*u^2)*(j+x^2-y^2) =
      2*(r*k*x-a^2*u*q*y)-(k^2-a^2*q^2)/2) :
    let S:=r^2+a^2*u^2
    let P : ℂ := ⟨r*(k+a*q)/S,-a*u*(k+a*q)/S⟩
    let L : ℂ := ⟨x,-y⟩
    let b : ℂ := ⟨a*r*q/S,-a*u*k/S⟩
    let D : ℂ := ⟨(r*k*x-a^2*u*q*y)/S,-(a*u*k*x+a*r*q*y)/S⟩
    D-P^2/2-(j:ℂ) = -b*(P-L)-(L*(P-L)+conj L*conj (P-L))/2 := by
  have J : j=(2*(r*k*x-a^2*u*q*y)-(k^2-a^2*q^2)/2)/(r^2+a^2*u^2)-x^2+y^2 := by
    apply sub_eq_zero.mp
    field_simp [hr]
    linear_combination 2*balance
  subst j
  have hr' : r*r+a*a*(u*u)≠0 := by simpa only [pow_two] using hr
  dsimp only
  apply Complex.ext
  · simp only [div_eq_mul_inv,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
      Complex.sub_im,Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im,
      Complex.add_re,Complex.ofReal_im,Complex.mul_im]
    norm_num [pow_two,Complex.mul_re,Complex.mul_im]
    field_simp [hr,hr']
    ring
  · simp only [div_eq_mul_inv,Complex.sub_im,Complex.mul_im,Complex.sub_re,Complex.conj_re,
      Complex.conj_im,Complex.neg_re,Complex.neg_im,Complex.add_im,Complex.ofReal_im,
      Complex.mul_re]
    norm_num [pow_two,Complex.mul_re,Complex.mul_im]
    field_simp [hr,hr']
    ring

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
