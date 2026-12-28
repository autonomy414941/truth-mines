module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # The type-D first-integral cancellation

This algebra is applied to the actual chiral fields, not to
a substitute curvature model. The square root of the Coulomb
boost is essential; using the full boost does not cancel. -/

@[expose] public section
namespace TruthMines.Results.KerrDeSitterUniqueness

theorem typeD_first_integral_z
    (A C L Lb Cb b x:ℂ)(hx:x≠0):
    let F:=A+Lb
    let G:=C+L
    let H:=(L*Lb-A*C)/2
    let Gz:=(b+L/2)*G-Cb*F/2
    let S:=(x^2*A+x⁻¹^2*Cb)/2
    let z:=(x^2*A-x⁻¹^2*Cb)/2
    let h:= -b/2-L/2+S/2
    let k:=(b-z)/2
    (h+k)*x*F+x*H+(h-k)*x⁻¹*G+x⁻¹*Gz=0 ∧
    (h-S+k)*x*F+x*H-(h-S-k)*x⁻¹*G-x⁻¹*Gz=
      -z*(x*F+x⁻¹*G):=by
  dsimp only
  constructor <;> field_simp [hx] <;> ring

theorem typeD_first_integral_dbar
    (A C L Lb Ab b x:ℂ)(hx:x≠0):
    let F:=A+Lb
    let G:=C+L
    let H:=(L*Lb-A*C)/2
    let Fb:=(-b+Lb/2)*F-Ab*G/2
    let S:=(x⁻¹^2*C+x^2*Ab)/2
    let z:=(x⁻¹^2*C-x^2*Ab)/2
    let h:=b/2-Lb/2+S/2
    let k:=(b+z)/2
    (h+k)*x*F+x*Fb+(h-k)*x⁻¹*G+x⁻¹*H=0 ∧
    (h-S+k)*x*F+x*Fb-(h-S-k)*x⁻¹*G-x⁻¹*H=
      z*(x*F+x⁻¹*G):=by
  dsimp only
  constructor <;> field_simp [hx] <;> ring

end TruthMines.Results.KerrDeSitterUniqueness
