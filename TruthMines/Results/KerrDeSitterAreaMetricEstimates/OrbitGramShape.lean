module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.HorizontalRicci
public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.WeightedCalculus
public import TruthMines.Core.Geometry.Lorentzian.Ernst.WeylArea
import Mathlib.Tactic

/-! # Exact cyclic shape traces for a lapse, axial norm and angular shift

Unlike Weyl's harmonic-radius coordinates the determinant is not prescribed
as a universal coordinate function. The formula allows arbitrary rotation. -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology Matrix
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates

def lapseAxialGram (U V ω : OrbitPlane→ℝ) (p : OrbitPlane) : OrbitMatrix :=
  sym2 (V p^2) (-(V p^2*ω p)) (V p^2*(ω p)^2-U p^2)

private def gramJet (u v z du dv dz : ℝ) : OrbitMatrix :=
  sym2 (2*v*dv) (-(2*v*dv*z+v^2*dz)) (2*v*dv*z^2+v^2*(2*z*dz)-2*u*du)

private theorem gramFirst {U V ω : OrbitPlane→ℝ} {p : OrbitPlane}
    (hU : DifferentiableAt ℝ U p) (hV : DifferentiableAt ℝ V p)
    (hz : DifferentiableAt ℝ ω p) (a : OrbitSlot) :
    firstBlock (lapseAxialGram U V ω) p a =
      gramJet (U p) (V p) (ω p) (orbitD a U p) (orbitD a V p) (orbitD a ω p) := by
  let d:=planarBasis a
  have dneg : directional d (fun x=> -(V x^2*ω x)) p =
      -(2*V p*directional d V p*ω p+V p^2*directional d ω p) := by
    have k : directional d (fun x=> -(V x^2*ω x)) p =
      -directional d (fun x=> V x^2*ω x) p := by
      unfold directional; rw [fderiv_fun_neg]; rfl
    rw [k,directional_mul_real d (a:=fun x=>V x^2) (hV.pow 2) hz,directional_sq_real d hV]
  have dtt : directional d (fun x=>V x^2*ω x^2-U x^2) p=
      2*V p*directional d V p*ω p^2+V p^2*(2*ω p*directional d ω p)-2*U p*directional d U p := by
    rw [directional_sub_real d (a:=fun x=>V x^2*ω x^2) (b:=fun x=>U x^2)
      ((hV.pow 2).mul (hz.pow 2)) (hU.pow 2),directional_mul_real d
      (a:=fun x=>V x^2) (b:=fun x=>ω x^2) (hV.pow 2) (hz.pow 2),
      directional_sq_real d hV,directional_sq_real d hz,directional_sq_real d hU]
  ext i j
  fin_cases i <;> fin_cases j
  · exact directional_sq_real d hV
  · exact dneg
  · exact dneg
  · exact dtt

private def reducedShape (u v z da db dz : ℝ) : OrbitMatrix :=
  let A:=db/v
  let B:=da/u
  let C:=v^2*dz/(2*u^2)
  !![A+z*C, (B-A)*z-dz/2-z^2*C; C, B-z*C]

private theorem shape_matrix {U V ω : OrbitPlane→ℝ} {p : OrbitPlane}
    (hU : DifferentiableAt ℝ U p) (hV : DifferentiableAt ℝ V p) (hz : DifferentiableAt ℝ ω p)
    (u : U p≠0) (v : V p≠0) (a i j : OrbitSlot) :
    cyclicShape (lapseAxialGram U V ω) p i a j =
      reducedShape (U p) (V p) (ω p) (orbitD a U p) (orbitD a V p) (orbitD a ω p) i j := by
  unfold cyclicShape
  rw [gramFirst hU hV hz]
  unfold lapseAxialGram
  rw [sym2_inverse,show V p^2*(V p^2*ω p^2-U p^2)-(-(V p^2*ω p))^2 = -(U p^2*V p^2) by ring]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two,reducedShape,cof2,gramJet,CircularNative.sym2] <;>
    field_simp [u,v] <;> ring

theorem lapseAxial_shape_trace {U V ω : OrbitPlane→ℝ} {p : OrbitPlane}
    (hU : DifferentiableAt ℝ U p) (hV : DifferentiableAt ℝ V p) (hz : DifferentiableAt ℝ ω p)
    (u : U p≠0) (v : V p≠0) (a : OrbitSlot) :
    (∑ i, cyclicShape (lapseAxialGram U V ω) p i a i)=orbitD a U p/U p+orbitD a V p/V p := by
  simp only [shape_matrix hU hV hz u v,Fin.sum_univ_two,reducedShape]
  simp; ring

theorem lapseAxial_shape_pair {U V ω : OrbitPlane→ℝ} {p : OrbitPlane}
    (hU : DifferentiableAt ℝ U p) (hV : DifferentiableAt ℝ V p) (hz : DifferentiableAt ℝ ω p)
    (u : U p≠0) (v : V p≠0) (a b : OrbitSlot) :
    (∑ i, ∑ j, cyclicShape (lapseAxialGram U V ω) p j b i *
      cyclicShape (lapseAxialGram U V ω) p i a j) =
      orbitD a U p*orbitD b U p/(U p)^2 + orbitD a V p*orbitD b V p/(V p)^2 -
        (V p)^2*orbitD a ω p*orbitD b ω p/(2*(U p)^2) := by
  simp only [shape_matrix hU hV hz u v,Fin.sum_univ_two]
  simp [reducedShape]
  field_simp [u,v]; ring

end TruthMines.Results.KerrDeSitterAreaMetricEstimates
