module

public import TruthMines.Results.KerrDeSitterKillingObstruction.Flat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Differentiate two combinations of the stationary dual one-form
to extract the exact angular factor in its exterior square. -/
@[expose] public noncomputable section
open Set Filter Matrix
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Coordinate
namespace TruthMines.Results.KerrDeSitterKillingObstruction

namespace Parameters

def Y (b : Parameters) (ω : ℝ) (p : V) :=
  (1-b.Λ/3*b.a^2 + 2*(b.Λ/3)*b.a^2*p 1^2)*b.U ω (p 0) +
    b.a*b.Ξ^2*b.flat ω 2 p

variable {b : Parameters} {l u ω r : ℝ} {p : V}

private theorem combinations (h : b.Exterior l u) (hr : p 0 ∈ Ioo l u) (ω x : ℝ) :
    b.Ξ^2*(b.A (p 0)*b.flat ω 2 (axis p 1 x) + b.a*b.flat ω 3 (axis p 1 x)) =
      -b.Δ (p 0)*b.W ω x ∧
    b.Ξ^2*(b.a*(1-x^2)*b.flat ω 2 (axis p 1 x) + b.flat ω 3 (axis p 1 x)) =
      -b.J x*b.U ω (p 0) := by
  have := h.sig hr x
  have := h.xi
  simp [flat,metric,axis_other]
  constructor <;> field_simp <;> simp only [σ,W,U,A] <;> ring

theorem base_zero (b : Parameters) (ω : ℝ) (p : V) :
    killingForm b ω p 0 1 = 0 := by
  simp [killingForm,partialCoord,partialAlong,metric]

private theorem angular_rate (h : b.Exterior l u) (hr : p 0 ∈ Ioo l u)
    (hx : p 1 ∈ Ioo (-1) 1) (ω : ℝ) (j : Fin 4) :
    HasDerivAt (fun x => b.flat ω j (axis p 1 x)) (2*killingForm b ω p 1 j) (p 1) := by
  have d := on_axis 1 (f := b.flat ω j)
    ((h.diff hr hx j 2).add ((h.diff hr hx j 3).const_mul ω))
  apply d.congr_deriv
  have z : partialCoord j (b.flat ω 1) p = 0 := by
    unfold flat
    simp [partialCoord,partialAlong,metric]
  change _ = 2*((partialCoord 1 (b.flat ω j) p - partialCoord j (b.flat ω 1) p)/2)
  rw [z]
  ring

private theorem dW (b : Parameters) (ω x : ℝ) :
    HasDerivAt (b.W ω) (2*b.a*ω*x) x := by
  unfold W
  convert ((((hasDerivAt_id' x).pow 2).const_sub 1).const_mul (b.a*ω)).const_sub 1 using 1
  ring

private theorem dJ (b : Parameters) (x : ℝ) : HasDerivAt b.J
    (-2*x*(1-b.Λ/3*b.a^2+2*(b.Λ/3)*b.a^2*x^2)) x := by
  have m := (hasDerivAt_id' x).pow 2
  unfold J
  convert (m.const_sub 1).mul ((m.const_mul (b.Λ/3*b.a^2)).const_add 1) using 1
  simp only [Pi.pow_apply]
  ring

theorem polar (h : b.Exterior l u) (hr : p 0 ∈ Ioo l u)
    (hx : p 1 ∈ Ioo (-1) 1) (ω : ℝ) :
    b.Ξ^2*(b.A (p 0)*killingForm b ω p 1 2+b.a*killingForm b ω p 1 3) =
      -b.a*ω*p 1*b.Δ (p 0) ∧
    b.Ξ^2*(b.a*(1-p 1^2)*killingForm b ω p 1 2+killingForm b ω p 1 3) =
      p 1*b.Y ω p := by
  have t := angular_rate h hr hx ω 2
  have f := angular_rate h hr hx ω 3
  constructor
  · have c := (((t.const_mul (b.A (p 0))).add (f.const_mul b.a))).const_mul (b.Ξ^2)
    have d := ((b.dW ω (p 1)).const_mul (-b.Δ (p 0))).congr_of_eventuallyEq
      (Eventually.of_forall fun x => (combinations h hr ω x).1)
    linear_combination (c.unique d)/2
  · have a := (((hasDerivAt_id' (p 1)).pow 2).const_sub 1).const_mul b.a
    have c := ((a.mul t).add f).const_mul (b.Ξ^2)
    have d := ((b.dJ (p 1)).neg.mul_const (b.U ω (p 0))).congr_of_eventuallyEq
      (Eventually.of_forall fun x => (combinations h hr ω x).2)
    have e := c.unique d
    simp only [axis_at,Pi.pow_apply] at e
    unfold Y
    linear_combination e/2

end Parameters

end TruthMines.Results.KerrDeSitterKillingObstruction
