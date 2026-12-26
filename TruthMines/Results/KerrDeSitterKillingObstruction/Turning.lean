module

public import TruthMines.Results.KerrDeSitterKillingObstruction.Velocity
public import TruthMines.Results.KerrDeSitterKillingObstruction.Acceleration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The radial second jet vanishes throughout the selected band,
including the polar turning points at its edges. -/
@[expose] public noncomputable section
open Set Filter Matrix
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Coordinate
namespace TruthMines.Results.KerrDeSitterKillingObstruction

namespace Parameters
variable {b : Parameters} {l u r x ω : ℝ} {p v : V}

private def scaled (b : Parameters) (x : ℝ) (v : V) (r : ℝ) :=
  b.Ξ^2*b.σ r x^2*v 1^2 - b.J x*b.Δ r*(v 2-b.a*(1-x^2)*v 3)^2 +
    b.J x^2*(b.a*v 2-b.A r*v 3)^2

private theorem dSig (b : Parameters) (r x : ℝ) :
    HasDerivAt (fun t => b.σ t x) (2*r) r := by
  unfold σ
  simpa using (((hasDerivAt_id' r).pow 2).add_const (b.a^2*x^2))

private theorem dScaled (b : Parameters) (r x : ℝ) (v : V) :
    HasDerivAt (b.scaled x v)
      (4*r*b.Ξ^2*b.σ r x*v 1^2 - b.J x*deriv b.Δ r*(v 2-b.a*(1-x^2)*v 3)^2 -
       4*r*b.J x^2*v 3*(b.a*v 2-b.A r*v 3)) r := by
  have a : HasDerivAt b.A (2*r) r := by
    unfold A
    simpa using (((hasDerivAt_id' r).pow 2).add_const (b.a^2))
  have s := (((b.dSig r x).pow 2).const_mul (b.Ξ^2)).mul_const (v 1^2)
  have d := (((b.dDelta r).differentiableAt.hasDerivAt).const_mul (b.J x)).mul_const
    ((v 2-b.a*(1-x^2)*v 3)^2)
  have j := ((((a.mul_const (v 3)).const_sub (b.a*v 2))).pow 2).const_mul (b.J x^2)
  unfold scaled
  convert (s.sub d).add j using 1
  ring

private theorem vanishes (hd : 0 < b.Δ r) (hb : 0 ≤ b.B ω r x)
    (crit : 4*r*ω*b.Δ r+b.U ω r*deriv b.Δ r = 0) :
    HasDerivAt (b.scaled x (b.ray ω r x)) 0 r := by
  have d := b.dScaled r x (b.ray ω r x)
  rw [lat_sq hd hb,first,second] at d
  have id : b.U ω r - b.a*b.W ω x = -ω*b.σ r x := by
    unfold U W A σ
    ring
  have az : b.ray ω r x 3 = b.Ξ*(b.a*b.U ω r*b.J x - b.W ω x*b.Δ r) := rfl
  rw [az] at d
  convert d using 1
  unfold B
  linear_combination
    b.Ξ^2*b.J x^3*b.σ r x^2*b.U ω r * crit -
      4*r*b.Ξ^2*b.J x^3*b.σ r x*b.Δ r*b.U ω r * id

private theorem scale (h : b.Exterior l u) (hr : r ∈ Ioo l u) (hx : p 1 ∈ Ioo (-1) 1)
    (hv : v 0 = 0) : b.scaled (p 1) v r =
      b.Ξ^2*b.J (p 1)*b.σ r (p 1)*pair (b.metric (axis p 0 r)) v v := by
  rw [cyclic _ _ _ _ hv hv,axis_same,axis_other p (by decide : (1 : Fin 4) ≠ 0)]
  have := h.sig hr (p 1)
  have := h.angular hx
  have := h.xi
  field_simp
  unfold scaled
  ring

theorem radial_turn (h : b.Exterior l u) (hr : p 0 ∈ Ioo l u) (hx : p 1 ∈ Ioo (-1) 1)
    (hb : 0 ≤ b.B ω (p 0) (p 1)) (crit : 4*p 0*ω*b.Δ (p 0)+b.U ω (p 0)*deriv b.Δ (p 0) = 0) :
    acceleration b p (b.ray ω (p 0) (p 1)) 0 = 0 := by
  let w := b.ray ω (p 0) (p 1)
  let g := fun t => pair (b.metric (axis p 0 t)) w w
  have dg : HasDerivAt g (deriv g (p 0)) (p 0) :=
    (h.quad_rate hr hx 0 w).differentiableAt.hasDerivAt
  have g0 : g (p 0) = 0 := by simp only [g,axis_at]; exact light h hr hx hb
  have d := ((b.dSig (p 0) (p 1)).const_mul (b.Ξ^2*b.J (p 1))).mul dg
  rw [g0,mul_zero,zero_add] at d
  have eq := d.congr_of_eventuallyEq (show b.scaled (p 1) w =ᶠ[𝓝 (p 0)] _ from
    (eventually_mem_set.mpr (Ioo_mem_nhds hr.1 hr.2)).mono fun t ht => scale h ht hx rfl)
  have z := eq.unique (vanishes (h.delta hr) hb crit)
  have k := mul_pos (mul_pos (sq_pos_of_pos h.xi) (h.angular hx)) (h.sig hr (p 1))
  have zero := (mul_eq_zero.mp z).resolve_left k.ne'
  rw [h.turn hr hx (Or.inl rfl) rfl]
  exact mul_eq_zero_of_right _ zero

end Parameters

end TruthMines.Results.KerrDeSitterKillingObstruction
