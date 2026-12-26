module

public import TruthMines.Results.KerrDeSitterKillingObstruction.Polar
public import TruthMines.Results.KerrDeSitterKillingObstruction.Selection
public import TruthMines.Results.KerrDeSitterKillingObstruction.Form
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Factor the Pfaffian as x times a continuous function with a controlled
nonzero value at the selected equatorial zero. -/
@[expose] public noncomputable section
open Set Filter Matrix
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Coordinate
namespace TruthMines.Results.KerrDeSitterKillingObstruction

namespace Parameters

def R (b : Parameters) (ω : ℝ) (p : V) :=
  b.Ξ^2*(b.A (p 0)*killingForm b ω p 0 2 + b.a*killingForm b ω p 0 3)

def S (b : Parameters) (ω : ℝ) (p : V) :=
  b.Ξ^2*(b.a*(1-p 1^2)*killingForm b ω p 0 2 + killingForm b ω p 0 3)

def side (b : Parameters) (ω : ℝ) (p : V) :=
  -(b.R ω p*b.Y ω p + b.a*ω*b.Δ (p 0)*b.S ω p)/(b.σ (p 0) (p 1)*b.Ξ^4)

variable {b : Parameters} {l u r ω : ℝ} {p : V}

private theorem det (b : Parameters) (ω : ℝ) (p : V) :
    b.σ (p 0) (p 1)*b.Ξ^4*wedge b ω p =
      b.S ω p*(b.Ξ^2*(b.A (p 0)*killingForm b ω p 1 2+b.a*killingForm b ω p 1 3)) -
      b.R ω p*(b.Ξ^2*(b.a*(1-p 1^2)*killingForm b ω p 1 2+killingForm b ω p 1 3)) := by
  simp only [wedge,base_zero]
  unfold σ R S A
  ring

theorem Exterior.factor (h : b.Exterior l u) (hr : p 0 ∈ Ioo l u)
    (hx : p 1 ∈ Ioo (-1) 1) (ω : ℝ) : wedge b ω p = p 1*b.side ω p := by
  obtain ⟨a,c⟩ := polar h hr hx ω
  have z := b.det ω p
  rw [a,c] at z
  unfold side
  rw [← mul_div_assoc,eq_div_iff (mul_ne_zero (h.sig hr _).ne' (pow_ne_zero 4 h.xi.ne'))]
  linarith only [z]

private theorem y_value (h : b.Exterior l u) (hr : p 0 ∈ Ioo l u)
    (hx : p 1 = 0) (ω : ℝ) :
    p 0*b.Y ω p + b.a*b.electric ω (p 0) = b.H ω (p 0) := by
  have := h.xi
  have m := h.rad (Ioo_subset_Icc_self hr)
  have z := (radial_values ω hx m h).1
  rw [axis_at] at z
  rw [Y,hx,z]
  field_simp
  unfold H Ξ energy electric U A
  field_simp
  ring

theorem side_nonzero (h : b.Exterior l u) (hr : r ∈ Ioo l u) (w : ω ≠ 0)
    (z : b.N ω r = 0) (v : b.H ω r ≠ 0) : b.side ω ![r,0,0,0] ≠ 0 := by
  have e : b.electric ω r ≠ 0 := by
    have d := h.delta hr
    have p := h.rad (Ioo_subset_Icc_self hr)
    intro k
    rw [N,k,zero_pow (by decide : 2 ≠ 0),zero_sub] at z
    exact (show 0 < ω^2*r^2*b.Δ r from by positivity).ne' (neg_eq_zero.mp z)
  let p : V := ![r,0,0,0]
  have rr : p 0 ∈ Ioo l u := hr
  have xx : p 1 = 0 := rfl
  have pr : p 0 = r := rfl
  have eq := h.form rr xx ω
  obtain ⟨L,M⟩ := legs (h.rad (Ioo_subset_Icc_self hr)) h ω
  have u1 : b.R ω p = b.electric ω r := by simp [R,eq,pr,L]
  have u2 : b.S ω p = ω*r := by simp [S,eq,xx,pr,M]
  have y := y_value h rr xx ω
  rw [pr] at y
  change b.side ω p ≠ 0
  rw [side,u1,u2,pr]
  apply div_ne_zero _ (mul_ne_zero (h.sig hr _).ne' (pow_ne_zero 4 h.xi.ne'))
  apply neg_ne_zero.mpr
  intro bad
  apply mul_ne_zero e v
  unfold N at z
  linear_combination r * bad - b.electric ω r * y + b.a * z

end Parameters

end TruthMines.Results.KerrDeSitterKillingObstruction
