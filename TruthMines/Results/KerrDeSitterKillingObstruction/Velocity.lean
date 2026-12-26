module

public import TruthMines.Results.KerrDeSitterKillingObstruction.Factors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Null directions tangent to the band for zero stationary energy.
Their cyclic components are polynomial even at the boundary of the band. -/
@[expose] public noncomputable section
open Set Filter Matrix
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Coordinate
namespace TruthMines.Results.KerrDeSitterKillingObstruction

namespace Parameters

def ray (b : Parameters) (ω r x : ℝ) : V :=
  ![0,
    b.J x * Real.sqrt (b.Δ r*b.B ω r x),
    b.Ξ*(b.A r*b.U ω r*b.J x - b.a*(1-x^2)*b.W ω x*b.Δ r),
    b.Ξ*(b.a*b.U ω r*b.J x - b.W ω x*b.Δ r)]

theorem cyclic (b : Parameters) (p u v : V) (hu : u 0 = 0) (hv : v 0 = 0) :
    pair (b.metric p) u v = b.σ (p 0) (p 1) / b.J (p 1) * u 1 * v 1 +
      (-b.Δ (p 0)*(u 2-b.a*(1-p 1^2)*u 3)*(v 2-b.a*(1-p 1^2)*v 3) +
        b.J (p 1)*(b.a*u 2-b.A (p 0)*u 3)*(b.a*v 2-b.A (p 0)*v 3)) /
        (b.Ξ^2*b.σ (p 0) (p 1)) := by
  simp [pair,mulVec,dotProduct,Fin.sum_univ_four,metric,hu,hv]
  ring

variable {b : Parameters} {l u ω r x : ℝ} {p : V}

@[simp] theorem radial (b : Parameters) (ω r x : ℝ) : b.ray ω r x 0 = 0 := rfl

theorem first (b : Parameters) (ω r x : ℝ) :
    b.ray ω r x 2 - b.a*(1-x^2)*b.ray ω r x 3 =
      b.Ξ*b.σ r x*b.U ω r*b.J x := by
  simp [ray]
  unfold σ A
  ring

theorem second (b : Parameters) (ω r x : ℝ) :
    b.a*b.ray ω r x 2 - b.A r*b.ray ω r x 3 =
      b.Ξ*b.σ r x*b.W ω x*b.Δ r := by
  simp [ray]
  unfold σ A
  ring

theorem rate (b : Parameters) (ω r x : ℝ) :
    b.ray ω r x 3 - ω*b.ray ω r x 2 = b.Ξ*b.B ω r x := by
  simp [ray,B,U,W]
  ring

theorem lat_sq (hd : 0 < b.Δ r) (hb : 0 ≤ b.B ω r x) :
    (b.ray ω r x 1)^2 = b.J x^2*(b.Δ r*b.B ω r x) := by
  simp [ray,mul_pow,Real.sq_sqrt (mul_nonneg hd.le hb)]

theorem nonzero_ray (h : b.Exterior l u) (hr : r ∈ Ioo l u) (hx : x ∈ Ioo (-1) 1)
    (hu : b.U ω r ≠ 0) : b.ray ω r x ≠ 0 := by
  intro zero
  have z := b.first ω r x
  rw [zero] at z
  simp only [Pi.zero_apply,mul_zero,sub_zero] at z
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h.xi.ne' (h.sig hr _).ne') hu)
    (h.angular hx).ne' z.symm

theorem orthogonal (b : Parameters) (ω : ℝ) (p : V) :
    pair (b.metric p) (stationary ω) (b.ray ω (p 0) (p 1)) = 0 := by
  rw [cyclic _ _ _ _ rfl rfl,first,second]
  simp [stationary,U,W]
  left
  ring

theorem light (h : b.Exterior l u) (hr : p 0 ∈ Ioo l u) (hx : p 1 ∈ Ioo (-1) 1)
    (hb : 0 ≤ b.B ω (p 0) (p 1)) :
    pair (b.metric p) (b.ray ω (p 0) (p 1)) (b.ray ω (p 0) (p 1)) = 0 := by
  rw [cyclic _ _ _ _ rfl rfl,first,second,mul_assoc _ (b.ray _ _ _ 1),← sq,
    lat_sq (h.delta hr) hb]
  have := h.xi
  have := h.sig hr (p 1)
  have := h.angular hx
  field_simp
  unfold B
  ring

end Parameters

end TruthMines.Results.KerrDeSitterKillingObstruction
