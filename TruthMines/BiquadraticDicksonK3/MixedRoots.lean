module

public import TruthMines.BiquadraticDicksonK3.CharacterComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Passing from pairs of eigenvalues to the comparison quartic

For each rank-two pair take its trace and the trace of the pair
obtained by dividing the weight by the two entries. The conjugate
second factor gives the normalized tensor entries r/u. Raising to
80 n removes both the square and the explicitly computed phase.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

namespace Sample

open Polynomial

variable {K : Type*} [Field K] [CharZero K]

theorem trace_nonzero {z : K} (hz : IsPrimitiveRoot z 40)
    {a b : K} {v : Coordinates} {p : ℕ} (hb : v.b ≠ 0)
    (h : 2*(a*b - 2*p) = v.atPoint (xval z) (yval z)) : a*b ≠ 0 := by
  intro he
  rw [he] at h
  unfold Coordinates.atPoint at h
  have hc := four_scalars (xval_sq hz) (yval_sq hz) (a := v.a + 4*(p:ℚ)) (b := v.b)
    (c := v.c) (d := v.d) (by push_cast; linear_combination -h)
  exact hb (Int.cast_eq_zero.mp hc.2.1)

private theorem ratio_trace {p r s : K} (hp : p ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) :
    r/s + (r/s)⁻¹ = 2*((r+s)*(p/r+p/s) - 2*p)/(2*p) := by
  field_simp
  ring

omit [CharZero K] in
private theorem remove_phase {p r s u v z : K} {k : ℕ} (hp : p ≠ 0)
    (hr : r ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (h₁ : r+s ≠ 0) (h₂ : u+v ≠ 0)
    (h : (r+s)*(p/u+p/v) = z^k*((u+v)*(p/r+p/s))) :
    (r/u)^2 = z^k * ((r/s)*(v/u)) := by
  field_simp at h
  field_simp
  apply mul_left_cancel₀ (mul_ne_zero h₁ h₂)
  linear_combination h

theorem mixed_roots {p g k n : ℕ} {a b : Coordinates} {z r s u v : K}
    (hz : IsPrimitiveRoot z 40) (hd : TraceData p g k a b z) (hp : (p:K) ≠ 0)
    (ha : a.b ≠ 0) (hb : b.b ≠ 0)
    (hr : r ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (e₁ : charSum p g 2 z = r+s) (e₂ : charSum p g 2 z⁻¹ = p/r+p/s)
    (e₃ : charSum p g 8 z = u+v) (e₄ : charSum p g 8 z⁻¹ = p/u+p/v) :
    (fromSums p g (40*n) z).IsRoot ((r/u)^(80*n)) := by
  have h₁ := trace_nonzero hz ha hd.first
  have h₂ := trace_nonzero hz hb hd.second
  rw [e₁] at h₁
  rw [e₃] at h₂
  have h := hd.phase
  rw [e₁, e₂, e₃, e₄] at h
  have e := remove_phase hp hr hs hu hv (left_ne_zero_of_mul h₁) (left_ne_zero_of_mul h₂) h
  have hp' : 2*(p:K) ≠ 0 := mul_ne_zero (by norm_num) hp
  have H : (r/u)^(80*n) = (r/s)^(40*n) * (v/u)^(40*n) := by
    rw [show 80*n = 2*(40*n) by ring, pow_mul, e, mul_pow, ← pow_mul,
      show k*(40*n) = 40*(k*n) by ring, pow_mul, hz.pow_eq_one, one_pow, one_mul, mul_pow]
  have eA : r/s+(r/s)⁻¹ = input p g 2 z / (2*p) := by
    rw [input, e₁, e₂]
    exact ratio_trace hp hr hs
  have eB : v/u+(v/u)⁻¹ = input p g 8 z / (2*p) := by
    rw [input, e₃, e₄, add_comm u v, add_comm ((p:K)/u)]
    exact ratio_trace hp hv hu
  rw [fromSums, power_formula hp' (div_ne_zero hr hs) eA, power_formula hp' (div_ne_zero hv hu) eB,
      tensor_roots (pow_ne_zero _ (div_ne_zero hr hs)) (pow_ne_zero _ (div_ne_zero hv hu)), H,
      IsRoot.def]
  simp

end Sample


end TruthMines.BiquadraticDicksonK3
