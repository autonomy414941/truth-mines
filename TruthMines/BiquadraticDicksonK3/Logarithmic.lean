module

public import TruthMines.BiquadraticDicksonK3.Partials
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Logarithmic differential on the product

Evaluate on arbitrary derivations which kill the parameters. The
difference of the two slopes of the cyclic covers is the same signed
discriminant that occurs in the quotient.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

variable {K : Type*} [Field K] [CharZero K]

structure Fixed (p : Parameters K) (D : Tangent K) : Prop where
  t : D p.t = 0
  u : D p.u = 0
  a : D p.a = 0
  d : D p.d = 0

omit [CharZero K] in
theorem Kills.fixed {L : Type*} [Field L] {i : K →+* L} {D : Tangent L}
    (h : Kills i D) (p : Parameters K) : Fixed (p.map i) D :=
  ⟨h p.t, h p.u, h p.a, h p.d⟩

def logD (D : Tangent K) (x : K) : K := D x / x

omit [CharZero K] in
theorem log_ratio (D : Tangent K) {x c y : K} (hx : x ≠ 0) (hc : c ≠ 0) (hy : y ≠ 0)
    (dc : D c = 0) : logD D (x / (c * y)) = logD D x - logD D y := by
  rw [logD, logD, logD, D.leibniz_div, D.leibniz, dc]
  simp only [smul_eq_mul, mul_zero, add_zero]
  field_simp

def slope (t x v : K) : K := (x ^ 8 - t / x ^ 8) / v ^ 10

theorem log_cover (D : Tangent K) {x v t : K} (hx : x ≠ 0) (hv : v ≠ 0)
    (h : v ^ 10 = branch t x) (ht : D t = 0) :
    logD D v = 4 / 5 * slope t x v * logD D x := by
  have he := congrArg D h
  unfold branch at he
  simp only [map_add, map_sub, D.leibniz_div, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    ht, D.map_one_eq_zero, zero_add, sub_zero, mul_zero, zero_sub] at he
  norm_num at he
  unfold logD slope
  field_simp at he ⊢
  linear_combination he / 2

omit [CharZero K] in
private theorem inv_sum (D : Tangent K) {z : K} (hz : z ≠ 0) :
    D (z + z⁻¹) = (z - z⁻¹) * logD D z := by
  rw [map_add, D.leibniz_inv, smul_eq_mul, logD]
  field_simp
  ring

omit [CharZero K] in
private theorem log_square (D : Tangent K) {z : K} (hz : z ≠ 0) :
    logD D (z ^ 2) = 2 * logD D z := by
  rw [logD, D.leibniz_pow, logD, nsmul_eq_mul, smul_eq_mul]
  norm_num
  field_simp

namespace Source

variable {p : Parameters K} (P : Source p)

theorem dr {D : Tangent K} (h : Fixed p D) :
    D P.r = 2 * P.q * (P.z - P.z⁻¹) * (logD D P.x - logD D P.y) := by
  have e : logD D P.z = logD D P.x - logD D P.y :=
    log_ratio D P.x_ne p.a_ne P.y_ne h.a
  rw [r, D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, q, inv_sum D P.z_ne, e]
  norm_num
  ring

theorem dX {D : Tangent K} (h : Fixed p D) :
    D P.X = 8 / 5 * (P.s ^ 2 - (P.s ^ 2)⁻¹) *
      (slope p.t P.x P.v₁ * logD D P.x - slope p.u P.y P.v₂ * logD D P.y) := by
  have e : logD D P.s = logD D P.v₁ - logD D P.v₂ :=
    log_ratio D P.v₁_ne p.d_ne P.v₂_ne h.d
  rw [X, inv_sum D (pow_ne_zero 2 P.s_ne), log_square D P.s_ne, e,
    log_cover D P.x_ne P.v₁_ne P.first h.t, log_cover D P.y_ne P.v₂_ne P.second h.u]
  ring

omit [CharZero K] in
theorem slope_diff :
    slope p.t P.x P.v₁ - slope p.u P.y P.v₂ = -P.delta / P.v₁ ^ 10 := by
  unfold slope delta
  field_simp [P.v₂_ne, P.v₁_ne]
  ring

end Source


end TruthMines.BiquadraticDicksonK3
