import Mathlib

/-! Algebraic step only: the hand-derived critical force/gradient
equations and genericity in the exterior mass are not asserted here. -/

namespace ThreeAuxCriticalCoefficient

theorem critical_relation {K : Type*} [Field K] [CharZero K]
    (a b e o x y theta U P Z sigma nu L : K)
    (hb : b ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hZ : Z ≠ 0)
    (hO : sigma * U = (P / 3 - o / 2) * Z)
    (hA : L = sigma * (1 - theta) * U + nu * a * x / 2)
    (hB : nu * b * y / 2 = sigma * theta * U - b * Z / (2 * x))
    (hE : 4 * L = e * x * nu + P * Z / 3) :
    (4 * (1 - theta) + 2 * (2 * a - e) * x * theta / (b * y)) *
      (P / 3 - o / 2) - (2 * a - e) / y = P / 3 := by
  have hn : nu = 2 * sigma * theta * U / (b * y) - Z / (x * y) := by
    apply (mul_right_cancel₀ (mul_ne_zero hb hy))
    field_simp [hb, hx, hy] at hB ⊢
    linear_combination hB
  have hd : 4 * sigma * (1 - theta) * U + (2*a-e)*x*nu = P * Z / 3 := by
    linear_combination hE - 4 * hA
  apply (mul_right_cancel₀ hZ)
  calc
    _ = 4 * sigma * (1 - theta) * U + (2*a-e)*x*nu := by
      rw [hn]
      field_simp [hb, hx, hy]
      linear_combination -6 * (4 * (1 - theta) * b * y + 2 * (2*a-e) * x * theta) * hO
    _ = _ := by
      rw [hd]
      ring

theorem normalized_slope {K : Type*} [Field K] [CharZero K]
    (a b e x y theta : K) (hby : b * y ≠ 0) (hL : a + e ≠ 0)
    (h : b * y = (a + e) * x) :
    4 * (1 - theta) + 2 * (2 * a - e) * x * theta / (b * y) =
      4 - 6 * e * theta / (a + e) := by
  obtain ⟨hb, hy⟩ := mul_ne_zero_iff.mp hby
  field_simp [hb, hy, hL]
  linear_combination - (2*a - e) * 2 * theta * h

theorem at_most_one_exterior_mass {K : Type*} [Field K] [CharZero K]
    (k o C P Q : K) (hk : k ≠ 1)
    (hp : k * (P / 3 - o / 2) - C = P / 3)
    (hq : k * (Q / 3 - o / 2) - C = Q / 3) :
    P = Q := by
  have h : (k - 1) * (P - Q) = 0 := by linear_combination 3 * hp - 3 * hq
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hk))

end ThreeAuxCriticalCoefficient
