module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TruthMines.PentagonalK3.CubicPencil

/-!
# Surfaces dominated by a product of two pentagonal curves

For `s` the curve `C_s : q s · y⁵ = x (x - 1) (x - s)` is the cyclic cover of the line of degree
five branched at `0, 1, s, ∞`.  The quotient of `C_s × C_t` by the diagonal action of the fifth
roots of unity has coordinates `(x₁, x₂, z)`, `z = y₂ / y₁`, and it is the pull-back of the pencil
of cubics of `TruthMines.PentagonalK3.CubicPencil` under `μ = z⁵`.  The hidden involution of the
pencil lifts to `z ↦ z⁻¹`, and the invariants `v = z + z⁻¹`, `X`, `Y = P (1 + z) / z³` satisfy

  `27 · q s · q t · Y² = (v + 2) (4 X³ - 12 · g s · g t · X + 2 · h s · h t + 27 · q s · q t · D₅ v)`,

where `D₅ v = v⁵ - 5 v³ + 5 v`, so that `D₅ (z + z⁻¹) = z⁵ + z⁻⁵`.

## Main statements

* `curves_to_surface`: the explicit map from `C_s × C_t` to the surface `OnSurface s t`.
* `exists_curve_points`: over an algebraically closed field, every regular point of the surface
  is in the image; so the map is dominant.
* `regular_surface_point`: the hypotheses of `exists_curve_points` are satisfiable.
-/

@[expose] public section

namespace TruthMines.PentagonalK3

variable {K : Type*} [Field K]

/-- The Dickson polynomial `D₅ v = v⁵ - 5 v³ + 5 v`, for which `D₅ (z + z⁻¹) = z⁵ + z⁻⁵`. -/
def D5 (v : K) : K := v ^ 5 - 5 * v ^ 3 + 5 * v

/-- The pentagonal curve `C_s : q s · y⁵ = x (x - 1) (x - s)`. -/
def OnCurve (s x y : K) : Prop := q s * y ^ 5 = F s x

/-- The affine surface
`27 · q s · q t · Y² = (v + 2) (4 X³ - 12 · g s · g t · X + 2 · h s · h t + 27 · q s · q t · D₅ v)`. -/
def OnSurface (s t v X Y : K) : Prop :=
  27 * q s * q t * Y ^ 2 = (v + 2) * (cubic s t X + 27 * q s * q t * D5 v)

/-- The equation of the surface at `(z + z⁻¹, X, P (1 + z) / z³)` is a multiple of the equation
of the model at `(z⁵, X, P)`. -/
theorem surface_sub_model (s t X P : K) {z : K} (hz : z ≠ 0) :
    27 * q s * q t * (P * (1 + z) / z ^ 3) ^ 2
        - (z + z⁻¹ + 2) * (cubic s t X + 27 * q s * q t * D5 (z + z⁻¹))
      = (1 + z) ^ 2 / z ^ 6
        * (27 * q s * q t * (P ^ 2 - (z ^ 5) ^ 2 - 1) - z ^ 5 * cubic s t X) := by
  simp only [D5]
  field_simp
  ring

theorem OnModel.surface {s t z X P : K} (hz : z ≠ 0) (hM : OnModel s t (z ^ 5) X P) :
    OnSurface s t (z + z⁻¹) X (P * (1 + z) / z ^ 3) := by
  have key := surface_sub_model s t X P hz
  unfold OnModel at hM
  rw [hM, sub_self, mul_zero] at key
  exact sub_eq_zero.mp key

theorem OnSurface.model {s t z X Y : K} (hz : z ≠ 0) (hz1 : 1 + z ≠ 0)
    (hS : OnSurface s t (z + z⁻¹) X Y) : OnModel s t (z ^ 5) X (Y * z ^ 3 / (1 + z)) := by
  have key := surface_sub_model s t X (Y * z ^ 3 / (1 + z)) hz
  have hY : Y * z ^ 3 / (1 + z) * (1 + z) / z ^ 3 = Y := by
    field_simp
  unfold OnSurface at hS
  rw [hY, hS, sub_self] at key
  have hc : (1 + z) ^ 2 / z ^ 6 ≠ 0 := div_ne_zero (pow_ne_zero 2 hz1) (pow_ne_zero 6 hz)
  exact sub_eq_zero.mp ((mul_eq_zero.mp key.symm).resolve_left hc)

/-- Two points of the curves `C_s`, `C_t` give a point of the member `μ = (y₂ / y₁)⁵` of the
pencil of cubics. -/
theorem OnCurve.pencil {s t x₁ y₁ x₂ y₂ : K} (hy₁ : y₁ ≠ 0) (h₁ : OnCurve s x₁ y₁)
    (h₂ : OnCurve t x₂ y₂) : OnPencil s t ((y₂ / y₁) ^ 5) x₁ x₂ := by
  unfold OnCurve at h₁ h₂
  unfold OnPencil
  have hpow : (y₂ / y₁) ^ 5 * y₁ ^ 5 = y₂ ^ 5 := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 5 hy₁)]
  rw [← h₁, ← h₂]
  linear_combination q t * q s * hpow

theorem OnCurve.x_ne_zero {s x y : K} (hs : q s ≠ 0) (hy : y ≠ 0) (hC : OnCurve s x y) :
    x ≠ 0 := by
  intro h0
  have hC' : q s * y ^ 5 = F s x := hC
  rw [h0] at hC'
  exact mul_ne_zero hs (pow_ne_zero 5 hy) (by simpa [F] using hC')

/-- **The map from `C_s × C_t` to the surface.** Points `(x₁, y₁) ∈ C_s`, `(x₂, y₂) ∈ C_t` with
`y₁ y₂ ≠ 0` give, with `z = y₂ / y₁`, the point `(z + z⁻¹, Xc, Pc · (1 + z) / z³)` of the
surface. -/
theorem curves_to_surface {s t x₁ y₁ x₂ y₂ : K} (h2 : (2 : K) ≠ 0) (hs : q s ≠ 0)
    (ht : q t ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (h₁ : OnCurve s x₁ y₁)
    (h₂ : OnCurve t x₂ y₂) :
    OnSurface s t (y₂ / y₁ + (y₂ / y₁)⁻¹) (Xc s t ((y₂ / y₁) ^ 5) x₁ x₂)
      (Pc s t ((y₂ / y₁) ^ 5) x₁ x₂ * (1 + y₂ / y₁) / (y₂ / y₁) ^ 3) :=
  ((h₁.pencil hy₁ h₂).model h2 hs ht (h₁.x_ne_zero hs hy₁) (h₂.x_ne_zero ht hy₂)).surface
    (div_ne_zero hy₂ hy₁)

/-- **Dominance.** Over an algebraically closed field, every point `(z + z⁻¹, X, Y)` of the
surface whose associated point of the model is regular is the image of a pair of points of the
curves `C_s`, `C_t` under the map of `curves_to_surface`. -/
theorem exists_curve_points [IsAlgClosed K] {s t z X Y : K} (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) (hs : q s ≠ 0) (ht : q t ≠ 0) (hz : z ≠ 0) (hz1 : 1 + z ≠ 0)
    (hS : OnSurface s t (z + z⁻¹) X Y)
    (hreg : IsRegular s t (z ^ 5) X (Y * z ^ 3 / (1 + z))) :
    ∃ x₁ y₁ x₂ y₂ : K, OnCurve s x₁ y₁ ∧ OnCurve t x₂ y₂ ∧ y₁ ≠ 0 ∧ y₂ / y₁ = z
      ∧ Xc s t ((y₂ / y₁) ^ 5) x₁ x₂ = X
      ∧ Pc s t ((y₂ / y₁) ^ 5) x₁ x₂ * (1 + y₂ / y₁) / (y₂ / y₁) ^ 3 = Y := by
  have hF := hreg.F_ne
  obtain ⟨hpen, hX, hP⟩ :=
    (hS.model hz hz1).pencil h2 h3 hs ht (pow_ne_zero 5 hz) hreg
  generalize xPt s t (z ^ 5) X (Y * z ^ 3 / (1 + z)) = x at hF hpen hX hP
  generalize yPt s t (z ^ 5) X (Y * z ^ 3 / (1 + z)) = y at hpen hX hP
  obtain ⟨y₁, hy₁⟩ := IsAlgClosed.exists_pow_nat_eq (F s x / q s) (show 0 < 5 by norm_num)
  have hy₁0 : y₁ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hy₁
    exact div_ne_zero hF hs hy₁.symm
  have hz' : z * y₁ / y₁ = z := mul_div_cancel_right₀ z hy₁0
  refine ⟨x, y₁, y, z * y₁, ?_, ?_, hy₁0, hz', ?_, ?_⟩
  · unfold OnCurve
    rw [hy₁, mul_div_cancel₀ _ hs]
  · unfold OnPencil at hpen
    unfold OnCurve
    have e : q t * (z ^ 5 * (F s x / q s)) = q t * z ^ 5 * F s x / q s := by ring
    rw [mul_pow, hy₁, e, hpen, mul_div_cancel_left₀ _ hs]
  · rw [hz']
    exact hX
  · rw [hz', hP]
    field_simp

/-- The hypotheses of `exists_curve_points` are satisfiable: for `s = t = 7/2` the point
`(z, X, Y) = (1, 15/2, -36/35)` lies on the surface and its point of the model is regular. -/
theorem regular_surface_point [CharZero K] :
    OnSurface (7 / 2 : K) (7 / 2) (1 + 1⁻¹) (15 / 2) (-36 / 35)
      ∧ IsRegular (7 / 2 : K) (7 / 2) (1 ^ 5) (15 / 2) (-36 / 35 * 1 ^ 3 / (1 + 1)) := by
  refine ⟨?_, ?_⟩
  · norm_num [OnSurface, cubic, q, g, h, D5]
  · have e : (-36 / 35 * 1 ^ 3 / (1 + 1) : K) = -18 / 35 := by norm_num
    rw [e, one_pow]
    exact isRegular_example.2

end TruthMines.PentagonalK3
