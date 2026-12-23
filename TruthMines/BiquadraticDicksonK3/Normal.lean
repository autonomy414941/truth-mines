module

public import TruthMines.BiquadraticDicksonK3.Polar
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# The only possible normal direction

In a fourth power proportional to (a - e y)⁴ the first and third
coefficients, and separately the second and fourth, have incompatible
ratios with the two derivatives of D₅ unless e = 0. The projective
transformation is consequently diagonal on the line at infinity.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

variable {K : Type*} [Field K] [CharZero K]

private theorem pure_fourth {P a e J F : K} (hp : P ≠ 0)
    (h₄ : 5*J - P*e^4 = 0) (h₃ : -10*F + 4*P*a*e^3 = 0)
    (h₂ : -15*J - 6*P*a^2*e^2 = 0) (h₁ : 20*F + 4*P*a^3*e = 0) :
    e = 0 ∧ J = 0 ∧ F = 0 := by
  have he : e = 0 := by
    by_contra h
    have hA : e^2 + 2*a^2 = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero
        (show (-3 : K) ≠ 0 by norm_num) hp) (pow_ne_zero 2 h))
      linear_combination h₂ + 3*h₄
    have ha : a ≠ 0 := fun v => h (by simpa [v] using hA)
    have hB : a^2 + 2*e^2 = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (show (4 : K) ≠ 0 by norm_num) hp) ha) h)
      linear_combination h₁ + 2*h₃
    exact pow_ne_zero 2 h (by linear_combination (2*hB - hA) / 3)
  subst e
  exact ⟨rfl, by linear_combination h₄ / 5, by linear_combination -h₃ / 10⟩

theorem polar_rigid {B C j d f D a e P : K} (hD : D ≠ 0) (hp : P ≠ 0)
    (h : ∀ y : K, polar B C j d f (D*y) D = P*(a-e*y)^4) :
    e = 0 ∧ j = 0 ∧ f = 0 := by
  let J := j * D^4
  let F := f * D^4
  have hc := quintic_coeff (a := 0) (b := 5*J - P*e^4) (c := -10*F + 4*P*a*e^3)
    (d := -15*J - 6*P*a^2*e^2) (e := 20*F + 4*P*a^3*e)
    (f := (5*j - 16*d*B + 5*f*(2*B+C))*D^4 - P*a^4) (by
      intro y
      have he := h y
      unfold polar at he
      unfold J F
      linear_combination he)
  obtain ⟨he,hj,hf⟩ := pure_fourth hp hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1
  exact ⟨he, (mul_eq_zero.mp hj).resolve_right (pow_ne_zero _ hD),
    (mul_eq_zero.mp hf).resolve_right (pow_ne_zero _ hD)⟩

theorem Transforms.diagonal {b c B C a j k d e f g h : K}
    (p : Transforms b c B C a j k d e f g h) (hb : b ≠ 0)
    (hD : a*g-k*e ≠ 0) (hh : h ≠ 0) : e = 0 ∧ j = 0 ∧ f = 0 :=
  polar_rigid hD (mul_ne_zero (mul_ne_zero (by norm_num) hh) hb) p.normal_image


end TruthMines.BiquadraticDicksonK3
