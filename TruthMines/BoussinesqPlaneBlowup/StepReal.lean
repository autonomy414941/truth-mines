import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two estimates for a wave near the centre

At a fixed time and label, `T` and `S` are the stretching vector and its time derivative, `a` and `b` their
values at the centre. We compare the amplitude equation and the pressure coefficient with their values at the
centre. All data are at most `A`, and all differences at most `d`.
-/

set_option autoImplicit false

namespace TruthMines.BoussinesqPlaneBlowup

theorem abs_mul_le' {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x * y| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem abs_add_le' {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x + y| ≤ A + B :=
  (abs_add_le x y).trans (add_le_add hx hy)

theorem abs_sub_le' {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x - y| ≤ A + B :=
  (abs_sub x y).trans (add_le_add hx hy)

theorem abs_mul_sub_mul_le {A d x y x₀ y₀ : ℝ} (hx : |x| ≤ A) (hy : |y₀| ≤ A) (dx : |x - x₀| ≤ d)
    (dy : |y - y₀| ≤ d) : |x * y - x₀ * y₀| ≤ 2 * A * d := by
  have h1 := abs_add_le' (abs_mul_le' hx dy) (abs_mul_le' dx hy)
  rw [show x * (y - y₀) + (x - x₀) * y₀ = x * y - x₀ * y₀ by ring] at h1
  linarith

section

variable {A d T₀ T₁ S₀ S₁ a₀ a₁ b₀ b₁ β β₀ c c' c'' b s : ℝ}

/-- The bounds at one time and label. -/
structure StepBounds (A d T₀ T₁ S₀ S₁ a₀ a₁ b₀ b₁ β β₀ c c' c'' b s : ℝ) : Prop where
  one_le : 1 ≤ A
  nonneg : 0 ≤ d
  hT₀ : |T₀| ≤ A
  hT₁ : |T₁| ≤ A
  hS₀ : |S₀| ≤ A
  hS₁ : |S₁| ≤ A
  ha₀ : |a₀| ≤ A
  ha₁ : |a₁| ≤ A
  hb₀ : |b₀| ≤ A
  hb₁ : |b₁| ≤ A
  hβ : |β| ≤ A
  hβ₀ : |β₀| ≤ A
  hc : |c| ≤ A
  hc' : |c'| ≤ A
  hc'' : |c''| ≤ A
  hb : |b| ≤ A
  hs : |s| ≤ 8 * A ^ 4
  dT₀ : |T₀ - a₀| ≤ d
  dT₁ : |T₁ - a₁| ≤ d
  dS₀ : |S₀ - b₀| ≤ d
  dS₁ : |S₁ - b₁| ≤ d
  dβ : |β - β₀| ≤ d

namespace StepBounds

variable (h : StepBounds A d T₀ T₁ S₀ S₁ a₀ a₁ b₀ b₁ β β₀ c c' c'' b s)
include h

theorem pow_le {m n : ℕ} (hmn : m ≤ n) : A ^ m ≤ A ^ n := pow_le_pow_right₀ h.one_le hmn

theorem force₀ : |s * a₀| ≤ 8 * A ^ 5 := (abs_mul_le' h.hs h.ha₀).trans (le_of_eq (by ring))

theorem force₁ : |b + s * a₁| ≤ 9 * A ^ 5 := by
  have h1 := abs_add_le' h.hb (abs_mul_le' h.hs h.ha₁)
  have h2 := h.pow_le (show 1 ≤ 5 by norm_num)
  rw [pow_one] at h2
  linarith

/-- The amplitude equation, for the value at the centre. -/
theorem residual (hs : s * (a₀ ^ 2 + a₁ ^ 2) = (a₀ ^ 2 + a₁ ^ 2) * c'' +
      2 * (a₀ * b₀ + a₁ * b₁) * c' - a₁ * (β₀ * c + b)) :
    |T₀ * (s * a₀) + T₁ * (b + s * a₁) - ((T₀ ^ 2 + T₁ ^ 2) * c'' +
      2 * (T₀ * S₀ + T₁ * S₁) * c' - β * T₁ * c)| ≤ 32 * A ^ 5 * d := by
  have hd := h.nonneg
  have h25 : A ^ 2 * d ≤ A ^ 5 * d := mul_le_mul_of_nonneg_right (h.pow_le (by norm_num)) hd
  have e : T₀ * (s * a₀) + T₁ * (b + s * a₁) - ((T₀ ^ 2 + T₁ ^ 2) * c'' +
      2 * (T₀ * S₀ + T₁ * S₁) * c' - β * T₁ * c) =
      (((T₀ - a₀) * (s * a₀) + (T₁ - a₁) * (b + s * a₁)) -
        ((T₀ * T₀ - a₀ * a₀) + (T₁ * T₁ - a₁ * a₁)) * c'') -
        2 * ((T₀ * S₀ - a₀ * b₀) + (T₁ * S₁ - a₁ * b₁)) * c' + (β * T₁ - β₀ * a₁) * c := by
    linear_combination hs
  rw [e]
  refine (abs_add_le' (abs_sub_le' (abs_sub_le' (abs_add_le' (abs_mul_le' h.dT₀ h.force₀)
    (abs_mul_le' h.dT₁ h.force₁)) (abs_mul_le' (abs_add_le' (abs_mul_sub_mul_le h.hT₀ h.ha₀ h.dT₀ h.dT₀)
      (abs_mul_sub_mul_le h.hT₁ h.ha₁ h.dT₁ h.dT₁)) h.hc''))
    (abs_mul_le' (abs_mul_le' (le_of_eq (abs_of_pos two_pos)) (abs_add_le'
      (abs_mul_sub_mul_le h.hT₀ h.hb₀ h.dT₀ h.dS₀) (abs_mul_sub_mul_le h.hT₁ h.hb₁ h.dT₁ h.dS₁))) h.hc'))
    (abs_mul_le' (abs_mul_sub_mul_le h.hβ h.ha₁ h.dβ h.dT₁) h.hc)).trans ?_
  have h5 : 0 ≤ A ^ 5 * d := mul_nonneg (pow_nonneg (by linarith [h.one_le]) 5) hd
  nlinarith

/-- The pressure coefficient of the wave is at most its value at the centre, up to small errors. -/
theorem pressure {y y' E ν Y : ℝ} (hE : 0 ≤ E) (hE1 : E ≤ 1) (hν : 0 ≤ ν) (hy : |y| ≤ Y) (hy' : |y'| ≤ Y)
    (hQ : -(β₀ * c + b) * a₀ - 2 * c' * (b₀ * a₁ - b₁ * a₀) ≤ ν) :
    |(-((y + E * c) * β) * T₀ - 2 * (y' + E * c') * (S₀ * T₁ - S₁ * T₀) +
      (E * (s * a₀) * T₁ - E * (b + s * a₁) * T₀)) -
        E * (-(β₀ * c + b) * a₀ - 2 * c' * (b₀ * a₁ - b₁ * a₀))| ≤ 5 * A ^ 2 * Y + 32 * A ^ 5 * (E * d) ∧
    -((y + E * c) * β) * T₀ - 2 * (y' + E * c') * (S₀ * T₁ - S₁ * T₀) +
      (E * (s * a₀) * T₁ - E * (b + s * a₁) * T₀) ≤ ν + (5 * A ^ 2 * Y + 32 * A ^ 5 * (E * d)) := by
  have hd := h.nonneg
  have hA := h.one_le
  have h25 : A ^ 2 * d ≤ A ^ 5 * d := mul_le_mul_of_nonneg_right (h.pow_le (by norm_num)) hd
  have h5 : 0 ≤ A ^ 5 * d := mul_nonneg (pow_nonneg (by linarith) 5) hd
  have k1 : |(-(y * (β * T₀)) - 2 * y' * (S₀ * T₁ - S₁ * T₀))| ≤ 5 * A ^ 2 * Y := by
    refine (abs_sub_le' (A := Y * (A * A)) (by rw [abs_neg]; exact abs_mul_le' hy (abs_mul_le' h.hβ h.hT₀))
      (abs_mul_le' (abs_mul_le' (le_of_eq (abs_of_pos two_pos)) hy')
        (abs_sub_le' (abs_mul_le' h.hS₀ h.hT₁) (abs_mul_le' h.hS₁ h.hT₀)))).trans (le_of_eq (by ring))
  have k2 : |(-((β * T₀ - β₀ * a₀) * c) - 2 * c' * ((S₀ * T₁ - b₀ * a₁) - (S₁ * T₀ - b₁ * a₀))) +
      (s * a₀ * (T₁ - a₁) - (b + s * a₁) * (T₀ - a₀))| ≤ 32 * A ^ 5 * d := by
    refine (abs_add_le' (abs_sub_le' (A := 2 * A * d * A) (by
      rw [abs_neg]; exact abs_mul_le' (abs_mul_sub_mul_le h.hβ h.ha₀ h.dβ h.dT₀) h.hc)
      (abs_mul_le' (abs_mul_le' (le_of_eq (abs_of_pos two_pos)) h.hc')
        (abs_sub_le' (abs_mul_sub_mul_le h.hS₀ h.ha₁ h.dS₀ h.dT₁)
          (abs_mul_sub_mul_le h.hS₁ h.ha₀ h.dS₁ h.dT₀))))
      (abs_sub_le' (abs_mul_le' h.force₀ h.dT₁) (abs_mul_le' h.force₁ h.dT₀))).trans ?_
    nlinarith
  have e : (-((y + E * c) * β) * T₀ - 2 * (y' + E * c') * (S₀ * T₁ - S₁ * T₀) +
      (E * (s * a₀) * T₁ - E * (b + s * a₁) * T₀)) -
        E * (-(β₀ * c + b) * a₀ - 2 * c' * (b₀ * a₁ - b₁ * a₀)) =
      (-(y * (β * T₀)) - 2 * y' * (S₀ * T₁ - S₁ * T₀)) +
        E * ((-((β * T₀ - β₀ * a₀) * c) - 2 * c' * ((S₀ * T₁ - b₀ * a₁) - (S₁ * T₀ - b₁ * a₀))) +
          (s * a₀ * (T₁ - a₁) - (b + s * a₁) * (T₀ - a₀))) := by ring
  have k3 : |(-((y + E * c) * β) * T₀ - 2 * (y' + E * c') * (S₀ * T₁ - S₁ * T₀) +
      (E * (s * a₀) * T₁ - E * (b + s * a₁) * T₀)) -
        E * (-(β₀ * c + b) * a₀ - 2 * c' * (b₀ * a₁ - b₁ * a₀))| ≤
        5 * A ^ 2 * Y + 32 * A ^ 5 * (E * d) := by
    rw [e]
    refine (abs_add_le' k1 (abs_mul_le' (le_of_eq (abs_of_nonneg hE)) k2)).trans (le_of_eq (by ring))
  refine ⟨k3, ?_⟩
  have k4 := (abs_le.1 k3).2
  have k5 : E * (-(β₀ * c + b) * a₀ - 2 * c' * (b₀ * a₁ - b₁ * a₀)) ≤ ν := by nlinarith
  linarith

end StepBounds

end

end TruthMines.BoussinesqPlaneBlowup
