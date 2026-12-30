module

public import TruthMines.Results.PlaneDiscriminants.Statement
import Mathlib.Tactic.Ring

/-! Divided values and unique ordered pairs for each ratio. -/

public section

namespace TruthMines.Results.PlaneDiscriminants

open Finset

variable {K : Type*} [Field K]

theorem denominator {x : K} (h : x ≠ -1) : 1 + x ≠ 0 :=
  fun he => h (eq_neg_of_add_eq_zero_right he)

namespace Collision

variable {n : ℕ} {x y x' y' : K}

theorem swap (h : Collision n x y) : Collision n y x :=
  ⟨h.2.1, h.1, Ne.symm h.2.2.1, h.2.2.2.symm⟩

theorem cross (h : Collision n x y) : x ^ n * (1 + y) = y ^ n * (1 + x) :=
  (div_eq_div_iff (denominator h.1) (denominator h.2.1)).mp h.2.2.2

theorem snd_ne (h : Collision n x y) (hn : 0 < n) : y ≠ 0 := by
  intro hy
  have hx : x ≠ 0 := fun he => h.2.2.1 (he.trans hy.symm)
  have he := h.cross
  rw [hy, zero_pow hn.ne', zero_mul] at he
  exact mul_ne_zero (pow_ne_zero _ hx) (by simp) he

theorem ratio_allowed (h : Collision n x y) (hn : 0 < n) :
    x / y ≠ 0 ∧ x / y ≠ 1 :=
  ⟨div_ne_zero (h.swap.snd_ne hn) (h.snd_ne hn),
    fun he => h.2.2.1 ((div_eq_one_iff_eq (h.snd_ne hn)).mp he)⟩

theorem linear (h : Collision n x y) (hn : 0 < n) {u : K} (hu : x / y = u) :
    (u ^ n - u) * y = 1 - u ^ n := by
  have hy := h.snd_ne hn
  have hxy : x = u * y := (div_eq_iff hy).mp hu
  have he : u ^ n * (1 + y) = 1 + u * y := by
    apply mul_left_cancel₀ (pow_ne_zero n hy)
    calc
      y ^ n * (u ^ n * (1 + y)) = (u * y) ^ n * (1 + y) := by rw [mul_pow]; ring
      _ = y ^ n * (1 + u * y) := by rw [← hxy, h.cross]
  calc
    (u ^ n - u) * y = (u ^ n * (1 + y) - (1 + u * y)) + (1 - u ^ n) := by ring
    _ = 1 - u ^ n := by rw [he, sub_self, zero_add]

theorem unique (h : Collision n x y) (hn : 0 < n) (h' : Collision n x' y')
    (hr : x / y = x' / y') : x = x' ∧ y = y' := by
  have h1 := h.linear hn hr
  have h2 := h'.linear hn rfl
  have hd : (x' / y') ^ n - x' / y' ≠ 0 := by
    intro hz
    rw [hz, zero_mul, sub_eq_zero.mp hz] at h1
    exact (h'.ratio_allowed hn).2 (sub_eq_zero.mp h1.symm).symm
  have he := mul_left_cancel₀ hd (h1.trans h2.symm)
  subst y'
  exact ⟨(div_left_inj' (h.snd_ne hn)).mp hr, rfl⟩

end Collision

end TruthMines.Results.PlaneDiscriminants
