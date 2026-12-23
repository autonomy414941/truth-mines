module

public import TruthMines.BiquadraticDicksonK3.Rotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Real cyclotomic traces at orders eight and ten

The two traces have distinct quadratic fields of definition. On the
order-ten factor the trace is taken at the third power.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

variable {K : Type*} [Field K] {u v : K}

def xDeck (hu : IsPrimitiveRoot u 8) : Deck K :=
  (rootsOfUnity.mkOfPowEq u hu.pow_eq_one, 1)

def vDeck (hv : IsPrimitiveRoot v 10) : Deck K :=
  (1, rootsOfUnity.mkOfPowEq v hv.pow_eq_one)

@[simp] theorem xDeck_ξ (hu : IsPrimitiveRoot u 8) : (xDeck hu).ξ = u := rfl
@[simp] theorem xDeck_η (hu : IsPrimitiveRoot u 8) : (xDeck hu).η = 1 := rfl
@[simp] theorem vDeck_ξ (hv : IsPrimitiveRoot v 10) : (vDeck hv).ξ = 1 := rfl
@[simp] theorem vDeck_η (hv : IsPrimitiveRoot v 10) : (vDeck hv).η = v := rfl

def alpha (u : K) : K := u + u⁻¹

def beta (v : K) : K := v ^ 3 + (v ^ 3)⁻¹

theorem alpha_sq (hu : IsPrimitiveRoot u 8) : alpha u ^ 2 = 2 := by
  have hz := hu.ne_zero (by decide)
  have h : u ^ 4 = -1 :=
    (hu.pow (by decide) (show 8 = 4 * 2 by decide)).eq_neg_one_of_two_right
  unfold alpha
  field_simp
  linear_combination h

theorem beta_eq (hv : IsPrimitiveRoot v 10) : beta v ^ 2 - beta v - 1 = 0 := by
  let r := v ^ 3
  have hr : IsPrimitiveRoot r 10 := hv.pow_of_coprime 3 (by decide)
  have hz := hr.ne_zero (by decide)
  have e : r ^ 5 = -1 :=
    (hr.pow (by decide) (show 10 = 5 * 2 by decide)).eq_neg_one_of_two_right
  have hd : r + 1 ≠ 0 := by
    intro h
    apply hr.pow_ne_one_of_pos_of_lt (l := 2) (by decide) (by decide)
    rw [eq_neg_of_add_eq_zero_left h]
    simp
  have eq : r ^ 4 - r ^ 3 + r ^ 2 - r + 1 = 0 := by
    apply mul_left_cancel₀ hd
    linear_combination e
  change (r + r⁻¹) ^ 2 - (r + r⁻¹) - 1 = 0
  field_simp
  linear_combination eq

theorem sqrtFive_sq (hv : IsPrimitiveRoot v 10) : (1 - 2 * beta v) ^ 2 = 5 := by
  linear_combination 4 * beta_eq hv

theorem seventh (hv : IsPrimitiveRoot v 10) : v ^ 7 = (v ^ 3)⁻¹ := by
  apply mul_right_cancel₀ (pow_ne_zero 3 (hv.ne_zero (by decide)))
  rw [← pow_add, inv_mul_cancel₀ (pow_ne_zero 3 (hv.ne_zero (by decide)))]
  exact hv.pow_eq_one

theorem inv_distinct {n : ℕ} {r : K} (h : IsPrimitiveRoot r n) (hn : 2 < n) :
    r ≠ r⁻¹ := by
  intro e
  apply h.pow_ne_one_of_pos_of_lt (by decide) hn
  rw [sq]
  conv_lhs => lhs; rw [e]
  exact inv_mul_cancel₀ (h.ne_zero (by omega))


end TruthMines.BiquadraticDicksonK3
