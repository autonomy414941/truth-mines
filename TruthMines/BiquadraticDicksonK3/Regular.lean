module

public import TruthMines.BiquadraticDicksonK3.Branch
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Smoothness and transversality

The gradient criterion works on all three charts, including the
total flex at infinity. On the distinguished line the first partial
is nonzero at every intersection.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

variable {K : Type*} [Field K] [CharZero K] {b c : K}

namespace Good

theorem affine_regular (h : Good b c) {x r z : K} (hz : z ≠ 0)
    (hq : quintic b c (x * z) (r * z) z = 0)
    (hx : dxQ b c (x * z) (r * z) z = 0)
    (hr : drQ b c (x * z) (r * z) z = 0) : False := by
  rw [homogenize] at hq
  rw [eval_dxQ] at hx
  rw [eval_drQ] at hr
  have hx' := (mul_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right
    (pow_ne_zero _ hz))).resolve_left (by norm_num)
  have hr' := (mul_eq_zero.mp ((mul_eq_zero.mp hr).resolve_right
    (pow_ne_zero _ hz))).resolve_left (mul_ne_zero (by norm_num) h.1)
  have hx2 : d5 x ^ 2 = 4 := sub_eq_zero.mp (by rw [critical_five, hx']; ring)
  have hr2 : d4 (r - 2) ^ 2 = 4 := sub_eq_zero.mp (by rw [critical_four, hr']; ring)
  exact h.2 _ _ hx2 hr2 ((mul_eq_zero.mp hq).resolve_right (pow_ne_zero _ hz))

theorem nonsingular (h : Good b c) {x r z : K}
    (hq : quintic b c x r z = 0)
    (hx : dxQ b c x r z = 0) (hr : drQ b c x r z = 0) (hz : dzQ b c x r z = 0) :
    x = 0 ∧ r = 0 ∧ z = 0 := by
  by_cases ez : z = 0
  · subst z
    have ex : x = 0 := by simpa [quintic] using hq
    subst x
    rw [eval_dzQ] at hz
    exact ⟨rfl, by simpa using (mul_eq_zero.mp hz).resolve_left h.1, rfl⟩
  · exfalso
    apply h.affine_regular (x := x / z) (r := r / z) ez
    · simpa only [div_mul_cancel₀ _ ez] using hq
    · simpa only [div_mul_cancel₀ _ ez] using hx
    · simpa only [div_mul_cancel₀ _ ez] using hr

theorem transverse (h : Good b c) {x : K} (hq : quintic b c x 0 1 = 0) :
    dxQ b c x 0 1 ≠ 0 := by
  intro hx
  rw [affine] at hq
  have e : dxQ b c x 0 1 = 5 * (x ^ 4 - 3 * x ^ 2 + 1) := by
    simpa using eval_dxQ b c x 0 1
  rw [e] at hx
  have hx' := (mul_eq_zero.mp hx).resolve_left (by norm_num)
  have hx2 : d5 x ^ 2 = 4 := sub_eq_zero.mp (by rw [critical_five, hx']; ring)
  exact h.2 _ _ hx2 (show d4 ((0 : K) - 2) ^ 2 = 4 by norm_num [d4]) hq

end Good


end TruthMines.BiquadraticDicksonK3
