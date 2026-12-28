module

public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import TruthMines.Results.RadoBoundedness.FourColours.Basic

/-!
# Colourings by the Number of Digits

Four equations with coefficients at most 8 are coloured by `Nat.log R n mod M`, the number of
digits of `n` in base `R` counted modulo `M`: in a solution, two of the variables have a ratio
that keeps their digit counts apart by a non-zero amount less than `M`.

* `3x + 6y = z` with `R = 3`, `M = 3`, and `7x + 8y = z` with `R = 7`, `M = 3`:
  `z` is between `R` and `R ^ 2` times the larger of `x`, `y`.
* `x + 2y = 6z` with `R = 2`, `M = 4`: the larger of `x`, `y` is between `2z` and `8z`.
* `x + 8y = 3z` with `R = 2`, `M = 4`: `z > 2y`, so equal colours force `z > 8y`, and then
  `2z < x < 4z`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness

lemma log_pow_mul_eq {R : ℕ} (hR : 1 < R) {u : ℕ} (hu : u ≠ 0) (j : ℕ) :
    Nat.log R (R ^ j * u) = Nat.log R u + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : R ^ (j + 1) * u = R ^ j * u * R := by ring
    have hne : R ^ j * u ≠ 0 := Nat.mul_ne_zero (pow_ne_zero j (by omega)) hu
    rw [e, Nat.log_mul_base hR hne, ih, add_assoc]

/-- If `R ^ j * u ≤ v`, then `v` has at least `j` more digits than `u` in base `R`. -/
lemma log_add_le_of_mul_le {R u v c : ℕ} (j : ℕ) (hc : c = R ^ j) (hR : 1 < R) (hu : 0 < u)
    (h : c * u ≤ v) : Nat.log R u + j ≤ Nat.log R v := by
  subst hc
  rw [← log_pow_mul_eq hR hu.ne' j]
  exact Nat.log_mono_right h

/-- If `v ≤ R ^ j * u`, then `v` has at most `j` more digits than `u` in base `R`. -/
lemma log_le_add_of_le_mul {R u v c : ℕ} (j : ℕ) (hc : c = R ^ j) (hR : 1 < R) (hu : 0 < u)
    (h : v ≤ c * u) : Nat.log R v ≤ Nat.log R u + j := by
  subst hc
  rw [← log_pow_mul_eq hR hu.ne' j]
  exact Nat.log_mono_right h

/-- If `v` has more than `j` more digits than `u`, then `R ^ j * u < v`. -/
lemma mul_lt_of_log_add_lt {R u v c : ℕ} (j : ℕ) (hc : c = R ^ j) (hR : 1 < R) (hu : 0 < u)
    (h : Nat.log R u + j < Nat.log R v) : c * u < v := by
  by_contra hcon
  have := log_le_add_of_le_mul j hc hR hu (Nat.le_of_not_lt hcon)
  omega

/-- The colouring `n ↦ Nat.log R n mod M` with `M ≤ 4`. -/
def logColour (R M : ℕ) (hM : 0 < M) (hM4 : M ≤ 4) (n : ℕ) : Fin 4 :=
  ⟨Nat.log R n % M, lt_of_lt_of_le (Nat.mod_lt _ hM) hM4⟩

theorem fourGood_3_6_1 : FourGood 3 6 1 := by
  refine ⟨logColour 3 3 (by norm_num) (by norm_num), ?_⟩
  intro x y z hx hy hz hxy hyz heq
  have hxy' : Nat.log 3 x % 3 = Nat.log 3 y % 3 := congrArg Fin.val hxy
  have hyz' : Nat.log 3 y % 3 = Nat.log 3 z % 3 := congrArg Fin.val hyz
  push_cast at heq
  rcases le_total y x with hle | hle
  · have l1 := log_add_le_of_mul_le (R := 3) (c := 3) (u := x) (v := z) 1 (by norm_num)
      (by norm_num) hx (by omega)
    have l2 := log_le_add_of_le_mul (R := 3) (c := 9) (u := x) (v := z) 2 (by norm_num)
      (by norm_num) hx (by omega)
    omega
  · have l1 := log_add_le_of_mul_le (R := 3) (c := 3) (u := y) (v := z) 1 (by norm_num)
      (by norm_num) hy (by omega)
    have l2 := log_le_add_of_le_mul (R := 3) (c := 9) (u := y) (v := z) 2 (by norm_num)
      (by norm_num) hy (by omega)
    omega

theorem fourGood_7_8_1 : FourGood 7 8 1 := by
  refine ⟨logColour 7 3 (by norm_num) (by norm_num), ?_⟩
  intro x y z hx hy hz hxy hyz heq
  have hxy' : Nat.log 7 x % 3 = Nat.log 7 y % 3 := congrArg Fin.val hxy
  have hyz' : Nat.log 7 y % 3 = Nat.log 7 z % 3 := congrArg Fin.val hyz
  push_cast at heq
  rcases le_total y x with hle | hle
  · have l1 := log_add_le_of_mul_le (R := 7) (c := 7) (u := x) (v := z) 1 (by norm_num)
      (by norm_num) hx (by omega)
    have l2 := log_le_add_of_le_mul (R := 7) (c := 49) (u := x) (v := z) 2 (by norm_num)
      (by norm_num) hx (by omega)
    omega
  · have l1 := log_add_le_of_mul_le (R := 7) (c := 7) (u := y) (v := z) 1 (by norm_num)
      (by norm_num) hy (by omega)
    have l2 := log_le_add_of_le_mul (R := 7) (c := 49) (u := y) (v := z) 2 (by norm_num)
      (by norm_num) hy (by omega)
    omega

theorem fourGood_1_2_6 : FourGood 1 2 6 := by
  refine ⟨logColour 2 4 (by norm_num) (by norm_num), ?_⟩
  intro x y z hx hy hz hxy hyz heq
  have hxy' : Nat.log 2 x % 4 = Nat.log 2 y % 4 := congrArg Fin.val hxy
  have hyz' : Nat.log 2 y % 4 = Nat.log 2 z % 4 := congrArg Fin.val hyz
  push_cast at heq
  rcases le_total y x with hle | hle
  · have l1 := log_add_le_of_mul_le (R := 2) (c := 2) (u := z) (v := x) 1 (by norm_num)
      (by norm_num) hz (by omega)
    have l2 := log_le_add_of_le_mul (R := 2) (c := 8) (u := z) (v := x) 3 (by norm_num)
      (by norm_num) hz (by omega)
    omega
  · have l1 := log_add_le_of_mul_le (R := 2) (c := 2) (u := z) (v := y) 1 (by norm_num)
      (by norm_num) hz (by omega)
    have l2 := log_le_add_of_le_mul (R := 2) (c := 8) (u := z) (v := y) 3 (by norm_num)
      (by norm_num) hz (by omega)
    omega

theorem fourGood_1_8_3 : FourGood 1 8 3 := by
  refine ⟨logColour 2 4 (by norm_num) (by norm_num), ?_⟩
  intro x y z hx hy hz hxy hyz heq
  have hxy' : Nat.log 2 x % 4 = Nat.log 2 y % 4 := congrArg Fin.val hxy
  have hyz' : Nat.log 2 y % 4 = Nat.log 2 z % 4 := congrArg Fin.val hyz
  push_cast at heq
  have l1 := log_add_le_of_mul_le (R := 2) (c := 2) (u := y) (v := z) 1 (by norm_num)
    (by norm_num) hy (by omega)
  have l2 := mul_lt_of_log_add_lt (R := 2) (c := 8) (u := y) (v := z) 3 (by norm_num)
    (by norm_num) hy (by omega)
  have l3 := log_add_le_of_mul_le (R := 2) (c := 2) (u := z) (v := x) 1 (by norm_num)
    (by norm_num) hz (by omega)
  have l4 := log_le_add_of_le_mul (R := 2) (c := 4) (u := z) (v := x) 2 (by norm_num)
    (by norm_num) hz (by omega)
  omega

end TruthMines.RadoBoundedness
