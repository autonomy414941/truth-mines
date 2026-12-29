module

public import TruthMines.Results.IndependentBases.Reversed

/-!
# Returns of rational approximations

Follow a rational point with the prescribed real itinerary. At a first
return with a fixed lag, the two preceding digits must be different
unless the initial point itself has already returned.
-/

@[expose] public section
noncomputable section

namespace TruthMines.IndependentBases

open Core.NumberTheory Arith MahlerPeriods Cobham PadicDynamics Filter Real Topology
open scoped Classical

open Core.Combinatorics.Words

variable {a i j t : ℕ} {x : ℝ} {y : ℚ}

def shadow (a : ℕ) (x : ℝ) (y : ℚ) (i : ℕ) := (a : ℚ)^i*y - (pref a x i : ℚ)

theorem shadow_step (a : ℕ) (x : ℝ) (y : ℚ) (i m : ℕ) :
    shadow a x y (i+m) = (a : ℚ)^m * shadow a x y i - (code a x m i : ℚ) := by
  simp only [shadow,code,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,pow_add]
  ring

def Returns (a : ℕ) (x : ℝ) (y : ℚ) (i t : ℕ) : Prop :=
  0 < t ∧ shadow a x y i = shadow a x y (i+t) ∧
    (0 < i → digit a x (i-1) ≠ digit a x (i+t-1))

theorem first_return (ha : 1 < a) (hlt : i < j)
    (h : shadow a x y i = shadow a x y j) :
    ∃ k t, k+t ≤ j ∧ Returns a x y k t := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hlt.le
  have ht : 0 < t := by omega
  have he : ∃ k, shadow a x y k = shadow a x y (k+t) := ⟨i,h⟩
  let k := Nat.find he
  refine ⟨k,t,Nat.add_le_add_right (Nat.find_min' he h) _,ht,Nat.find_spec he,?_⟩
  intro hk hd
  apply Nat.find_min he (show k-1 < k by omega)
  rw [show k-1+t = k+t-1 by omega]
  have hr : shadow a x y k = shadow a x y (k+t) := Nat.find_spec he
  have hi : ∀ l, 0 < l → shadow a x y l =
      a * shadow a x y (l-1) - (digit a x (l-1) : ℚ) := by
    intro l hl
    simpa [Nat.sub_add_cancel hl,digit] using shadow_step a x y (l-1) 1
  rw [hi k hk,hi (k+t) (by omega),hd] at hr
  exact mul_left_cancel₀ (by positivity : (a : ℚ) ≠ 0) (sub_left_inj.mp hr)

theorem denominator_dvd {m z : ℤ} (hm : m ≠ 0) (h : (m : ℚ) * y = z) :
    (y.den : ℤ) ∣ m := by
  have he : y = Rat.divInt z m := by
    rw [Rat.divInt_eq_div,eq_div_iff (by exact_mod_cast hm)]
    rwa [mul_comm]
  rw [he]
  exact Rat.den_dvd _ _

theorem Returns.dvd (ha : 1 < a) (h : Returns a x y i t) :
    (y.den : ℤ) ∣ (a : ℤ)^i * ((a : ℤ)^t - 1) := by
  have hpos : (1 : ℤ) < (a : ℤ)^t := one_lt_pow₀ (by exact_mod_cast ha) h.1.ne'
  refine denominator_dvd (z := pref a x (i+t) - pref a x i) (by
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr hpos.ne')) ?_
  have he := h.2.1
  simp only [shadow,pow_add] at he
  push_cast
  linear_combination -he

end TruthMines.IndependentBases
