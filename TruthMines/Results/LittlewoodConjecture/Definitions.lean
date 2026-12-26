module

public import TruthMines.Results.LittlewoodConjecture.Statement
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Littlewood's Conjecture and the Uniform Littlewood Constant: Core Definitions

This module defines the nearest-integer distance `‖x‖ = |x - round x|`, proves its
periodicity, subadditivity, integer-scaling, and **torus triple sum inequality**
`‖u‖ + ‖v‖ + ‖u + v‖ ≤ 1`, and formalizes:
* Littlewood's Conjecture (c. 1930): `LittlewoodPair` and `LittlewoodStatement`;
* the finite-scale uniform Littlewood functional
  `F_Q(x, y) = Q · min_{1 ≤ q ≤ ⌊Q⌋} ‖q x‖ · ‖q y‖` and the uniform Littlewood constant
  `L(x, y) = limsup_{Q → ∞} F_Q(x, y)` (Bandi–Fregoli–Kleinbock 2025; Schleischitz 2026;
  Moshchevitin 2026; Mirzadeh 2026).
-/

set_option autoImplicit false

open scoped BigOperators

@[expose] public section

namespace TruthMines.LittlewoodConjecture

@[simp]
theorem nearestIntDist_nonneg (x : ℝ) : 0 ≤ nearestIntDist x :=
  abs_nonneg _

theorem nearestIntDist_le_half (x : ℝ) : nearestIntDist x ≤ 1 / 2 := by
  unfold nearestIntDist
  exact abs_sub_round x

theorem nearestIntDist_le_abs_sub_int (x : ℝ) (m : ℤ) :
    nearestIntDist x ≤ |x - (m : ℝ)| := by
  by_cases hhalf : (1 / 2 : ℝ) ≤ |x - (m : ℝ)|
  · exact (nearestIntDist_le_half x).trans hhalf
  · have hlt : |x - (m : ℝ)| < 1 / 2 := not_le.mp hhalf
    rw [abs_lt] at hlt
    have hround : round x = m := round_eq_iff.mpr ⟨by linarith, by linarith⟩
    unfold nearestIntDist
    rw [hround]

theorem nearestIntDist_eq_abs_sub_int_of_le_half {x : ℝ} {m : ℤ}
    (h : |x - (m : ℝ)| ≤ 1 / 2) :
    nearestIntDist x = |x - (m : ℝ)| := by
  apply le_antisymm (nearestIntDist_le_abs_sub_int x m)
  by_cases heq : round x = m
  · unfold nearestIntDist; rw [heq]
  · have hne : (round x : ℤ) - m ≠ 0 := sub_ne_zero.mpr heq
    have hone : (1 : ℝ) ≤ |((round x - m : ℤ) : ℝ)| := by
      have h1z : (1 : ℤ) ≤ |round x - m| := Int.one_le_abs hne
      exact_mod_cast h1z
    have htri : |((round x - m : ℤ) : ℝ)| ≤ |x - (m : ℝ)| + nearestIntDist x := by
      unfold nearestIntDist
      have hid : ((round x - m : ℤ) : ℝ) = (x - (m : ℝ)) - (x - (round x : ℝ)) := by
        push_cast; ring
      rw [hid]
      exact abs_sub _ _
    have hr : nearestIntDist x ≤ 1 / 2 := nearestIntDist_le_half x
    linarith

theorem nearestIntDist_add_int (x : ℝ) (m : ℤ) :
    nearestIntDist (x + (m : ℝ)) = nearestIntDist x := by
  have h1 : nearestIntDist (x + (m : ℝ)) ≤ nearestIntDist x := by
    have h := nearestIntDist_le_abs_sub_int (x + (m : ℝ)) (round x + m)
    simp [nearestIntDist, add_sub_add_right_eq_sub, Int.cast_add] at h ⊢
  have h2 : nearestIntDist x ≤ nearestIntDist (x + (m : ℝ)) := by
    have h := nearestIntDist_le_abs_sub_int x (round (x + (m : ℝ)) - m)
    refine h.trans_eq ?_
    unfold nearestIntDist
    congr 1
    push_cast
    ring
  exact le_antisymm h1 h2

theorem nearestIntDist_sub_int (x : ℝ) (m : ℤ) :
    nearestIntDist (x - (m : ℝ)) = nearestIntDist x := by
  simpa [sub_eq_add_neg, Int.cast_neg] using nearestIntDist_add_int x (-m)

@[simp]
theorem nearestIntDist_zero : nearestIntDist 0 = 0 := by
  unfold nearestIntDist
  simp

@[simp]
theorem nearestIntDist_intCast (m : ℤ) : nearestIntDist (m : ℝ) = 0 := by
  simpa using nearestIntDist_add_int 0 m

@[simp]
theorem nearestIntDist_natCast (n : ℕ) : nearestIntDist (n : ℝ) = 0 :=
  nearestIntDist_intCast n

theorem nearestIntDist_neg (x : ℝ) : nearestIntDist (-x) = nearestIntDist x := by
  have h1 : nearestIntDist (-x) ≤ nearestIntDist x := by
    have h := nearestIntDist_le_abs_sub_int (-x) (-round x)
    refine h.trans_eq ?_
    unfold nearestIntDist
    rw [Int.cast_neg, show -x - -(round x : ℝ) = -(x - (round x : ℝ)) by ring, abs_neg]
  have h2 : nearestIntDist x ≤ nearestIntDist (-x) := by
    have h := nearestIntDist_le_abs_sub_int x (-round (-x))
    refine h.trans_eq ?_
    unfold nearestIntDist
    rw [Int.cast_neg, show x - -(round (-x) : ℝ) = -(-x - (round (-x) : ℝ)) by ring, abs_neg]
  exact le_antisymm h1 h2

theorem nearestIntDist_natAbs_mul (k : ℤ) (x : ℝ) :
    nearestIntDist ((k.natAbs : ℝ) * x) = nearestIntDist ((k : ℝ) * x) := by
  rw [show (k.natAbs : ℝ) = ((k.natAbs : ℤ) : ℝ) from (Int.cast_natCast k.natAbs).symm]
  by_cases hk : 0 ≤ k
  · have hkz : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk
    rw [hkz]
  · have hkz : (k.natAbs : ℤ) = -k := by omega
    rw [hkz, Int.cast_neg, neg_mul, nearestIntDist_neg]

theorem nearestIntDist_add_le (x y : ℝ) :
    nearestIntDist (x + y) ≤ nearestIntDist x + nearestIntDist y := by
  calc
    nearestIntDist (x + y)
        ≤ |(x + y) - ((round x + round y : ℤ) : ℝ)| :=
          nearestIntDist_le_abs_sub_int (x + y) (round x + round y)
    _ = |(x - (round x : ℝ)) + (y - (round y : ℝ))| := by
          push_cast; ring_nf
    _ ≤ |x - (round x : ℝ)| + |y - (round y : ℝ)| := abs_add_le _ _
    _ = nearestIntDist x + nearestIntDist y := rfl

theorem nearestIntDist_int_mul_le (k : ℤ) (x : ℝ) :
    nearestIntDist ((k : ℝ) * x) ≤ |(k : ℝ)| * nearestIntDist x := by
  calc
    nearestIntDist ((k : ℝ) * x)
        ≤ |(k : ℝ) * x - ((k * round x : ℤ) : ℝ)| :=
          nearestIntDist_le_abs_sub_int ((k : ℝ) * x) (k * round x)
    _ = |(k : ℝ) * (x - (round x : ℝ))| := by
          push_cast; ring_nf
    _ = |(k : ℝ)| * |x - (round x : ℝ)| := abs_mul _ _
    _ = |(k : ℝ)| * nearestIntDist x := rfl

theorem nearestIntDist_nat_mul_le (k : ℕ) (x : ℝ) :
    nearestIntDist ((k : ℝ) * x) ≤ (k : ℝ) * nearestIntDist x := by
  have h := nearestIntDist_int_mul_le (k : ℤ) x
  simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] using h

private theorem nearestIntDist_triple_add_le_one_of_nonneg {u v : ℝ}
    (hsum : 0 ≤ (u - (round u : ℝ)) + (v - (round v : ℝ))) :
    nearestIntDist u + nearestIntDist v + nearestIntDist (u + v) ≤ 1 := by
  set a : ℝ := u - (round u : ℝ)
  set b : ℝ := v - (round v : ℝ)
  have ha : |a| ≤ 1 / 2 := abs_sub_round u
  have hb : |b| ≤ 1 / 2 := abs_sub_round v
  rw [abs_le] at ha hb
  have huv : nearestIntDist (u + v) = nearestIntDist (a + b) := by
    have hid : u + v = (a + b) + ((round u + round v : ℤ) : ℝ) := by
      dsimp [a, b]; push_cast; ring
    rw [hid, nearestIntDist_add_int]
  rw [huv]
  change |a| + |b| + nearestIntDist (a + b) ≤ 1
  by_cases ha0 : 0 ≤ a
  · by_cases hb0 : 0 ≤ b
    · have hd : nearestIntDist (a + b) ≤ |(a + b) - ((1 : ℤ) : ℝ)| :=
        nearestIntDist_le_abs_sub_int (a + b) 1
      rw [Int.cast_one, abs_of_nonpos (by linarith)] at hd
      rw [abs_of_nonneg ha0, abs_of_nonneg hb0]
      linarith
    · have hb_neg : b < 0 := not_le.mp hb0
      have hd : nearestIntDist (a + b) ≤ |(a + b) - ((0 : ℤ) : ℝ)| :=
        nearestIntDist_le_abs_sub_int (a + b) 0
      rw [Int.cast_zero, sub_zero, abs_of_nonneg hsum] at hd
      rw [abs_of_nonneg ha0, abs_of_neg hb_neg]
      linarith
  · have ha_neg : a < 0 := not_le.mp ha0
    have hb_pos : 0 ≤ b := by linarith
    have hd : nearestIntDist (a + b) ≤ |(a + b) - ((0 : ℤ) : ℝ)| :=
      nearestIntDist_le_abs_sub_int (a + b) 0
    rw [Int.cast_zero, sub_zero, abs_of_nonneg hsum] at hd
    rw [abs_of_neg ha_neg, abs_of_nonneg hb_pos]
    linarith

/-- **Torus Triple Sum Inequality**:
For any two real numbers `u, v ∈ ℝ`, `‖u‖ + ‖v‖ + ‖u + v‖ ≤ 1`. -/
theorem nearestIntDist_triple_add_le_one (u v : ℝ) :
    nearestIntDist u + nearestIntDist v + nearestIntDist (u + v) ≤ 1 := by
  by_cases hsum : 0 ≤ (u - (round u : ℝ)) + (v - (round v : ℝ))
  · exact nearestIntDist_triple_add_le_one_of_nonneg hsum
  · set a : ℝ := -(u - (round u : ℝ))
    set b : ℝ := -(v - (round v : ℝ))
    have ha : |a| ≤ 1 / 2 := by dsimp [a]; rw [abs_neg]; exact abs_sub_round u
    have hb : |b| ≤ 1 / 2 := by dsimp [b]; rw [abs_neg]; exact abs_sub_round v
    have hab0 : 0 ≤ a + b := by dsimp [a, b]; linarith
    have hua : nearestIntDist u = |a| := by
      dsimp [a]; rw [abs_neg]; rfl
    have hvb : nearestIntDist v = |b| := by
      dsimp [b]; rw [abs_neg]; rfl
    have huv : nearestIntDist (u + v) = nearestIntDist (a + b) := by
      have hid : -(u + v) = (a + b) - ((round u + round v : ℤ) : ℝ) := by
        dsimp [a, b]; push_cast; ring
      rw [← nearestIntDist_neg (u + v), hid, nearestIntDist_sub_int]
    rw [hua, hvb, huv]
    rw [abs_le] at ha hb
    by_cases ha0 : 0 ≤ a
    · by_cases hb0 : 0 ≤ b
      · have hd := nearestIntDist_le_abs_sub_int (a + b) 1
        rw [Int.cast_one, abs_of_nonpos (by linarith)] at hd
        rw [abs_of_nonneg ha0, abs_of_nonneg hb0]; linarith
      · have hd := nearestIntDist_le_abs_sub_int (a + b) 0
        rw [Int.cast_zero, sub_zero, abs_of_nonneg hab0] at hd
        rw [abs_of_nonneg ha0, abs_of_neg (not_le.mp hb0)]; linarith
    · have ha_neg : a < 0 := not_le.mp ha0
      have hb0 : 0 ≤ b := by linarith
      have hd := nearestIntDist_le_abs_sub_int (a + b) 0
      rw [Int.cast_zero, sub_zero, abs_of_nonneg hab0] at hd
      rw [abs_of_neg ha_neg, abs_of_nonneg hb0]; linarith

theorem nearestIntDist_two_mul_add_le_one (u : ℝ) :
    2 * nearestIntDist u + nearestIntDist (2 * u) ≤ 1 := by
  have h := nearestIntDist_triple_add_le_one u u
  rw [show u + u = 2 * u by ring] at h
  linarith

theorem nearestIntDist_shifted_triple_le_one (u v : ℝ) :
    nearestIntDist u + nearestIntDist (u + v) + nearestIntDist (v + 2 * u) ≤ 1 := by
  have h := nearestIntDist_triple_add_le_one u (u + v)
  rw [show u + (u + v) = v + 2 * u by ring] at h
  exact h

theorem uniformLittlewoodMinNat_nonneg (N : ℕ) (x y : ℝ) :
    0 ≤ uniformLittlewoodMinNat N x y := by
  unfold uniformLittlewoodMinNat
  split_ifs with hN
  · rw [Finset.le_inf'_iff]
    intro q _
    exact mul_nonneg (nearestIntDist_nonneg _) (nearestIntDist_nonneg _)
  · exact le_rfl

theorem uniformLittlewoodMinNat_le_of_mem {N q : ℕ} (hq1 : 1 ≤ q) (hqN : q ≤ N) (x y : ℝ) :
    uniformLittlewoodMinNat N x y ≤
      nearestIntDist ((q : ℝ) * x) * nearestIntDist ((q : ℝ) * y) := by
  have hN : 1 ≤ N := hq1.trans hqN
  simp only [uniformLittlewoodMinNat, hN, ↓reduceDIte]
  exact Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hq1, hqN⟩)

theorem uniformLittlewoodMinNat_comm (N : ℕ) (x y : ℝ) :
    uniformLittlewoodMinNat N x y = uniformLittlewoodMinNat N y x := by
  unfold uniformLittlewoodMinNat
  split_ifs with hN
  · refine Finset.inf'_congr (Finset.nonempty_Icc.mpr hN) rfl ?_
    intro q _
    ring
  · rfl

theorem uniformLittlewoodScale_nonneg {Q : ℝ} (hQ : 0 ≤ Q) (x y : ℝ) :
    0 ≤ uniformLittlewoodScale Q x y :=
  mul_nonneg hQ (uniformLittlewoodMinNat_nonneg ⌊Q⌋₊ x y)

theorem uniformLittlewoodScale_comm (Q x y : ℝ) :
    uniformLittlewoodScale Q x y = uniformLittlewoodScale Q y x := by
  unfold uniformLittlewoodScale
  rw [uniformLittlewoodMinNat_comm]

theorem uniformLittlewoodConstant_comm (x y : ℝ) :
    uniformLittlewoodConstant x y = uniformLittlewoodConstant y x := by
  unfold uniformLittlewoodConstant
  have hfun : (fun Q : ℝ => uniformLittlewoodScale Q x y) =
      (fun Q : ℝ => uniformLittlewoodScale Q y x) := by
    funext Q
    exact uniformLittlewoodScale_comm Q x y
  rw [hfun]

theorem uniformLittlewoodScale_isCoboundedUnder_le (x y : ℝ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun Q : ℝ => uniformLittlewoodScale Q x y) := by
  refine Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop (x := (0 : ℝ)) ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with Q hQ
  exact uniformLittlewoodScale_nonneg hQ x y

theorem uniformLittlewoodConstant_le_of_eventually_le {x y c : ℝ}
    (h : ∀ᶠ Q in Filter.atTop, uniformLittlewoodScale Q x y ≤ c) :
    uniformLittlewoodConstant x y ≤ c :=
  Filter.limsup_le_of_le (uniformLittlewoodScale_isCoboundedUnder_le x y) h

end TruthMines.LittlewoodConjecture
