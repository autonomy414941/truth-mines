module

public import TruthMines.Core.Geometry.UnitCircleDistance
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

open TruthMines.Core.Geometry.UnitCircleDistance

attribute [local simp] distInt_nonneg distInt_int_cast distInt_neg

/-!
# Littlewood's Conjecture and the Uniform Littlewood Constant: Core Definitions

This module uses the shared native unit-circle distance and proves the **torus triple sum inequality**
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

theorem distInt_eq_abs_sub_int_of_le_half {x : ℝ} {m : ℤ}
    (h : |x - (m : ℝ)| ≤ 1 / 2) :
    distInt x = |x - (m : ℝ)| := by
  rw [← distInt_sub_int x m]
  exact (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)).mpr (by simpa using h)

@[simp]
theorem distInt_zero : distInt 0 = 0 := by simp

@[simp]
theorem distInt_natCast (n : ℕ) : distInt (n : ℝ) = 0 := by
  simpa only [Int.cast_natCast] using distInt_int_cast (n : ℤ)

theorem distInt_natAbs_mul (k : ℤ) (x : ℝ) :
    distInt ((k.natAbs : ℝ) * x) = distInt ((k : ℝ) * x) := by
  rw [show (k.natAbs : ℝ) = ((k.natAbs : ℤ) : ℝ) from (Int.cast_natCast k.natAbs).symm]
  by_cases hk : 0 ≤ k
  · have hkz : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk
    rw [hkz]
  · have hkz : (k.natAbs : ℤ) = -k := by omega
    rw [hkz, Int.cast_neg, neg_mul, distInt_neg]

private theorem distInt_triple_add_le_one_of_nonneg {u v : ℝ}
    (hsum : 0 ≤ (u - (round u : ℝ)) + (v - (round v : ℝ))) :
    distInt u + distInt v + distInt (u + v) ≤ 1 := by
  set a : ℝ := u - (round u : ℝ)
  set b : ℝ := v - (round v : ℝ)
  have ha : |a| ≤ 1 / 2 := abs_sub_round u
  have hb : |b| ≤ 1 / 2 := abs_sub_round v
  rw [abs_le] at ha hb
  have huv : distInt (u + v) = distInt (a + b) := by
    have hid : u + v = (a + b) + ((round u + round v : ℤ) : ℝ) := by
      dsimp [a, b]; push_cast; ring
    rw [hid, distInt_add_int]
  rw [huv, distInt_eq_round u, distInt_eq_round v]
  change |a| + |b| + distInt (a + b) ≤ 1
  by_cases ha0 : 0 ≤ a
  · by_cases hb0 : 0 ≤ b
    · have hd : distInt (a + b) ≤ |(a + b) - ((1 : ℤ) : ℝ)| :=
        distInt_le_abs_sub_int (a + b) 1
      rw [Int.cast_one, abs_of_nonpos (by linarith)] at hd
      rw [abs_of_nonneg ha0, abs_of_nonneg hb0]
      linarith
    · have hb_neg : b < 0 := not_le.mp hb0
      have hd : distInt (a + b) ≤ |(a + b) - ((0 : ℤ) : ℝ)| :=
        distInt_le_abs_sub_int (a + b) 0
      rw [Int.cast_zero, sub_zero, abs_of_nonneg hsum] at hd
      rw [abs_of_nonneg ha0, abs_of_neg hb_neg]
      linarith
  · have ha_neg : a < 0 := not_le.mp ha0
    have hb_pos : 0 ≤ b := by linarith
    have hd : distInt (a + b) ≤ |(a + b) - ((0 : ℤ) : ℝ)| :=
      distInt_le_abs_sub_int (a + b) 0
    rw [Int.cast_zero, sub_zero, abs_of_nonneg hsum] at hd
    rw [abs_of_neg ha_neg, abs_of_nonneg hb_pos]
    linarith

/-- **Torus Triple Sum Inequality**:
For any two real numbers `u, v ∈ ℝ`, `‖u‖ + ‖v‖ + ‖u + v‖ ≤ 1`. -/
theorem distInt_triple_add_le_one (u v : ℝ) :
    distInt u + distInt v + distInt (u + v) ≤ 1 := by
  by_cases hsum : 0 ≤ (u - (round u : ℝ)) + (v - (round v : ℝ))
  · exact distInt_triple_add_le_one_of_nonneg hsum
  · set a : ℝ := -(u - (round u : ℝ))
    set b : ℝ := -(v - (round v : ℝ))
    have ha : |a| ≤ 1 / 2 := by dsimp [a]; rw [abs_neg]; exact abs_sub_round u
    have hb : |b| ≤ 1 / 2 := by dsimp [b]; rw [abs_neg]; exact abs_sub_round v
    have hab0 : 0 ≤ a + b := by dsimp [a, b]; linarith
    have hua : distInt u = |a| := by
      dsimp [a]; rw [abs_neg, distInt_eq_round]
    have hvb : distInt v = |b| := by
      dsimp [b]; rw [abs_neg, distInt_eq_round]
    have huv : distInt (u + v) = distInt (a + b) := by
      have hid : -(u + v) = (a + b) - ((round u + round v : ℤ) : ℝ) := by
        dsimp [a, b]; push_cast; ring
      rw [← distInt_neg (u + v), hid, distInt_sub_int]
    rw [hua, hvb, huv]
    rw [abs_le] at ha hb
    by_cases ha0 : 0 ≤ a
    · by_cases hb0 : 0 ≤ b
      · have hd := distInt_le_abs_sub_int (a + b) 1
        rw [Int.cast_one, abs_of_nonpos (by linarith)] at hd
        rw [abs_of_nonneg ha0, abs_of_nonneg hb0]; linarith
      · have hd := distInt_le_abs_sub_int (a + b) 0
        rw [Int.cast_zero, sub_zero, abs_of_nonneg hab0] at hd
        rw [abs_of_nonneg ha0, abs_of_neg (not_le.mp hb0)]; linarith
    · have ha_neg : a < 0 := not_le.mp ha0
      have hb0 : 0 ≤ b := by linarith
      have hd := distInt_le_abs_sub_int (a + b) 0
      rw [Int.cast_zero, sub_zero, abs_of_nonneg hab0] at hd
      rw [abs_of_neg ha_neg, abs_of_nonneg hb0]; linarith

theorem distInt_two_mul_add_le_one (u : ℝ) :
    2 * distInt u + distInt (2 * u) ≤ 1 := by
  have h := distInt_triple_add_le_one u u
  rw [show u + u = 2 * u by ring] at h
  linarith

theorem distInt_shifted_triple_le_one (u v : ℝ) :
    distInt u + distInt (u + v) + distInt (v + 2 * u) ≤ 1 := by
  have h := distInt_triple_add_le_one u (u + v)
  rw [show u + (u + v) = v + 2 * u by ring] at h
  exact h

theorem uniformLittlewoodMinNat_nonneg (N : ℕ) (x y : ℝ) :
    0 ≤ uniformLittlewoodMinNat N x y := by
  unfold uniformLittlewoodMinNat
  split_ifs with hN
  · rw [Finset.le_inf'_iff]
    intro q _
    exact mul_nonneg (distInt_nonneg _) (distInt_nonneg _)
  · exact le_rfl

theorem uniformLittlewoodMinNat_le_of_mem {N q : ℕ} (hq1 : 1 ≤ q) (hqN : q ≤ N) (x y : ℝ) :
    uniformLittlewoodMinNat N x y ≤
      distInt ((q : ℝ) * x) * distInt ((q : ℝ) * y) := by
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
