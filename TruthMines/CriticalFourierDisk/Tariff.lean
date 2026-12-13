module

public import TruthMines.CriticalFourierDisk.Dual

/-!
# Distance costs with fixed lower and upper powers
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CriticalFourierDisk

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.SlicingSharpness hiding band level noise
open TruthMines.WeightedFourier
open Finset

variable {p q r s c : ℝ}

lemma margin_pos (hp : 1 < p) : 0 < margin p := by unfold margin; linarith

lemma lower_power (p : ℝ) : 1 + margin p = p - margin p := by unfold margin; ring

lemma order_ge (hp : 1 < p) : 0 < order p :=
  Nat.ceil_pos.mpr (by linarith [margin_pos hp])

structure Tariff (p q : ℝ) where
  cost : ℝ → ℝ
  continuous : Continuous cost
  zero : cost 0 = 0
  nn : ∀ {r}, 0 ≤ r → 0 ≤ cost r
  lower : ∀ {r s : ℝ}, 0 ≤ r → r ≤ s → cost r * s^(1+margin p) ≤ cost s * r^(1+margin p)
  upper : ∀ {r s : ℝ}, 0 ≤ r → r ≤ s → cost s * r^order q ≤ cost r * s^order q

namespace Tariff

def free (p q : ℝ) : Tariff p q where
  cost := fun _ => 0
  continuous := continuous_const
  zero := rfl
  nn := fun _ => le_rfl
  lower := by simp
  upper := by simp

variable (U V : Tariff p q)

def add : Tariff p q where
  cost := fun r => U.cost r + V.cost r
  continuous := U.continuous.add V.continuous
  zero := by rw [U.zero,V.zero,zero_add]
  nn := fun hr => add_nonneg (U.nn hr) (V.nn hr)
  lower := by
    intro x y hx hy
    rw [add_mul,add_mul]
    exact add_le_add (U.lower hx hy) (V.lower hx hy)
  upper := by
    intro x y hx hy
    rw [add_mul,add_mul]
    exact add_le_add (U.upper hx hy) (V.upper hx hy)

def times (hc : 0 ≤ c) : Tariff p q where
  cost := fun r => c * U.cost r
  continuous := continuous_const.mul U.continuous
  zero := by rw [U.zero,mul_zero]
  nn := fun hr => mul_nonneg hc (U.nn hr)
  lower := by
    intro x y hx hy
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (U.lower hx hy) hc
  upper := by
    intro x y hx hy
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (U.upper hx hy) hc

lemma positive (hu : 0 < U.cost 1) (hr : 0 < r) : 0 < U.cost r := by
  rcases le_total r 1 with h|h
  · have he := U.upper hr.le h
    rw [one_pow,mul_one] at he
    exact (mul_pos hu (pow_pos hr _)).trans_le he
  have he := U.lower zero_le_one h
  rw [Real.one_rpow,mul_one] at he
  exact (mul_pos hu (Real.rpow_pos_of_pos hr _)).trans_le he

lemma empty (hu : U.cost 1 = 0) (hr : 0 ≤ r) : U.cost r ≤ 0 := by
  rcases le_total r 1 with h|h
  · simpa only [Real.one_rpow,mul_one,hu,zero_mul] using U.lower hr h
  simpa only [one_pow,mul_one,hu,zero_mul] using U.upper zero_le_one h

lemma linear (hp : 1 < p) (hr : 0 ≤ r) (hs : r ≤ s) : U.cost r * s ≤ U.cost s * r := by
  rcases hr.eq_or_lt with rfl|hr
  · simp [U.zero]
  have hm := margin_pos hp
  have he := U.lower hr.le hs
  rw [Real.rpow_add hr,Real.rpow_add (hr.trans_le hs),Real.rpow_one,Real.rpow_one,
    ← mul_assoc,← mul_assoc] at he
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hr (margin p))
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hs hm.le)
    (mul_nonneg (U.nn hr.le) (hr.trans_le hs).le)).trans he

def gauge (hp : 1 < p) (hq : 1 < q) (hu : 0 < U.cost 1) : Gauge where
  cost := U.cost
  continuous := U.continuous
  zero := U.zero
  pos := U.positive hu
  p := order q
  hp := order_ge hq
  lower := U.linear hp
  upper := U.upper
  slope r := 272^order q * U.cost r / r
  normalize h := div_mul_cancel₀ _ h.ne'

lemma growth (hp : 1 < p) (hq : 1 < q) (hu : 0 < U.cost 1) : Growth (U.gauge hp hq hu) p q :=
  ⟨hp,rfl,fun hr => U.lower hr.le⟩

end Tariff

end TruthMines.CriticalFourierDisk
