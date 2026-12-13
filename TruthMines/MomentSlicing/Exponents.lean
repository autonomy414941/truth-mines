module

public import TruthMines.MomentSlicing.Localization

/-!
# Balancing spatial and transport scales
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.Core.TransportDual TruthMines.WeakSlicing

def radiusPower (m : ℕ) (q : ℝ) := (m+1 : ℝ)/(q+m)

def critical (m : ℕ) (q : ℝ) := radiusPower m q * q

def mix (m : ℕ) (q : ℝ) := q/(q+m)

variable {m : ℕ} {q r L : ℝ}

lemma radius_pos (m : ℕ) (hq : 1 < q) : 0 < radiusPower m q := by
  have : 0 < q := by linarith
  unfold radiusPower
  positivity

lemma radius_lt (m : ℕ) (hq : 1 < q) : radiusPower m q < 1 := by
  unfold radiusPower
  exact (div_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) m])).mpr (by linarith)

lemma critical_gt (hm : 0 < m) (hq : 1 < q) : 1 < critical m q := by
  have h : (0:ℝ) < m := by exact_mod_cast hm
  rw [critical,radiusPower,div_mul_eq_mul_div,one_lt_div (by linarith)]
  nlinarith

lemma critical_lt (m : ℕ) (hq : 1 < q) : critical m q < q :=
  mul_lt_of_lt_one_left (by linarith) (radius_lt m hq)

lemma critical_eq (m : ℕ) (hq : 1 < q) :
    critical m q + radiusPower m q * m = (m+1:ℝ) := by
  rw [critical,← mul_add,radiusPower,div_mul_cancel₀ _ (by linarith [Nat.cast_nonneg (α := ℝ) m])]

lemma critical_mix (m : ℕ) (q : ℝ) : critical m q = (m+1:ℝ) * mix m q := by
  unfold critical mix radiusPower
  ring

lemma mix_eq (m : ℕ) (hq : 1 < q) : critical m q + (q-1) * mix m q = q := by
  rw [critical_mix,← add_mul,mix,show (m+1:ℝ)+(q-1) = q+m by ring,
    mul_div_cancel₀ _ (by linarith [Nat.cast_nonneg (α := ℝ) m])]

lemma radius_range (m : ℕ) (hq : 1 < q) (hr : 0 < r) (hu : r ≤ 1) :
    r ≤ r ^ radiusPower m q ∧ r ^ radiusPower m q ≤ 1 := by
  constructor
  · simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hr hu (radius_lt m hq).le
  exact Real.rpow_le_one hr.le hu (radius_pos m hq).le

lemma tail_scale (m : ℕ) (q : ℝ) (hr : 0 < r) (hL : 0 < L) :
    (L * r ^ radiusPower m q)^q = L^q * r ^ critical m q := by
  rw [Real.mul_rpow hL.le (by positivity),← Real.rpow_mul hr.le,critical]

lemma test_scale (m : ℕ) (hq : 1 < q) (hr : 0 < r) :
    r ^ critical m q * (r ^ radiusPower m q)^m = r^m * r := by
  rw [← Real.rpow_natCast,← Real.rpow_mul hr.le,← Real.rpow_add hr,critical_eq m hq,
    Real.rpow_add hr, Real.rpow_natCast,Real.rpow_one]

end TruthMines.MomentSlicing
