module

public import TruthMines.MomentSlicing.Interpolation

/-!
# The two regimes for the strong moment
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.Core.TransportDual TruthMines.WeakSlicing

variable {d m : ℕ} {q M S p : ℝ}

def exponent (m : ℕ) (q p : ℝ) :=
  min (p/(m+1 : ℝ)) ((q-p)/(q-1))

def powerConstant (m : ℕ) (q p : ℝ) :=
  let s := critical m q
  let D := absolute ^ s * lossFactor q
  if p < s then s/(s-p) * D^(p/s)
  else (p/(p-s) + p/(q-p)) * D^((q-p)/(q-s)) * (2 * 2^q)^((p-s)/(q-s))

def pricePower (m : ℕ) (q p M S : ℝ) :=
  powerConstant m q p * M^((p - exponent m q p)/q) * S^exponent m q p

lemma exponent_break (m : ℕ) (hq : 1 < q) (p : ℝ) :
    p/(m+1:ℝ) ≤ (q-p)/(q-1) ↔ p ≤ critical m q := by
  rw [div_le_div_iff₀ (by positivity) (by linarith),critical,radiusPower,div_mul_eq_mul_div,
    le_div_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])]
  constructor <;> intro h <;> linarith

lemma lower_formula (hm : 0 < m) (hq : 1 < q) (hp : p < critical m q)
    (hM : 0 ≤ M) (hS : 0 ≤ S) :
    critical m q / (critical m q-p) * (budget m q M S)^(p/critical m q) =
      pricePower m q p M S := by
  have hs : 0 < critical m q := zero_lt_one.trans (critical_gt hm hq)
  have hc := zero_le_one.trans absolute_ge
  have hl := zero_le_one.trans (loss_ge hq)
  have hq' : 0 < q := by linarith
  have he : mix m q * (p/critical m q) = p / (m+1:ℝ) := by
    have := mix_pos m hq
    rw [critical_mix]
    field_simp
  have hf : (1-mix m q) * (p/critical m q) = (p-p/(m+1:ℝ))/q := by
    rw [← he,eq_div_iff hq'.ne']
    field_simp
    linear_combination -p * (mix_eq m hq)
  rw [pricePower,exponent,min_eq_left ((exponent_break m hq p).mpr hp.le),budget,
    Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hM,← Real.rpow_mul hS,he,hf,powerConstant]
  simp only [ite_eq_left hp]
  ring

lemma upper_formula (hm : 0 < m) (hq : 1 < q) (hp : critical m q < p) (hpu : p < q)
    (hM : 0 ≤ M) (hS : 0 ≤ S) :
    (p/(p-critical m q) + p/(q-p)) * (budget m q M S)^((q-p)/(q-critical m q)) *
      (2*2^q*M)^((p-critical m q)/(q-critical m q)) = pricePower m q p M S := by
  have hq' : 0 < q := by linarith
  have ht := sub_pos.mpr (critical_lt m hq)
  have hu : 0 < q-1 := by linarith
  have hc := zero_le_one.trans absolute_ge
  have hl := zero_le_one.trans (loss_ge hq)
  have he : mix m q * ((q-p)/(q-critical m q)) = (q-p)/(q-1) := by
    field_simp
    linarith [mix_eq m hq]
  have hf : (1-mix m q) * ((q-p)/(q-critical m q)) + (p-critical m q)/(q-critical m q) =
      (p-(q-p)/(q-1))/q := by
    calc
      _ = 1 - (q-p)/(q-1) := by rw [← he]; field_simp; ring
      _ = _ := by field_simp; ring
  have hh : (q-p)/(q-1) ≤ p/(m+1:ℝ) :=
    le_of_not_ge (mt (exponent_break m hq p).mp hp.not_ge)
  rw [pricePower,exponent,min_eq_right hh,powerConstant]
  simp only [ite_eq_right hp.not_gt]
  have hw := sub_pos.mpr (mix_lt hm hq)
  have hv := sub_pos.mpr hp
  have hy := sub_pos.mpr hpu
  rw [budget,Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) hM,
    ← Real.rpow_mul hM,← Real.rpow_mul hS,he,← hf,Real.rpow_add_of_nonneg hM (by positivity) (by positivity)]
  ring

end TruthMines.MomentSlicing
