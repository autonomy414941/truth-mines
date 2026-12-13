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

namespace Scaling

def momentFactor (s C q t : ℝ) :=
  if t < s then s/(s-t) * C^(t/s)
  else (t/(t-s) + t/(q-t)) * C^((q-t)/(q-s)) * (2 * 2^q)^((t-s)/(q-s))

def weakCost (m q C M D : ℝ) := C * M^(1-weight m q) * D^weight m q

def momentCost (p m q C M D t : ℝ) :=
  momentFactor (point p m q) C q t * M^((t - p * power p m q t)/q) * D^power p m q t

variable {m q p t C M D : ℝ} (A : Scaling p m q)

include A

lemma lower_formula (ht : t < point p m q) (hC : 0 ≤ C) (hM : 0 ≤ M) (hD : 0 ≤ D) :
    point p m q / (point p m q-t) * (weakCost m q C M D)^(t/point p m q) =
      momentCost p m q C M D t := by
  have hs := A.pos.trans A.point_gt
  have hq := A.pos.trans A.lt
  have he : weight m q * (t/point p m q) = t / (m+p) := by
    have := A.weight_pos
    have := add_pos A.loss A.pos
    rw [identity]
    field_simp
  have hf : (1-weight m q) * (t/point p m q) = (t-p*(t/(m+p)))/q := by
    rw [← he,eq_div_iff hq.ne']
    field_simp
    linear_combination -t * A.tail
  rw [momentCost,power,min_eq_left ((A.power_le t).mpr ht.le),weakCost,
    Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hM,← Real.rpow_mul hD,he,hf,momentFactor]
  simp only [ite_eq_left ht]
  ring

lemma upper_formula (ht : point p m q < t) (hqu : t < q) (hC : 0 ≤ C)
    (hM : 0 ≤ M) (hD : 0 ≤ D) :
    (t/(t-point p m q) + t/(q-t)) * (weakCost m q C M D)^((q-t)/(q-point p m q)) *
      (2*2^q*M)^((t-point p m q)/(q-point p m q)) = momentCost p m q C M D t := by
  have hq := A.pos.trans A.lt
  have hv := sub_pos.mpr A.point_lt
  have hu := sub_pos.mpr A.lt
  have he : weight m q * ((q-t)/(q-point p m q)) = (q-t)/(q-p) := by
    field_simp
    linarith [A.tail]
  have hf : (1-weight m q) * ((q-t)/(q-point p m q)) + (t-point p m q)/(q-point p m q) =
      (t-p*((q-t)/(q-p)))/q := by
    calc
      _ = 1 - (q-t)/(q-p) := by rw [← he]; field_simp; ring
      _ = _ := by field_simp; ring
  have hh : (q-t)/(q-p) ≤ t/(m+p) := le_of_not_ge (mt (A.power_le t).mp ht.not_ge)
  rw [momentCost,power,min_eq_right hh,momentFactor]
  simp only [ite_eq_right ht.not_gt]
  have hw := sub_pos.mpr A.weight_lt
  have hx := sub_pos.mpr ht
  have hy := sub_pos.mpr hqu
  rw [weakCost,Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) hM,
    ← Real.rpow_mul hM,← Real.rpow_mul hD,he,← hf,Real.rpow_add_of_nonneg hM (by positivity) (by positivity)]
  ring

lemma strong {X : Type*} [MeasurableSpace X] {η : Measure X} [IsProbabilityMeasure η]
    {f : X → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (he : Weak η f (point p m q) (weakCost m q C M D)) (hh : Weak η f q (2*2^q*M))
    (ht : 0 < t) (htq : t < q) (hc : t ≠ point p m q) :
    Integrable (fun x => f x ^ t) η ∧ ∫ x, f x ^ t ∂η ≤ momentCost p m q C M D t := by
  rcases hc.lt_or_gt with hu|hu
  · rw [← A.lower_formula hu hC hM hD]
    exact small_powers hf hn ht hu he
  rw [← A.upper_formula hu htq hC hM hD]
  exact interpolate_powers hf hn ht hu htq he hh

end Scaling

variable {d m : ℕ} {q M S p : ℝ}

def exponent (m : ℕ) (q p : ℝ) :=
  min (p/(m+1 : ℝ)) ((q-p)/(q-1))

def powerConstant (m : ℕ) (q p : ℝ) :=
  Scaling.momentFactor (critical m q) (absolute ^ critical m q * lossFactor q) q p

def pricePower (m : ℕ) (q p M S : ℝ) :=
  powerConstant m q p * M^((p - exponent m q p)/q) * S^exponent m q p

lemma exponent_break (m : ℕ) (hq : 1 < q) (p : ℝ) :
    p/(m+1:ℝ) ≤ (q-p)/(q-1) ↔ p ≤ critical m q := by
  rw [div_le_div_iff₀ (by positivity) (by linarith),critical,radiusPower,div_mul_eq_mul_div,
    le_div_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])]
  constructor <;> intro h <;> linarith

end TruthMines.MomentSlicing
