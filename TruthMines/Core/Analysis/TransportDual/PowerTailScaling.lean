/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.WeakMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power-tail interpolation and balanced transport scaling
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Core.Analysis.SlicedTransport

open TruthMines.Core.MeasureTheory.WeakMoment

/-- The order p of the observation, the exponent m of the spatial
volume penalty, and the available tail order q. -/
structure Scaling (p m q : ℝ) : Prop where
  one : 1 ≤ p
  loss : 0 < m
  lt : p < q

namespace Scaling

def radius (p m q : ℝ) := (m+p)/(q+m)

def point (p m q : ℝ) := radius p m q * q

def weight (m q : ℝ) := q/(q+m)

def power (p m q t : ℝ) := min (t/(m+p)) ((q-t)/(q-p))

/-- The strong-cost coefficient for a coupling whose q-tail bound is
`2 * 2^q * M`, as obtained from the two marginal tails by the triangle inequality.
The generic two-tail interpolation theorem has independent tail coefficients. -/
def momentFactor (s C q t : ℝ) :=
  if t < s then s/(s-t) * C^(t/s)
  else (t/(t-s) + t/(q-t)) * C^((q-t)/(q-s)) * (2 * 2^q)^((t-s)/(q-s))

def weakCost (m q C M D : ℝ) := C * M^(1-weight m q) * D^weight m q

def momentCost (p m q C M D t : ℝ) :=
  momentFactor (point p m q) C q t * M^((t - p * power p m q t)/q) * D^power p m q t

end Scaling

def radiusPower (m : ℕ) (q : ℝ) := (m+1 : ℝ)/(q+m)

def critical (m : ℕ) (q : ℝ) := radiusPower m q * q

def mix (m : ℕ) (q : ℝ) := q/(q+m)

def lossFactor (q : ℝ) := q/(q-1)

section GeneralScale

namespace Scaling

variable {p m q r : ℝ} (S : Scaling p m q)

lemma identity (p m q : ℝ) : point p m q = (m+p) * weight m q := by
  unfold point radius weight
  ring

include S

lemma pos : 0 < p := zero_lt_one.trans_le S.one

lemma above : 1 < q := S.one.trans_lt S.lt

lemma sum_pos : 0 < q+m := add_pos (S.pos.trans S.lt) S.loss

lemma radius_pos : 0 < radius p m q := div_pos (add_pos S.loss S.pos) S.sum_pos

lemma radius_lt : radius p m q < 1 := (div_lt_one S.sum_pos).mpr (by linarith [S.lt])

lemma weight_pos : 0 < weight m q := div_pos (S.pos.trans S.lt) S.sum_pos

lemma weight_lt : weight m q < 1 := (div_lt_one S.sum_pos).mpr (lt_add_of_pos_right _ S.loss)

lemma point_gt : p < point p m q := by
  rw [point,radius,div_mul_eq_mul_div,lt_div_iff₀ S.sum_pos]
  nlinarith [mul_lt_mul_of_pos_right S.lt S.loss]

lemma point_lt : point p m q < q := mul_lt_of_lt_one_left (S.pos.trans S.lt) S.radius_lt

lemma balance : point p m q + radius p m q * m = m+p := by
  rw [point,← mul_add,radius,div_mul_cancel₀ _ S.sum_pos.ne']

lemma tail : point p m q + (q-p) * weight m q = q := by
  rw [identity,← add_mul,weight,show m+p+(q-p) = q+m by ring,mul_div_cancel₀ _ S.sum_pos.ne']

lemma range (hr : 0 < r) (hu : r ≤ 1) :
    r ≤ r ^ radius p m q ∧ r ^ radius p m q ≤ 1 := by
  constructor
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr hu S.radius_lt.le
  exact Real.rpow_le_one hr.le hu S.radius_pos.le

lemma power_le (t : ℝ) : t/(m+p) ≤ (q-t)/(q-p) ↔ t ≤ point p m q := by
  rw [div_le_div_iff₀ (add_pos S.loss S.pos) (sub_pos.mpr S.lt),point,radius,
    div_mul_eq_mul_div,le_div_iff₀ S.sum_pos]
  constructor <;> intro h <;> linarith

end Scaling

end GeneralScale

section FirstScale

variable {m : ℕ} {q r L : ℝ}

lemma radius_pos (m : ℕ) (hq : 1 < q) : 0 < radiusPower m q := by
  have : 0 < q := by linarith
  unfold radiusPower
  positivity

lemma radius_lt (m : ℕ) (hq : 1 < q) : radiusPower m q < 1 := by
  unfold radiusPower
  exact (div_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) m])).mpr (by linarith)

lemma slicing_order (hm : 0 < m) (hq : 1 < q) : Scaling 1 m q :=
  ⟨le_rfl,by exact_mod_cast hm,hq⟩

lemma critical_gt (hm : 0 < m) (hq : 1 < q) : 1 < critical m q :=
  (slicing_order hm hq).point_gt

lemma critical_lt (m : ℕ) (hq : 1 < q) : critical m q < q :=
  mul_lt_of_lt_one_left (by linarith) (radius_lt m hq)

lemma critical_eq (m : ℕ) (hq : 1 < q) :
    critical m q + radiusPower m q * m = (m+1:ℝ) := by
  rw [critical,← mul_add,radiusPower,div_mul_cancel₀ _ (by linarith [Nat.cast_nonneg (α := ℝ) m])]

lemma critical_mix (m : ℕ) (q : ℝ) : critical m q = (m+1:ℝ) * mix m q := by
  unfold critical mix radiusPower
  ring

lemma mix_pos (m : ℕ) (hq : 1 < q) : 0 < mix m q := by
  have : 0 < q := by linarith
  unfold mix
  positivity

lemma mix_lt (hm : 0 < m) (hq : 1 < q) : mix m q < 1 := by
  have h : (0:ℝ) < m := by exact_mod_cast hm
  exact (div_lt_one (by linarith : 0 < q+m)).mpr (by linarith)

lemma loss_ge (hq : 1 < q) : 1 ≤ lossFactor q := (one_le_div (by linarith : 0 < q-1)).mpr (by linarith)

end FirstScale

section MomentCosts

namespace Scaling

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

/-- Apply the generic two-tail interpolation bound to the endpoint weak cost and
the coupling q-tail coefficient `2 * 2^q * M`. The latter is an explicit hypothesis,
not a universal bound for arbitrary measures or functions. -/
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

end MomentCosts

end TruthMines.Core.Analysis.SlicedTransport
