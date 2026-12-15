module

public import TruthMines.MomentSlicing.Localization

/-!
# Balance a localized inverse bound against a tail estimate
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.Core.TransportDual TruthMines.WeakSlicing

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

end TruthMines.MomentSlicing
