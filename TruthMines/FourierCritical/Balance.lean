module

public import TruthMines.FourierCritical.Loss

/-!
# Optimal scale for the joint tail and moment constraints
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierCritical

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport

/-- The order s transport cost, before taking its s-th root. -/
def rate (m q D B : ℝ) :=
  B^(1-Scaling.weight m q) * (D * depth D)^Scaling.weight m q

structure Regime (D B : ℝ) : Prop where
  pos : 0 < D
  one : 1 ≤ B
  cap : B ≤ depth D

def splitAt (p q D B : ℝ) := (B/(1*(D * depth D)))^(q-p)⁻¹

def excess (p q : ℝ) := q/(q-p)

variable {p m q D B : ℝ} (A : Scaling p m q) (h : Regime D B)

namespace Regime

include h

lemma bp : 0 < B := zero_lt_one.trans_le h.one

lemma large : 1 ≤ depth D := h.one.trans h.cap

lemma hp : 0 < depth D := h.bp.trans_le h.cap

lemma split_pos (p q : ℝ) : 0 < splitAt p q D B := by
  have := h.bp
  have := h.hp
  have := h.pos
  unfold splitAt
  positivity

include A

lemma balance : depth D * (D / splitAt p q D B ^ p) = B / splitAt p q D B ^ q := by
  have := balance_radius A.lt one_pos h.bp (mul_pos h.pos h.hp)
  simp only [one_mul] at this
  rw [← mul_div_assoc,mul_comm (depth D),splitAt,one_mul]
  exact this

lemma optimized :
    B * splitAt p q D B ^ (Scaling.point p m q-q) = rate m q D B := by
  simpa only [Real.one_rpow,one_mul,splitAt,rate] using
    optimize_radius A.lt one_pos h.bp (mul_pos h.pos h.hp) A.tail

lemma split_le : log (splitAt p q D B) ≤ depth D / (q-p) := by
  have hd := h.pos
  have hh := h.hp
  have hb := h.bp
  have hq := sub_pos.mpr A.lt
  rw [splitAt,Real.log_rpow (by positivity),inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hq.le
  apply Real.log_le_log (by positivity)
  rw [one_mul,div_le_div_iff₀ (by positivity) hd,one_mul,mul_comm D]
  exact mul_le_mul_of_nonneg_right h.cap hd.le

lemma logs :
    log (1/(D / splitAt p q D B ^ p)) ≤ excess p q * depth D ∧
    log (1/(1 / splitAt p q D B ^ q)) ≤ excess p q * depth D := by
  have hd := h.pos
  have hp := A.pos
  have hq := A.pos.trans A.lt
  have hL := h.split_pos p q
  have ht := sub_pos.mpr A.lt
  have hl := h.split_le A
  constructor
  · rw [one_div,inv_div,Real.log_div (by positivity) hd.ne',Real.log_rpow hL,
      sub_eq_add_neg,← Real.log_inv,show log D⁻¹ = depth D by rw [depth,one_div]]
    refine (add_le_add_left (mul_le_mul_of_nonneg_left hl hp.le) _).trans_eq ?_
    unfold excess
    field_simp
    ring
  · rw [one_div,one_div,inv_inv,Real.log_rpow hL,excess]
    exact (mul_le_mul_of_nonneg_left hl hq.le).trans_eq (by ring)

end Regime

end TruthMines.FourierCritical
