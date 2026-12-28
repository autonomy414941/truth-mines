module

public import TruthMines.Results.FiveBody.CostPays

/-!
# Power scales for the occupation tests

The speed is k²⁰⁰⁰, the exterior cutoff k⁸⁰⁰ and the high messenger
threshold k¹⁵⁰⁰. All coefficients independent of k may be collected
into a fixed F. One power of k absorbs the fixed losses.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange
open Real

structure Large (F k : ℝ) : Prop where
  fixed : 2 ≤ F
  absorb : 2^30 * F^100 ≤ k

namespace Large

variable {F k : ℝ} (h : Large F k)
include h

lemma one : 1 ≤ F := by linarith [h.fixed]
lemma pos : 0 < F := by linarith [h.fixed]

lemma small {a b : ℕ} (ha : a ≤ 30) (hb : b ≤ 100) : 2^a * F^b ≤ k := by
  refine le_trans ?_ h.absorb
  have := h.one
  gcongr
  norm_num

lemma le : F ≤ k := by simpa using h.small (by decide : 0 ≤ 30) (by decide : 1 ≤ 100)
lemma two : 2 ≤ k := h.fixed.trans h.le
lemma base : 1 ≤ k := h.one.trans h.le
lemma kpos : 0 < k := h.pos.trans_le h.le

lemma power {a b : ℕ} (he : a ≤ b) : k^a ≤ k^b := pow_le_pow_right₀ h.base he

lemma at_least {n : ℕ} (hn : 1 ≤ n) : F ≤ k^n :=
  h.le.trans (by simpa using h.power hn)

lemma between {x : ℝ} {a b : ℕ} (ha : a ≤ 10000) (hb : b ≤ 10000)
    (hl : 1/k^a ≤ x) (hu : x ≤ k^b) : InRange k x :=
  ⟨le_trans (one_div_le_one_div_of_le (pow_pos h.kpos a) (h.power ha)) hl,hu.trans (h.power hb)⟩

lemma simple {x : ℝ} {b : ℕ} (hb : b ≤ 10000) (hl : 1 ≤ x) (hu : x ≤ k^b) :
    InRange k x := h.between (by decide : 0 ≤ 10000) hb (by simpa) hu

lemma const_range : InRange k 1 :=
  h.simple (by decide : 0 ≤ 10000) le_rfl (by simp)

lemma ratio {x : ℝ} {b : ℕ} (hb : b ≤ 10000) (hl : 1 ≤ x) (hu : x ≤ k^b) :
    InRange k (F/x) := by
  refine h.between hb (by decide : 1 ≤ 10000) ?_ ?_
  · have := h.one
    have hx : 0 < x := by linarith
    gcongr
  · rw [pow_one]
    exact (div_le_self h.pos.le hl).trans h.le

lemma times {x : ℝ} {b : ℕ} (hb : b+1 ≤ 10000) (hl : 1 ≤ x) (hu : x ≤ k^b) :
    InRange k (F*x) := by
  refine h.simple hb (one_le_mul_of_one_le_of_one_le h.one hl) ?_
  rw [pow_succ']
  exact mul_le_mul h.le hu (by linarith) h.kpos.le

lemma short {x : ℝ} {a b : ℕ} (ha : a ≤ 10000) (hb : b+1 ≤ 10000)
    (hl : 1/k^a ≤ x) (hu : x ≤ k^b) : InRange k (F*x) := by
  have hk := h.kpos
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hl
  refine h.between ha hb (hl.trans (le_mul_of_one_le_left hx.le h.one)) ?_
  rw [pow_succ']
  exact mul_le_mul h.le hu hx.le hk.le

lemma suppress {a b c d : ℕ} (ha : a ≤ 30) (hb : b ≤ 100) (hc : 1+c ≤ d) :
    2^a * F^b * k^c ≤ k^d := by
  refine le_trans (mul_le_mul_of_nonneg_right (h.small ha hb) (pow_nonneg h.kpos.le _)) ?_
  simpa only [pow_add,pow_one] using h.power hc

lemma scaled {b : ℕ} : F*k^b ≤ k^(b+1) := by
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right h.le (pow_nonneg h.kpos.le _)

end Large

end PhaseChange
end TruthMines.FiveBody
