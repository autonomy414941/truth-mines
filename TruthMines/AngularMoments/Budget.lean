module

public import TruthMines.AngularMoments.Exponents
public import TruthMines.FourierCritical.Schedule

/-!
# Returning from the parameter D to any sufficiently small mixed budget
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.AngularMoments

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open TruthMines.MixedSlicing TruthMines.FourierCritical
open scoped ContDiff

variable {d n i j N : ℕ} {a s t u x y r β m q K H L B D R C : ℝ}
variable {δ : ℝ}

/-- The exact logarithmic powers in the original discrepancy variable. -/
def modulus (d : ℕ) (r q δ B : ℝ) :=
  let a := Scaling.weight (spatial d r) q
  (min B (depth δ))^(1-a) * (δ * (depth δ)^(1-r⁻¹))^a

structure Budget (r δ D : ℝ) : Prop where
  pos : 0 < D
  eq : target r D = δ
  large : 1 ≤ depth δ
  low : depth δ ≤ depth D
  high : depth D ≤ 2 * depth δ

lemma budget_exists (hr : 1 < r) (hδ : 0 < δ) (hu : 1 ≤ depth δ) :
    ∃ D, Budget r δ D := by
  let L := depth δ
  have hp := zero_lt_one.trans hr
  have hL : 1 ≤ L := hu
  have h₀ : 0 < L := zero_lt_one.trans_le hL
  have he : exp (-L) = δ := by
    rw [Real.exp_neg,show L = log (1/δ) from rfl,Real.exp_log (by positivity),one_div,inv_inv]
  let F (z : ℝ) := exp (-z) * z ^ r⁻¹
  have h₁ : δ ≤ F L := by
    unfold F
    rw [he]
    exact le_mul_of_one_le_right hδ.le (Real.one_le_rpow hL (by positivity))
  have h₂ : F (2*L) ≤ δ := by
    have h₃ : (2*L)^r⁻¹ ≤ exp L := by
      refine (Real.rpow_le_self_of_one_le (by linarith : 1 ≤ 2*L)
        (inv_le_one_of_one_le₀ hr.le)).trans ?_
      simpa only [mul_div_cancel_left₀ L (by norm_num : (2:ℝ) ≠ 0)] using
        Examples.half_exp (2*L)
    refine (mul_le_mul_of_nonneg_left h₃ (exp_pos (-(2*L))).le).trans_eq ?_
    rw [← Real.exp_add,show -(2*L)+L = -L by ring,he]
  have hc : Continuous F :=
    (Real.continuous_exp.comp continuous_id.neg).mul (Real.continuous_rpow_const (by positivity))
  obtain ⟨z,hz,hf⟩ := intermediate_value_Icc' (by linarith : L ≤ 2*L)
    hc.continuousOn ⟨h₂,h₁⟩
  have ha : depth (exp (-z)) = z := by
    rw [depth,one_div,← Real.exp_neg,neg_neg,Real.log_exp]
  exact ⟨exp (-z),exp_pos _,by rwa [target,ha],hu,hz.1.trans_eq ha.symm,ha.le.trans hz.2⟩

lemma double_power (hx : 0 ≤ x) (hy : x ≤ 2*y) (ha : a ∈ Icc (0:ℝ) 1) :
    x^a ≤ 2 * y^a := by
  have hu : 0 ≤ y := by linarith
  refine (Real.rpow_le_rpow hx hy ha.1).trans ?_
  rw [Real.mul_rpow (by norm_num) hu]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) ha.2)
    (Real.rpow_nonneg hu a)


def selected (δ D B : ℝ) := if depth δ ≤ B then depth D else B

namespace Budget

variable (h : Budget r δ D)
include h

lemma upper_regime (hB : 1 ≤ B) : Regime D (selected δ D B) := by
  refine ⟨h.pos,?_,?_⟩ <;> unfold selected <;> split_ifs with he
  · exact h.large.trans h.low
  · exact hB
  · exact le_rfl
  · exact (not_le.mp he).le.trans h.low

lemma lower_regime (hB : 1 ≤ B) : Regime D (min B (depth δ)) :=
  ⟨h.pos,le_min hB h.large,(min_le_right ..).trans h.low⟩

lemma product : D * depth D = δ * depth D ^ (1-r⁻¹) := by
  have hp := zero_lt_one.trans_le (h.large.trans h.low)
  rw [← h.eq,target,mul_assoc,← Real.rpow_add hp,add_sub_cancel,Real.rpow_one]

lemma compare (A : Setting d r q) (hδ : 0 < δ) (hB : 1 ≤ B) :
    modulus d r q δ B ≤ FourierCritical.rate (spatial d r) q D (min B (depth δ)) ∧
    FourierCritical.rate (spatial d r) q D (selected δ D B) ≤ 4 * modulus d r q δ B := by
  have hp := zero_lt_one.trans_le h.large
  have hu := zero_lt_one.trans_le (h.large.trans h.low)
  have he := zero_lt_one.trans_le hB
  have ha := A.scaling.weight_pos
  have hb := A.scaling.weight_lt
  have ht := A.rp
  have hv : 0 ≤ 1 - r⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ A.low.le)
  unfold modulus FourierCritical.rate
  rw [h.product]
  constructor
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le h.low hv) hδ.le) ha.le) (by positivity)
  have hc : selected δ D B ≤ 2 * min B (depth δ) := by
    unfold selected
    split_ifs with hs
    · rw [min_eq_right hs]
      exact h.high
    rw [min_eq_left (not_le.mp hs).le]
    linarith
  have hd := double_power hu.le h.high (show 1-r⁻¹ ∈ Icc (0:ℝ) 1 from
    ⟨hv,sub_le_self _ (by positivity)⟩)
  have hm : δ * depth D ^ (1-r⁻¹) ≤ 2 * (δ * depth δ ^ (1-r⁻¹)) :=
    (mul_le_mul_of_nonneg_left hd hδ.le).trans_eq (by ring)
  refine (mul_le_mul (double_power (h.upper_regime hB).bp.le hc
      (show 1 - Scaling.weight (spatial d r) q ∈ Icc (0:ℝ) 1 from
        ⟨sub_nonneg.mpr hb.le,sub_le_self _ ha.le⟩))
    (double_power (by positivity) hm ⟨ha.le,hb.le⟩)
    (by positivity) (by positivity)).trans_eq ?_
  ring

end Budget

end TruthMines.AngularMoments
