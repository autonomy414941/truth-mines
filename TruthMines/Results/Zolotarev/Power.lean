module

public import TruthMines.Results.Zolotarev.Statement
public import TruthMines.Results.Zolotarev.Weighted

/-!
# Specialization to q-th moments
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier

variable {d p : ℕ} {q D : ℝ} {μ : Measure (Space d)} [IsProbabilityMeasure μ]

def powerProfile (p : ℕ) {q : ℝ} (hq : (p:ℝ) ≤ q) : Profile where
  w r := (max 1 r) ^ (q-p)
  mono := fun a b h => Real.rpow_le_rpow (le_trans zero_le_one (le_max_left ..))
    (max_le_max le_rfl h) (sub_nonneg.mpr hq)
  one := by simp

def powerWeight (p : ℕ) {q : ℝ} (hq : (p:ℝ) < q) : Profile := powerProfile p hq.le

lemma powerProfile_bound (hq : (p:ℝ) ≤ q) (x : Space d) :
    (powerProfile p hq).cost p x ≤ 1 + ‖x‖^q := by
  simp only [Profile.cost,powerProfile,← max_assoc,max_self]
  rcases le_total ‖x‖ 1 with h|h
  · rw [max_eq_left h,Real.one_rpow,mul_one,Real.rpow_natCast]
    exact (pow_le_one₀ (norm_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
  rw [max_eq_right h,← Real.rpow_add (zero_lt_one.trans_le h),add_sub_cancel]
  exact le_add_of_nonneg_left zero_le_one

lemma powerWeight_bound (hq : (p:ℝ) < q) (x : Space d) :
    (powerWeight p hq).cost p x ≤ 1 + ‖x‖^q :=
  powerProfile_bound hq.le x

lemma Moment.budget (h : Moment μ q) (hq : (p:ℝ) < q) :
    Budget (powerWeight p hq) p μ := by
  have hi := (integrable_const (1:ℝ)).add h.1
  have he := hi.mono' ((powerWeight p hq).cost_meas p).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg ((powerWeight p hq).cost_nn p x)]
      exact powerWeight_bound hq x)
  refine ⟨he,(integral_mono he hi (powerWeight_bound hq)).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) h.1]
  simpa [one_add_one_eq_two] using add_le_add (le_refl (1:ℝ)) h.2

lemma powerLevel (hp : 0 < p) (hq : (p:ℝ) < q) (d : ℕ) [NeZero d] (i : ℕ) :
    (powerWeight p hq).atLevel i ^ (-(loss d / p)) ≤ 1 / CramerWold.dilation (q/p) i := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hd : (1:ℝ) ≤ d := by exact_mod_cast (NeZero.one_le (n := d))
  rw [Real.rpow_neg ((powerWeight p hq).level_pos i).le,one_div]
  apply inv_anti₀ (CramerWold.dilation_pos ((one_lt_div hp').mpr hq) _)
  simp only [Profile.atLevel,powerWeight,powerProfile]
  rw [max_eq_right (unit_le_radius i),← Real.rpow_mul (radius_pos' i).le,
    CramerWold.dilation,CramerWold.growth,radius,
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (i:ℝ),
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  apply pow_le_pow_left₀ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold loss
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hq.le) (sub_nonneg.mpr hd)]

lemma partial_bound (hp : 0 < p) (hq : (p:ℝ) < q) (d : ℕ) [NeZero d] (n : ℕ) :
    (powerWeight p hq).partialSum (loss d / p) n ≤ 8 * (q/(q-p)) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  refine (sum_le_sum (s := range n) fun i _ => powerLevel hp hq d i).trans
    ((CramerWold.dilation_total ((one_lt_div hp').mpr hq) n).trans_eq ?_)
  rw [lossFactor,div_sub_one hp'.ne',div_div_div_cancel_right₀ hp'.ne']

lemma exponent_pos (d p : ℕ) : 0 < exponent d p := by
  unfold exponent loss
  positivity

lemma exponent_le (d p : ℕ) : exponent d p ≤ 1 := by
  unfold exponent loss
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))

lemma power_modulus (hp : 0 < p) (hq : (p:ℝ) < q) (d : ℕ) [NeZero d] (hD : 0 < D) :
    (powerWeight p hq).modulus (loss d / p) D ≤
      8 * (D * (q/(q-p))) ^ exponent d p := by
  have hq' := sub_pos.mpr hq
  have hx : 0 < q := by linarith
  refine ciSup_le fun n => (min_le_right ..).trans ?_
  have hi := (powerWeight p hq).prefix_pos (loss d / p) n
  calc
    _ ≤ (8 * (D * (q/(q-p)))) ^ exponent d p := by
      apply Real.rpow_le_rpow (mul_pos hD hi).le _ (exponent_pos ..).le
      linarith [mul_le_mul_of_nonneg_left (partial_bound hp hq d (n+1)) hD.le]
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      exact mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8)
          (exponent_le d p)).trans_eq (Real.rpow_one _)) (by positivity)

end TruthMines.Zolotarev
