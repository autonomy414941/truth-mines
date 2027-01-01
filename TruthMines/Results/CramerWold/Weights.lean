module

public import TruthMines.Results.CramerWold.Shells

/-!
# Choose smoothing lengths and bound their total Fourier cost
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CramerWold

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap

variable {d : ℕ} {B q : ℝ} {μ : Measure (Space d)}

def growth (q : ℝ) := (2:ℝ)^((q-1)/4)
def dilation (q : ℝ) (i : ℕ) := (growth q)^i

lemma growth_lb (hq : 1 < q) : 1 + (q-1)/8 ≤ growth q := by
  rw [growth,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  refine le_trans ?_ (Real.add_one_le_exp _)
  nlinarith [Real.log_two_gt_d9]

lemma growth_gt (hq : 1 < q) : 1 < growth q := by linarith [growth_lb hq]

lemma dilation_ge (hq : 1 < q) (i : ℕ) : 1 ≤ dilation q i :=
  one_le_pow₀ (growth_gt hq).le

lemma dilation_pos (hq : 1 < q) (i : ℕ) : 0 < dilation q i := by
  linarith [dilation_ge hq i]

lemma dilation_scale (q : ℝ) (i : ℕ) :
    dilation q i ^ 4 * (2:ℝ)^i = ((2:ℝ)^q)^i := by
  have he : growth q ^4 * 2 = 2^q := by
    unfold growth
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),show (q-1)/4*(↑(4:ℕ):ℝ) = q-1 by
      push_cast;ring,Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_one,div_mul_cancel₀ _ (by norm_num)]
  rw [dilation,← pow_mul,Nat.mul_comm,pow_mul,← mul_pow,he]

lemma radius_power (hB : 0 < B) (q : ℝ) (i : ℕ) :
    (radius B i)^q = B^q * ((2:ℝ)^q)^i := by
  rw [radius,Real.mul_rpow hB.le (by positivity),← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    mul_comm (i:ℝ),Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]

lemma dilation_total (hq : 1 < q) (N : ℕ) :
    (∑ i ∈ Finset.range N, 1 / dilation q i) ≤ 8*lossFactor q := by
  have hg := growth_gt hq
  have hg' : 0 < growth q := by linarith
  have hs := hasSum_geometric_of_lt_one (inv_nonneg.mpr hg'.le) (inv_lt_one_of_one_lt₀ hg)
  simp_rw [one_div,dilation,← inv_pow]
  refine (hs.summable.sum_le_tsum (Finset.range N) fun i _ => by positivity).trans
    (hs.tsum_eq.le.trans ?_)
  calc
    _ = 1+1/(growth q - 1) := by
      have ht := sub_pos.mpr hg
      field_simp
      ring
    _ ≤ 1+1/((q-1)/8) := by
      have hh := sub_pos.mpr hq
      gcongr
      linarith [growth_lb hq]
    _ ≤ _ := by
      have hh := sub_pos.mpr hq
      unfold lossFactor
      field_simp
      linarith

lemma frequency_total [NeZero d] (hq : 1 < q) (N : ℕ) :
    (∑ i ∈ Finset.range N, (1 / dilation q i)^d) ≤ 8*lossFactor q := by
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (dilation_total hq N)
  have he := dilation_pos hq i
  simpa only [pow_one] using pow_le_pow_of_le_one (by positivity)
    ((one_div_le_one_div_of_le zero_lt_one (dilation_ge hq i)).trans_eq (by simp))
    (show 1 ≤ d from NeZero.one_le)

lemma mass_nonneg (μ : Measure (Space d)) (r : ℝ) : 0 ≤ massBeyond μ r :=
  measureReal_nonneg

lemma weak_total (hB : 0 < B) (hq : 1 < q) (hμ : Tails μ q (B^q)) (N : ℕ) :
    (∑ i ∈ Finset.range N, shellMass μ B (dilation q) i) ≤ 8*lossFactor q := by
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (dilation_total hq N)
  have he := dilation_pos hq i
  have hm : (radius B i)^q * massBeyond μ (radius B i) ≤ B^q :=
    hμ _ (radius_pos hB i)
  rw [radius_power hB,← dilation_scale] at hm
  refine (le_div_iff₀ he).mpr ?_
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hB q)
  rw [mul_one]
  refine le_trans ?_ hm
  rw [shellMass]
  calc
    _ = B^q * (dilation q i^3 * 2^i) * massBeyond μ (radius B i) := by ring
    _ ≤ _ := by
      have hn := mass_nonneg μ (radius B i)
      gcongr
      exact dilation_ge hq i
      decide

end TruthMines.CramerWold
