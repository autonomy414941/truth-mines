module

public import TruthMines.Results.CramerWold.Scaling

/-!
# An odd projected test has uniformly bounded deviation from a linear function
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CramerWold

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap

namespace Sharp

variable {s a t : ℝ} (p : Scalar)

lemma linear_error (hs : 1 < s) (ha : 0 ≤ a) (hu : a ≤ 1) :
    |response p s a - a * response p s 1| ≤ 2 := by
  rcases ha.eq_or_lt with he|ha
  · simp [← he,response,p.zero]
  have h := (residual p hs ha hu).trans (boundary hs ha.le)
  have he : |(a-a^s)*response p s 1| ≤ 1 := by
    have hn := sub_nonneg.mpr (Real.rpow_le_self_of_le_one ha.le hu hs.le)
    rw [abs_mul,abs_of_nonneg hn]
    exact (mul_le_mul_of_nonneg_left (response_bound p hs) hn).trans (boundary hs ha.le)
  rw [abs_le] at h he ⊢
  constructor <;> linarith

def rescale (ht : 0 < t) : Scalar where
  f x := p.f (t*x) / t
  zero := by simp [p.zero]
  lip x y := by
    rw [← sub_div,abs_div,abs_of_pos ht,div_le_iff₀ ht]
    exact (p.lip ..).trans_eq (by rw [← mul_sub,abs_mul,abs_of_pos ht,mul_comm])

lemma rescale_eq (ht : 0 < t) (s a : ℝ) :
    response (rescale p ht) s a = response p s (t*a)/t := by
  simp only [response,rescale,integral_div,mul_assoc]

lemma scaled_error (hs : 1 < s) (ht : 0 < t) (ha : 0 ≤ a) (hu : a ≤ 1) :
    |response p s (t*a) - a * response p s t| ≤ 2*t := by
  have he := linear_error (rescale p ht) hs ha hu
  rw [rescale_eq,rescale_eq,mul_one,← mul_div_assoc,← sub_div,abs_div,
    abs_of_pos ht,div_le_iff₀ ht] at he
  exact he

def reflect : Scalar where
  f x := p.f (-x)
  zero := by simp [p.zero]
  lip x y := (p.lip ..).trans_eq (by rw [neg_sub_neg,abs_sub_comm])

lemma reflect_eq (s a : ℝ) : response (reflect p) s a = response p s (-a) := by
  simp [response,reflect]

def contrast (s a : ℝ) := response p s a - response p s (-a)

lemma contrast_neg (s a : ℝ) : contrast p s (-a) = -contrast p s a := by
  simp [contrast]

private lemma nonneg_error (hs : 1 < s) (ht : 0 < t) (ha : 0 ≤ a) (hu : a ≤ 1) :
    |contrast p s (t*a) - a * contrast p s t| ≤ 4*t := by
  have h := scaled_error p hs ht ha hu
  have h' := scaled_error (reflect p) hs ht ha hu
  rw [reflect_eq,reflect_eq] at h'
  unfold contrast
  rw [abs_le] at h h' ⊢
  constructor <;> linarith

theorem contrast_error (hs : 1 < s) (ht : 0 < t) (ha : |a| ≤ 1) :
    |contrast p s (t*a) - a * contrast p s t| ≤ 4*t := by
  rw [abs_le] at ha
  rcases le_total 0 a with h|h
  · exact nonneg_error p hs ht h ha.2
  have he := nonneg_error p hs ht (neg_nonneg.mpr h) (by linarith)
  rwa [mul_neg,contrast_neg,neg_mul,neg_sub_neg,abs_sub_comm] at he

end Sharp

end TruthMines.CramerWold
