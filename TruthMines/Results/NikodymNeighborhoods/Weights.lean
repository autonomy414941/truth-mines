module

public import TruthMines.Results.NikodymNeighborhoods.Bands
public import TruthMines.Results.NikodymNeighborhoods.Pace

/-!
# Adding the costs of all the bands

The reciprocal square root in the projection bound is integrable.
We use its discrete majorant given by successive differences of the
square root, which telescope in either orientation.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods.Uniform

def weight (w d : ℝ) : ℝ := 1 + (√d - √(d-w)) / w

lemma weight_ge {w : ℝ} (hw : 0 < w) (d : ℝ) : 1 ≤ weight w d :=
  le_add_of_nonneg_right (div_nonneg
    (sub_nonneg.mpr (Real.sqrt_le_sqrt (sub_le_self _ hw.le))) hw.le)

lemma price_le {w d R : ℝ} (hw : 0 < w) (h : w ≤ d) (hu : d ≤ R+3) (hR : 0 ≤ R) :
    price d ≤ (16+2*R) * weight w d := by
  have hd := hw.trans_le h
  have hs := Real.sqrt_pos_of_pos hd
  have hc : √d ≤ R+4 := (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
  have he : w = (√d - √(d-w)) * (√d + √(d-w)) := by
    nlinarith only [Real.sq_sqrt hd.le,Real.sq_sqrt (sub_nonneg.mpr h)]
  have h₀ : 0 ≤ √d - √(d-w) :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (sub_le_self _ hw.le))
  have hi : 1/√d ≤ 2*((√d - √(d-w))/w) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hs hw]
    linarith only [he,sq_nonneg (√d - √(d-w))]
  have hh : price d = 2*(1/√d + 2 + √d) := by
    unfold price
    field_simp
    ring
  rw [hh,weight]
  nlinarith only [hc,hi,div_nonneg h₀ hw.le,mul_nonneg hR (div_nonneg h₀ hw.le)]

private lemma sqrt_diff {x y : ℝ} (h : x ≤ y+2) : √x - √y ≤ 2 := by
  rw [sub_le_iff_le_add,Real.sqrt_le_left (by positivity)]
  have hy : y ≤ (√y)^2 := (Real.sqrt_le_iff.mp (le_refl (√y))).2
  nlinarith [Real.sqrt_nonneg y]

namespace Schedule

variable (s : Schedule)

lemma weight_sum (k : ℕ) (y : ℝ) :
    ∑ i ∈ Finset.range (s.count k+1), weight (s.width k) (s.height k i y) ≤
      4 * (s.count k:ℝ) := by
  let d := fun i => s.height k i y
  let w := s.width k
  let m := s.count k + 1
  have hw : w ≤ 1 := dyad_one _
  have hp := s.width_pos k
  have hc : 1 ≤ (s.count k:ℝ) := by exact_mod_cast s.count_pos k
  have he : (m:ℝ)*w ≤ 2 := by
    simp only [m,Nat.cast_succ,add_mul,one_mul,w,s.count_width]
    linarith
  have hd : d m = d 0 - (m:ℝ)*w*side k := by
    simp only [d,w,height,origin,Nat.cast_zero]
    ring
  have h : ∑ i ∈ Finset.range m, (√(d i)-√(d i-w)) ≤ 2 := by
    rcases sides k with hs|hs
    · have h' (i : ℕ) : d i - w = d (i+1) := by simp [d,w,s.height_succ,hs]
      simp_rw [h',Finset.sum_range_sub' (fun i => √(d i))]
      apply sqrt_diff
      rw [hs] at hd
      linarith
    have h' (i : ℕ) : d i = d (i+1)-w := by simp [d,w,s.height_succ,hs]
    have h'' (i : ℕ) : √(d i)-√(d i-w) = √(d (i+1)-w) - √(d i-w) := by
      exact congrArg (fun r => √r-√(d i-w)) (h' i)
    simp_rw [h'',Finset.sum_range_sub (fun i => √(d i-w))]
    apply sqrt_diff
    rw [hs] at hd
    linarith
  simp only [weight,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    mul_one,Nat.cast_succ,← Finset.sum_div]
  have H := (div_le_iff₀ hp).mpr (show ∑ i ∈ Finset.range m, (√(d i)-√(d i-w)) ≤
      2 * (s.count k:ℝ) * s.width k by rw [mul_assoc,s.count_width,mul_one]; exact h)
  unfold m w d at H
  linarith only [hc,H]

end Schedule

end TruthMines.Results.NikodymNeighborhoods.Uniform
