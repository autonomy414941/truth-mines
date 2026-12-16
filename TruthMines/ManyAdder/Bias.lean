module

public import TruthMines.ManyAdder.Balance

/-!
# Fractional powers move the binomial mean towards the midpoint
-/

@[expose] public section

noncomputable section

namespace TruthMines.ManyAdder

open Finset Function Real
open scoped Classical

variable {h : ℕ} {a p : ℝ}

theorem binPowers_pos (h : ℕ) (a : ℝ) {p : ℝ} (hp : 0 < p) (hu : p < 1) :
    0 < binPowers h a p :=
  sum_pos (fun _ _ ↦ rpow_pos_of_pos (bin_pos _ hp hu) a) univ_nonempty

private theorem mean_bound {H m A B : ℝ} (hm : 0 < m) (ht : m < H)
    (ha : 0 < a) (hp : 0 < p) (hq : p < 1) (hB : 0 < B)
    (he : A * (1-p)^a = B * p^a) (hle : B / (H-m)^a ≤ A / m^a) :
    m ≤ H*p := by
  have hh := sub_pos.mpr ht
  have hq' := sub_pos.mpr hq
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hle
  have h := mul_le_mul_of_nonneg_right hle (rpow_nonneg hq'.le a)
  have he' : B * (m * (1-p))^a ≤ B * (p * (H-m))^a := by
    rw [mul_rpow hm.le hq'.le, mul_rpow hp.le hh.le, ← mul_assoc B (p^a), ← he]
    linarith only [h]
  have h' := (le_of_mul_le_mul_left he' hB)
  rw [rpow_le_rpow_iff (by positivity) (by positivity) ha] at h'
  linarith

/-- On the upper half of the parameter interval the power-biased expected
count is at most the ordinary expected count. -/
theorem power_bias (hh : 0 < h) (ha : 0 < a) (hu : a < 1) (hp : 1/2 ≤ p) (hq : p < 1) :
    ∑ k : Count h, bin p k ^ a * k.val ≤ binPowers h a p * (h * p) := by
  let w (k : Count h) := bin p k ^ a
  let W := ∑ k, w k
  let m := (∑ k, w k * k.val) / W
  have hp' : 0 < p := by linarith
  have hc : (0:ℝ) < h := by exact_mod_cast hh
  have hW : 0 < W := binPowers_pos h a hp' hq
  have hw (k : Count h) : 0 < w k := rpow_pos_of_pos (bin_pos _ hp' hq) a
  have hm : (h:ℝ)/2 ≤ m := (le_div_iff₀ hW).mpr
    (mean_ge_half (fun k ↦ (hw k).le) (upper_bin h ha hp hq))
  have hs : ∑ k, w k * k.val = W * m := (mul_div_cancel₀ _ hW.ne').symm
  have he (k : Count h) : 0 ≤ (h:ℝ) - k.val := sub_nonneg.mpr (count_le k)
  have ht : m < h := by
    have hh' : 0 < ∑ k, w k * ((h:ℝ) - k.val) :=
      sum_pos' (fun k _ ↦ mul_nonneg (hw k).le (he k)) ⟨0, mem_univ _,
        mul_pos (hw 0) (by simpa using hc)⟩
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hh'
    change 0 < W * h - ∑ k, w k * k.val at hh'
    rw [hs] at hh'
    exact lt_of_mul_lt_mul_left (sub_pos.mp hh') hW.le
  have hle := reflected_moment (fun k ↦ (hw k).le) (upper_bin h ha hp hq) ha hu hc hm ht hs
  have hb : 0 < ∑ k, w k * ((h:ℝ) - k.val)^a :=
    sum_pos' (fun k _ ↦ mul_nonneg (hw k).le (rpow_nonneg (he k) _)) ⟨0, mem_univ _,
      mul_pos (hw 0) (rpow_pos_of_pos (by simpa using hc) _)⟩
  have h := mean_bound ((half_pos hc).trans_le hm) ht ha hp' hq hb (balance h ha hp' hq) hle
  exact hs.trans_le (mul_le_mul_of_nonneg_left h hW.le)

end TruthMines.ManyAdder
