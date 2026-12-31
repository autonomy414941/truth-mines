module

public import TruthMines.Results.Zolotarev.Prices

/-!
# Telescoping the test up to the stopping radius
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

variable {d p k : ℕ} {W : Profile} {μ ν : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Space d → ℝ} {D F L : ℝ} {χ : ℕ → Space d → ℝ}

def factor (p : ℕ) (L : ℝ) := 2048^p * (2 * localConstant^p * L)

lemma factor_ge (p : ℕ) (hL : 0 ≤ L) : L ≤ factor p L := by
  have he : 1 ≤ (2048:ℝ)^p := one_le_pow₀ (by norm_num)
  have hc : 1 ≤ localConstant^p := one_le_pow₀ local_one
  exact (le_mul_of_one_le_left hL (by linarith : 1 ≤ 2 * localConstant^p)).trans
    (le_mul_of_one_le_left (mul_nonneg (by linarith) hL) he)

lemma Anchored.telescoping (h : Anchored f p L) (hp : 0 < p) (hμ : Budget W p μ)
    (hν : Budget W p ν) (ha : Angular μ ν p D)
    (C : Cut W (loss d / p) (p.factorial * D) F k)
    (c : ∀ i, Cutoff (χ i) p (2*radius i)) :
    |gap μ ν (clip (χ k) f) - gap μ ν (clip (χ 0) f)| ≤
      factor p L * (9 * (F / p.factorial)) := by
  have hn := h.nonneg.trans (factor_ge p h.nonneg)
  have hi (i : ℕ) := h.center (c i) (radius_pos' _)
  let A (i : ℕ) := gap μ ν (clip (χ i) f)
  rw [← sum_range_sub A k]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (prices hμ hν hp C) hn))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have he := c (i+1)
  rw [show radius (i+1) = 2*radius i by simp [radius,pow_succ'] ] at he
  unfold A
  rw [← gap_sub ((hi _).int μ) ((hi _).int μ) ((hi _).int ν) ((hi _).int ν)]
  exact (h.shell (c i) he (radius_pos' i)).price ha hp (radius_pos' i)
    (mul_pos C.pos (W.level_pos i))

lemma Anchored.initial (h : Anchored f p L) (hp : 0 < p)
    (ha : Angular μ ν p D) (C : Cut W (loss d / p) (p.factorial * D) F k)
    (hk : 0 < k) {ψ : Space d → ℝ} (c : Cutoff ψ p (2*radius 0)) :
    |gap μ ν (clip ψ f)| ≤ factor p L * (3 * (F / p.factorial)) := by
  have hn := h.nonneg.trans (factor_ge p h.nonneg)
  refine ((h.center c (radius_pos' _)).price ha hp (radius_pos' _) C.pos).trans
    (mul_le_mul_of_nonneg_left ?_ hn)
  have hm (P : Measure (Space d)) [IsProbabilityMeasure P] : massBeyond P 0 = 1 := by
    simp [massBeyond]
  rw [hm μ,hm ν,show radius 0 = 1 by simp [radius],one_pow,one_mul]
  linarith [first_spectrum C hk ha.nn]

end TruthMines.Zolotarev
