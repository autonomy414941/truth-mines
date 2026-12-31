module

public import TruthMines.Results.MixedSlicing.Smooth

/-!
# Simultaneous first and second angular estimates at every resolution
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MixedSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open TruthMines.CriticalFourierDisk
open scoped ContDiff

variable {d n k : ℕ} {a s t u x y r L B R : ℝ} {e : Space d}
variable [NeZero d] {μ ν : Measure (Disk d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {u v : Orth d → ℝ} {M N H b K : ℝ} {f : Test d}

def squareOrder (d : ℕ) := 1 + TruthMines.Core.Analysis.FourierTransport.loss d

lemma rescale_uniform (d : ℕ) [NeZero d] (t : ℝ) (B H U : ℝ) :
    B * (11*(1/t))^(d-1) * H * (2/(1*t)) * U =
      (B * 11^(d-1) * 2) * H * (U / t^(d:ℝ)) := by
  rw [Real.rpow_natCast,show t^d = t^(d-1) * t by
    rw [← pow_succ,Nat.sub_add_cancel (NeZero.pos d)]]
  rw [mul_pow,div_pow,one_pow]
  ring

lemma rescale_square (d : ℕ) (ht : 0 < t) (hH : 0 ≤ H) (C V : ℝ) :
    C * (2/(1*t)) * √((2/t)^d * (H^2 * b)) * V =
      (C * (2:ℝ)^squareOrder d) * H * (V / t^squareOrder d * √b) := by
  have he : ((2/t)^loss d)^2 = (2/t)^d := by
    rw [← Real.rpow_mul_natCast (by positivity),TruthMines.Core.Analysis.FourierTransport.loss]
    push_cast
    rw [div_mul_cancel₀ _ (by norm_num),Real.rpow_natCast]
  rw [← he,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity),
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hH,Real.div_rpow (by norm_num) ht.le,
    squareOrder,Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_add ht,
    Real.rpow_one,Real.rpow_one]
  ring

structure OneScale (d : ℕ) [NeZero d] (K : ℝ) : Prop where
  nn : 0 ≤ K
  bound : ∀ {μ ν : Measure (Disk d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      {u v : Orth d → ℝ} {t H b : ℝ} {f : Test d},
      Partition (realize μ) (realize ν) u v →
      0 < t → t ≤ 1 → vanishes f 4 → 0 ≤ H → 0 ≤ b → (∀ x, |f x| ≤ H) →
      (∫ x, f x ^ 2) ≤ H^2 * b →
      |delta μ ν ((averaging d).smooth t f)| ≤
        K * H * ((∫ g, u g ∂orthHaar d) / t^(d:ℝ) +
          √(∫ g, v g^2 ∂orthHaar d) / t^squareOrder d * √b)

theorem one_scale (d : ℕ) [NeZero d] (hd : 2 ≤ d) : ∃ K, OneScale d K := by
  obtain ⟨B,C,hB,hC,h⟩ := smooth_split hd
  refine ⟨max (B * 11^(d-1) * 2) (C * (2:ℝ)^squareOrder d),by
    constructor
    · exact le_max_of_le_left (by positivity)
    intro μ ν _ _ u v t H b f hP ht ht1 hs hH hb hl hq
    have hv := view_support ht ht1 (f := f) (fun x hx => hs x (by linarith))
    have hj := h (realized_first μ) (realized_first ν) hP
      (by positivity : 0 ≤ 2/(1*t)) (by positivity) hH (view_diff t f) hv (view_bound hl t)
    have he := (view_square hs ht ht1).trans
      (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (2/t)^d))
    change |delta μ ν (twice d t f)| ≤ _
    rw [delta_apply,← realize_read,← realize_read,twice_read _ zero_lt_one ht,
      twice_read _ zero_lt_one ht]
    refine hj.trans ?_
    rw [rescale_uniform d t,mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hH)
      (div_nonneg (integral_nonneg hP.left) (by positivity))) ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he)
      (by positivity : 0 ≤ C * (2/(1*t)))) (sqrt_nonneg _)).trans ?_
    rw [rescale_square d ht hH]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) hH) (by positivity)⟩

end TruthMines.MixedSlicing
