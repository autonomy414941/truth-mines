module

public import TruthMines.Results.WeakSlicing.Recovery

/-!
# A dimension-free one-scale inverse estimate
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_pos)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeakSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar

open scoped InnerProductSpace

namespace Slab

variable {d n : ℕ} (A : Slab d n)

private lemma numerical (n : ℕ) :
    (2:ℝ)^n * 4 * 5^(2*n+1) * 2^(2*n+1) * 4^(n+1) ≤ 64^(2*n+1+1) := by
  calc
    _ = 160 * (800:ℝ)^n := by
      rw [pow_succ (5:ℝ) (2*n),pow_succ (2:ℝ) (2*n),pow_succ (4:ℝ) n,
        pow_mul (5:ℝ) 2 n,pow_mul (2:ℝ) 2 n]
      rw [show (800:ℝ) = 2 * 5^2 * 2^2 * 4 by norm_num]
      simp only [mul_pow]
      ring
    _ ≤ 4096 * 4096^n := by gcongr <;> norm_num
    _ = _ := by
      conv_lhs => rw [show (4096:ℝ) = 64^2 by norm_num]
      conv_rhs => rw [pow_succ,pow_succ,pow_mul]
      ring

private lemma volume_ratio : unitVolume A.V ≤ 2^(2*n+1) * unitVolume A.Wide := by
  have h := mul_le_mul_of_nonneg_left A.wide_volume
    (by positivity : 0 ≤ (2:ℝ)^(2*n+1))
  rwa [← mul_assoc,← mul_pow,show (2:ℝ) * (1/2) = 1 by norm_num,one_pow,one_mul] at h

lemma normalize {r : ℝ} (hr : 0 < r) :
    r^(2*n+1) * (2^n * (4 * √(step (n+1) r) * (5^(2*n+1) * unitVolume A.V))) ≤
      64^(2*n+1+1) * radialFactor A.Wide (n+1) r := by
  have hv := unitVolume_pos A.V
  have hw := unitVolume_pos A.Wide
  have ht := step_nn (n+1) r
  have he : √(step (n+1) r) ≤ r := by
    refine sqrt_le_iff.mpr ⟨hr.le,?_⟩
    rw [← step_eq (by omega : 0 < n+1)]
    exact le_mul_of_one_le_left ht (by exact_mod_cast (show 1 ≤ n+1 by omega))
  let a := ((n+1).factorial : ℝ) * step (n+1) r ^ (n+1)
  have ha : 0 ≤ a := by unfold a; positivity
  calc
    _ ≤ r^(2*n+1) * (2^n * (4 * r * (5^(2*n+1) *
        (2^(2*n+1) * unitVolume A.Wide)))) := by gcongr; exact A.volume_ratio
    _ = (2^n * 4 * 5^(2*n+1) * 2^(2*n+1)) * r^(2*(n+1)) * unitVolume A.Wide := by
      rw [show 2*(n+1) = 2*n+1+1 by omega,pow_succ r (2*n+1)]
      ring
    _ ≤ (2^n * 4 * 5^(2*n+1) * 2^(2*n+1)) *
        (4^(n+1)*a) * unitVolume A.Wide := by
      gcongr
      exact Slice.scale_bound (by omega) _
    _ = (2^n * 4 * 5^(2*n+1) * 2^(2*n+1) * 4^(n+1)) * (unitVolume A.Wide * a) := by ring
    _ ≤ 64^(2*n+1+1) * (unitVolume A.Wide * a) :=
      mul_le_mul_of_nonneg_right (numerical _) (by positivity)
    _ = _ := by unfold a radialFactor; ring

variable [NeZero d] (μ ν : Measure (Disk d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem one_scale_radius (i : ℕ) {K R : ℝ} (hK : 0 < K) (hR : 0 < R)
    {f : Test d} (hf : vanishes f (5*R)) {L : ℝ} (hL : 0 < L)
    (h : ∀ x y, |f x - f y| ≤ L * dist x y) :
    scale i^(2*n+1) * |delta μ ν (dilate K (A.smooth (scale i) f))| ≤
      64^(2*n+1+1) * R^(2*n+1) * L * (K * sliced μ ν A.V) := by
  have hp := radialFactor_pos A.Wide (by omega : 0 < n+1) (scale_pos i)
  have he := A.basic μ ν i hK hR hf hL h
  rw [abs_mul, abs_of_pos hp, mul_pow] at he
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm _ (scale i ^ _)]
  refine (mul_le_mul_of_nonneg_left he (pow_nonneg (scale_pos _).le _)).trans ?_
  have hS := sliced_nn μ ν A.V
  have h' := mul_le_mul_of_nonneg_right (A.normalize (scale_pos i))
    (by positivity : 0 ≤ R^(2*n+1) * L * (K * sliced μ ν A.V))
  convert h' using 1 <;> ring

theorem one_scale (i : ℕ) {f : Test d} (hf : vanishes f 4) {L : ℝ} (hL : 0 < L)
    (h : ∀ x y, |f x - f y| ≤ L * dist x y) :
    scale i^(2*n+1) * |delta μ ν (A.smooth (scale i) f)| ≤
      64^(2*n+1+1) * L * sliced μ ν A.V := by
  have he := A.one_scale_radius μ ν i (K := 1) (R := 1) zero_lt_one zero_lt_one
    (f := f) (fun x hx => hf x (by linarith)) hL h
  have hd : dilate 1 (A.smooth (scale i) f) = A.smooth (scale i) f := by ext; simp [dilate]
  simpa only [hd,one_pow,mul_one,one_mul] using he

end Slab

end TruthMines.WeakSlicing
