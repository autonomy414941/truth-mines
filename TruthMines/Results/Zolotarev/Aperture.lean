module

public import TruthMines.Results.Zolotarev.ScalarBounds

/-!
# Attenuation for directions outside the normal cap
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis

namespace Plates

open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {d k : ℕ} [NeZero d] {u w : Space d} {g : ℝ → ℝ} {R h L B : ℝ}

/-- The length of the translating vector is reciprocal to the
dimensionless angular separation. -/
lemma shifted (hw : 0 < ‖w‖)
    (he : ∀ z, ⟪lateral R z,u⟫ = h * coord u * ⟪z,w⟫) :
    ∃ b : Space d, ‖b‖ = ‖w‖⁻¹ ∧
      ∀ z, ⟪lateral R (z+b),u⟫ = ⟪lateral R z,u⟫ + h * coord u := by
  refine ⟨(‖w‖^2)⁻¹ • w,?_,fun z => ?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    field_simp
  rw [he,he,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    inv_mul_cancel₀ (by positivity),mul_add,mul_one]

lemma signal_decay (hg : Continuous g) (hb : ∀ t, |signal R h k u g t| ≤ B)
    (he : coord u = 0 ∨ ∀ z, ⟪lateral R z,u⟫ = h * coord u * ⟪z,w⟫) (t : ℝ) :
    |signal R h (k+1) u g t| * (1+‖w‖) ≤ B * (d+2:ℝ) := by
  have hB := (abs_nonneg _).trans (hb 0)
  rw [mul_add,mul_one,show (d+2:ℝ) = 1 + (d+1:ℝ) by ring,mul_add,mul_one]
  refine add_le_add (signal_trivial hg hb t) ?_
  rcases he with hz|he
  · rw [signal_succ R h k u hg,hz]
    simp only [mul_zero,add_zero,sub_self,zero_div,abs_zero,zero_mul]
    positivity
  rcases (norm_nonneg w).eq_or_lt with hz|hw
  · rw [← hz,mul_zero]
    positivity
  obtain ⟨b,hb',hs⟩ := shifted hw he
  have hi := noise_shift (fun z => signal R h k u g (t + ⟪lateral R z,u⟫))
    ((signal_cont R h k u hg).comp (by fun_prop)) (fun _ => hb _) b
  simp only [hs,hb',← add_assoc] at hi
  rw [signal_succ R h k u hg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hi (by norm_num : (0:ℝ) ≤ 2)) hw.le).trans_eq ?_
  field_simp

lemma signal_iterate (R h : ℝ) (k n : ℕ) (hg : Continuous g)
    (hb : ∀ t, |signal R h k u g t| ≤ B)
    (he : coord u = 0 ∨ ∀ z, ⟪lateral R z,u⟫ = h * coord u * ⟪z,w⟫)
    (t : ℝ) :
    |signal R h (k+n) u g t| ≤ B * (d+2:ℝ)^n / (1+‖w‖)^n := by
  induction n generalizing t with
  | zero => simpa only [Nat.add_zero,pow_zero,mul_one,div_one] using hb t
  | succ n ih =>
    rw [Nat.add_succ,pow_succ _ n,pow_succ (1+‖w‖),← div_div,le_div_iff₀ (by positivity)]
    refine (signal_decay hg ih he t).trans_eq ?_
    ring

lemma aperture (R : ℝ) (hh : 0 < h) (k n : ℕ) (hg : Smooth g (k+1) L)
    (hu : |coord u| ≤ 1) (he : coord u = 0 ∨ ∀ z, ⟪lateral R z,u⟫ = h * coord u * ⟪z,w⟫)
    (t : ℝ) :
    |signal R h (k+n) u g t| ≤ L * h^(k+1) * (d+2:ℝ)^n / (1+‖w‖)^n := by
  refine signal_iterate R h k n hg.regular.continuous (fun t => ?_) he t
  refine (signal_power R h k u hg t).trans (mul_le_mul_of_nonneg_left ?_ hg.nonneg)
  exact pow_le_pow_left₀ (abs_nonneg _)
    (by rw [abs_mul,abs_of_pos hh]; exact mul_le_of_le_one_right hh.le hu) _

end Plates

end TruthMines.Zolotarev
