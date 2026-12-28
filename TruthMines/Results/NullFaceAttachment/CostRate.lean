module

public import TruthMines.Results.NullFaceAttachment.MixedConnection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Uniform longitudinal cost rate derived from the optical hypotheses -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Optical

namespace Longitudinal

variable {g : Optical} {p : Event} {C H : ℝ}

def majorant (C : ℝ) := 4*C + 3*C*(1+C)^2

lemma metric_bound (hc : 0 < C) (ho : OpticalBounds g C) (hp : p ∈ interiorBox) (X W : Event) :
    |g.metric p X W| ≤ majorant C * ‖X‖ * ‖W‖ := by
  have ha := (one_div_pos.mpr hc).trans_le (ho.lapse _ hp).1
  have h1 : |X.2.2*W.1+X.1*W.2.2| ≤ ‖X‖*‖W‖ + ‖X‖*‖W‖ := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add
      (mul_le_mul (abs_u _) (abs_v _) (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul (abs_v _) (abs_u _) (abs_nonneg _) (norm_nonneg _))
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left (ho.lapse _ hp).2
    (show (0:ℝ) ≤ 2 by norm_num)) h1 (abs_nonneg _) (by positivity)
  have h3 := (eval_le (g.γ p) (g.screen p X) (g.screen p W)).trans
    (mul_le_mul (mul_le_mul (ho.gamma_norm hc hp) (ho.screen_le hp X) (norm_nonneg _)
      (by positivity)) (ho.screen_le hp W) (norm_nonneg _) (by positivity))
  unfold metric majorant
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_neg,abs_two,abs_of_pos ha]
  linarith only [h2,h3]

lemma dg_bound (hc : 1 ≤ C) (ho : OpticalBounds g C) (hp : p ∈ interiorBox)
    (hr : g.RegularAt p) (hn : g.NullAt p) (hb : g.BoundedAt C H p) (w : Plane) :
    |g.dg p U (direction w) (direction w)| ≤ 2 * majorant C * factor C * ‖direction w‖^2 := by
  have hc' := zero_lt_one.trans_le hc
  have hk : 0 ≤ majorant C := by unfold majorant;positivity
  let V := direction w
  have hh := hr.koszul U V V
  rw [add_sub_cancel_right] at hh
  rw [← hh,abs_mul,abs_two]
  apply (mul_le_mul_of_nonneg_left (metric_bound hc' ho hp _ _) zero_le_two).trans
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (connection hc ho hp hr hn hb w) hk) (norm_nonneg V)
  change majorant C * ‖g.Γ p U V‖ * ‖V‖ ≤ majorant C * (factor C*‖V‖) * ‖V‖ at he
  change 2*(majorant C * ‖g.Γ p U V‖ * ‖V‖) ≤ 2 * majorant C * factor C * ‖V‖^2
  linarith only [he]

def modulus (C : ℝ) := (8*C*majorant C*factor C+4*C*majorant C)*C^2

lemma modulus_pos (hc : 0 < C) : 0 < modulus C := by
  unfold modulus majorant factor
  positivity

lemma quotient {x y a b N : ℝ} (hc : 1 ≤ C) (ha : 1/C ≤ a) (ha' : a ≤ C)
    (hb : |b| ≤ C) (hx : |x| ≤ majorant C * N) (hy : |y| ≤ 2*majorant C*factor C*N) :
    |(y*(4*a) - x*(4*b))/(4*a)^2| ≤ modulus C * N := by
  have hc' := zero_lt_one.trans_le hc
  have hap := (one_div_pos.mpr hc').trans_le ha
  have h1 : |y*(4*a) - x*(4*b)| ≤ (8*C*majorant C*factor C+4*C*majorant C)*N := by
    apply (abs_sub _ _).trans
    simp only [abs_mul,abs_of_pos hap,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    linarith only [mul_le_mul hy (mul_le_mul_of_nonneg_left ha' (show (0:ℝ) ≤ 4 by norm_num))
      (by positivity) ((abs_nonneg _).trans hy),
      mul_le_mul hx (mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ 4 by norm_num))
      (by positivity) ((abs_nonneg _).trans hx)]
  have h2 : 1 ≤ C^2 * (4*a)^2 := by
    rw [← mul_pow]
    have hi : 1 ≤ C*(4*a) := by linarith only [(div_le_iff₀ hc').mp ha]
    nlinarith only [hi]
  have h3 := (abs_nonneg _).trans h1
  rw [abs_div,abs_of_nonneg (sq_nonneg (4*a))]
  unfold modulus
  apply (div_le_iff₀ (by positivity : 0 < (4*a)^2)).mpr
  linarith only [h1,mul_le_mul_of_nonneg_right h2 h3]

end Longitudinal

end TruthMines.Results.NullFaceAttachment
