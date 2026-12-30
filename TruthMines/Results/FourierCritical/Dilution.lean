module

public import TruthMines.Results.FourierCritical.Schedule

/-!
# The fraction of the probability assigned to the annuli
-/

@[expose] public section

open TruthMines.Core.Analysis.SlicedTransport

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierCritical

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.SlicingSharpness
open TruthMines.FourierTransport

namespace Examples

def divisor (q : ℝ) : ℝ := 24 + (6:ℝ)^q

def portion (q D B : ℝ) := B / depth D / divisor q

lemma divisor_pos (q : ℝ) : 0 < divisor q := by unfold divisor; positivity

variable {q D B : ℝ} (h : Regime D B)

lemma portion_bound (q D B : ℝ) : portion q D B * divisor q = B / depth D :=
  div_mul_cancel₀ _ (divisor_pos _).ne'

include h

lemma portion_pos (q : ℝ) : 0 < portion q D B :=
  div_pos (div_pos h.bp h.hp) (divisor_pos _)

lemma portion_cap (q : ℝ) : portion q D B ∈ Icc (0:ℝ) 1 := by
  refine ⟨(portion_pos h _).le,?_⟩
  have he : 1 ≤ divisor q := by unfold divisor; linarith [Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 6) q]
  exact (div_le_self (div_pos h.bp h.hp).le he).trans ((div_le_one h.hp).mpr h.cap)

lemma portion_tail (q : ℝ) : portion q D B * (6:ℝ)^q ≤ 1 := by
  have he : (6:ℝ)^q ≤ divisor q := le_add_of_nonneg_left (by norm_num)
  exact (mul_le_mul_of_nonneg_left he (portion_pos h q).le).trans
    ((portion_bound q D B).trans_le ((div_le_one h.hp).mpr h.cap))

lemma portion_moment (hq : 1 < q) :
    portion q D B * (length q D * (6:ℝ)^q) ≤ B := by
  rw [mul_comm (length q D : ℝ),← mul_assoc]
  have he : (6:ℝ)^q ≤ divisor q := le_add_of_nonneg_left (by norm_num)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left he (portion_pos h q).le)
    (length_cap hq h.hp.le) (Nat.cast_nonneg _) (mul_pos (portion_pos h q) (divisor_pos _)).le).trans_eq ?_
  rw [portion_bound q D B,div_mul_cancel₀ _ h.hp.ne']

lemma portion_error (q : ℝ) : 24 * portion q D B * shareError D B ≤ D := by
  have he : 24 ≤ divisor q := le_add_of_nonneg_right (by positivity)
  rw [mul_comm 24]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (portion_pos h q).le)
    (shareError_pos h).le).trans_eq ?_
  rw [portion_bound q D B,shareError]
  have := h.hp
  have := h.bp
  field_simp

lemma portion_total (hq : 1 < q) (hD : 4*q ≤ depth D) :
    B / (4*q*divisor q) ≤ portion q D B * length q D := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (length_ge hq hD) (portion_pos h q).le)
  have := h.hp
  have := divisor_pos q
  have : 0 < q := by linarith
  rw [portion]
  field_simp

lemma portion_rate (m q : ℝ) :
    B * shareError D B ^ Scaling.weight m q = rate m q D B := by
  rw [shareError,rate,Real.rpow_sub h.bp,Real.rpow_one,
    Real.div_rpow (mul_pos h.pos h.hp).le h.bp.le]
  ring

end Examples

end TruthMines.FourierCritical
