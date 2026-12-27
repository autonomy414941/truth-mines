module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonMatchedAspect
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Time spans across both cuts

The base ratio is positive and the base log excess is one-sided.
The Jensen remainders on the two geometries enter with opposite signs.
A common mass bound applies to the two arithmetic seam gates even
when the perturbed step has no reflection-positive transfer.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.TwoCut

open WilsonSlabExit WilsonBallBridge.Geometry BalancedSeam _root_.MeasureTheory

/-- First odd term in the logarithm of the odds ratio. -/
theorem lower_log {a b : ℝ} (hb : 0 < b) (h : b ≤ a) :
    (a-b)/(a+b) ≤ (1/2) * Real.log (a/b) := by
  have hp := add_pos (hb.trans_le h) hb
  have hx := div_nonneg (sub_nonneg.mpr h) hp.le
  have ht : (a-b)/(a+b) < 1 := by rw [div_lt_iff₀ hp]; linarith
  have he : (1+(a-b)/(a+b))/(1-(a-b)/(a+b)) = a/b := by
    rw [div_eq_iff (sub_pos.mpr ht).ne']
    field_simp
    ring
  have H := Real.sum_range_le_log_div hx ht 1
  rw [he] at H
  simpa using H

theorem mass {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |(a-b)/(a+b)| ≤ (1/2) * |Real.log (a/b)| := by
  have hp := add_pos ha hb
  rcases le_total b a with h|h
  · rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr h) hp.le)]
    exact (lower_log hb h).trans (by gcongr; exact le_abs_self _)
  · rw [← abs_neg, ← neg_div, neg_sub, add_comm a b,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr h) (add_pos hb ha).le)]
    have H := lower_log ha h
    rw [show b/a = (a/b)⁻¹ by rw [inv_div], Real.log_inv] at H
    exact H.trans (by gcongr; exact neg_le_abs _)

theorem threshold : 0.00990 ≤ Real.log (1.004975^2) := by
  have h := lower_log (a := 1.004975^2) (b := 1) (by norm_num) (by norm_num)
  rw [div_one] at h
  linarith only [h]

structure Response (Q : Pair) (w E D c : ℝ) : Prop where
  log_bound : ∃ z m₃ m₆ V₃ V₆ d : ℝ,
    0 ≤ z ∧ z ≤ 2*w ∧ |6*(m₃-m₆)| ≤ E ∧ |d| ≤ c ∧
    0 ≤ V₃ ∧ V₃ ≤ 9/8*D^2 ∧ 0 ≤ V₆ ∧ V₆ ≤ 36/8*D^2 ∧
    Q.excess = z + 2*(3*m₃+V₃) - (6*m₆+V₆) + d

structure Valid (w E D c f : ℝ) : Prop where
  up : 2*w + E + 9/4*D^2 + c + f ≤ 0.00990
  down : E + 9/2*D^2 + c + f ≤ 0.00990

variable {Q : Pair} {w E D c f : ℝ}

theorem Response.log (h : Response Q w E D c) (r : Valid w E D c f) :
    |Q.excess| + f ≤ 0.00990 := by
  obtain ⟨z, m₃, m₆, a, b, d, lz, uz, hm, hd, la, ua, lb, ub, e⟩ := h.log_bound
  rw [e, ← le_sub_iff_add_le, abs_le]
  obtain ⟨md, mu⟩ := abs_le.mp hm
  obtain ⟨dd, du⟩ := abs_le.mp hd
  constructor
  · linarith only [r.down, md, dd, lz, la, ub]
  · linarith only [r.up, mu, du, uz, ua, lb]

theorem Response.test {N s : ℕ} [NeZero s] {β : ℝ}
    (h : Response Q w E D c) (r : Valid w E D c f)
    (hm : Match (triple.pair N β s) Q f) :
    MatchedAspect.Test N β s := by
  refine .of_match hm le_rfl ?_
  have ht : Q.excess + f ≤ Real.log (1.004975^2) :=
    ((add_le_add_left (le_abs_self _) _).trans (h.log r)).trans threshold
  have he := Real.exp_le_exp.mpr ht
  rw [Pair.excess, Real.exp_add, Real.exp_log (div_pos (pow_pos Q.s 2) Q.b),
    Real.exp_log (by norm_num : 0 < (1.004975:ℝ)^2)] at he
  exact he

theorem Response.gates {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L R L' R' : Ω → ℝ} {a b : ℝ}
    (h : Response Q w E D c) (r : Valid w E D c f)
    (hs : Four μ L R L' R' (Q.small^2) Q.big) (ha : 0 < a) (hb : 0 < b) :
    |relative μ L R (gate L L' a) (gate R R' b)| + f/2 ≤ 0.00495 ∧
    |relative μ L R' (gate L L' a) (gate R' R b)| + f/2 ≤ 0.00495 := by
  rw [hs.opposite ha hb, abs_neg, hs.identity ha hb]
  have h₁ := mass (pow_pos Q.s 2) Q.b
  have h₂ := h.log r
  unfold Pair.excess at h₂
  constructor <;> linarith only [h₁, h₂]

end TruthMines.Core.MeasureTheory.GaugeTheory.TwoCut
