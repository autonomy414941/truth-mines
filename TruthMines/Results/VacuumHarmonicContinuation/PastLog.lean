module

public import TruthMines.Results.VacuumHarmonicContinuation.PastLayers
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Logarithmic cost for maximizing a truncated first moment -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
namespace Past

variable {a b t l m : ℝ} {f : ℝ → ℝ}

lemma layer_log (v : ℝ) (h : 0 ≤ m) :
    (∫ x in (0:ℝ)..m, (1+x)⁻¹ * (v-x)) = (1+v) * Real.log (1+m) - m := by
  have he : (∫ x in (0:ℝ)..m, (1+x)⁻¹ * (v-x)) =
      ((1+v) * Real.log (1+m) - m) - ((1+v) * Real.log (1+0) - 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => (1+v) * Real.log (1+x) - x) ?_ ?_
    · intro x hx
      rw [uIcc_of_le h] at hx
      have hh : 1+x ≠ 0 := by linarith [hx.1]
      convert ((((hasDerivAt_id' x).const_add 1).log hh).const_mul (1+v)).sub
        (hasDerivAt_id' x) using 1
      field_simp
      ring
    exact ContinuousOn.intervalIntegrable_of_Icc h
      (((continuousOn_const.add continuousOn_id).inv₀ (fun x hx => (add_pos_of_pos_of_nonneg zero_lt_one hx.1).ne')).mul
        (continuousOn_const.sub continuousOn_id))
  simpa using he

theorem peak_log (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hn : ∀ t ∈ Icc a b, 0 ≤ f t) :
    (∫ t in a..b, peak a f t) ≤
      ∫ t in a..b, (1+f t) * Real.log (1+peak a f t) := by
  have hi := layers hab hf hn (k := fun x => (1+x)⁻¹)
    ((continuousOn_const.add continuousOn_id).inv₀
      fun x hx => (add_pos_of_pos_of_nonneg zero_lt_one hx).ne')
    (fun x hx => inv_nonneg.mpr (add_nonneg zero_le_one hx))
  have hm := peak_cont hf
  have hp (t : ℝ) (ht : t ∈ Icc a b) := (hn t ht).trans (peak_self hf ht)
  have he : (∫ t in a..b, ∫ x in (0:ℝ)..peak a f t, (1+x)⁻¹ * (f t-x)) =
      ∫ t in a..b, (1+f t) * Real.log (1+peak a f t) - peak a f t :=
    intervalIntegral.integral_congr (by
      rw [uIcc_of_le hab]
      exact fun t ht => layer_log _ (hp _ ht))
  rw [he,intervalIntegral.integral_sub] at hi
  · exact sub_nonneg.mp hi
  · exact ContinuousOn.intervalIntegrable_of_Icc hab <|
      (continuousOn_const.add hf).mul ((continuousOn_const.add hm).log
        fun t ht => (add_pos_of_pos_of_nonneg zero_lt_one (hp t ht)).ne')
  exact hm.intervalIntegrable_of_Icc hab

def clip (f : ℝ → ℝ) (k x : ℝ) := min (f x) k

theorem clip_cont {S : Set ℝ} (hf : ContinuousOn f S) (k : ℝ) :
    ContinuousOn (clip f k) S :=
  hf.inf continuousOn_const

theorem clipped_log (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hn : ∀ t ∈ Icc a b, 0 ≤ f t) (hk : 0 ≤ m) :
    (∫ t in a..b, peak a (clip f m) t) ≤ ∫ t in a..b,
      (1+f t) * Real.log (1+min (peak a f t) m) := by
  have hc := clip_cont hf m
  have hg (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ clip f m t := le_min (hn t ht) hk
  have hp := peak_cont hc
  have hm := peak_cont hf
  have h₁ (t : ℝ) (ht : t ∈ Icc a b) := (hg t ht).trans (peak_self hc ht)
  have h₂ (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ min (peak a f t) m :=
    le_min ((hn t ht).trans (peak_self hf ht)) hk
  refine (peak_log hab hc hg).trans (intervalIntegral.integral_mono_on hab ?_ ?_ ?_)
  · exact ContinuousOn.intervalIntegrable_of_Icc hab <|
      (continuousOn_const.add hc).mul ((continuousOn_const.add hp).log
        fun t ht => (add_pos_of_pos_of_nonneg zero_lt_one (h₁ t ht)).ne')
  · exact ContinuousOn.intervalIntegrable_of_Icc hab <|
      (continuousOn_const.add hf).mul ((continuousOn_const.add (hm.inf continuousOn_const)).log
        fun t ht => (add_pos_of_pos_of_nonneg zero_lt_one (h₂ t ht)).ne')
  intro t ht
  have hk' : peak a (clip f m) t ≤ peak a f t := by
    obtain ⟨l,hl,he,_⟩ := attain hc ht
    rw [he]
    refine le_trans ?_ (avg_le hf ht hl)
    have h (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : t-l*y ∈ Icc a b :=
      ⟨by linarith [mul_le_of_le_one_right hl.1 hy.2,hl.2],
        (sub_le_self _ (mul_nonneg hl.1 hy.1)).trans ht.2⟩
    exact intervalIntegral.integral_mono_on zero_le_one
      ((hc.comp (f := fun y => t-l*y) (by fun_prop) (fun _ hh => h _ hh)).intervalIntegrable_of_Icc zero_le_one)
      ((hf.comp (f := fun y => t-l*y) (by fun_prop) (fun _ hh => h _ hh)).intervalIntegrable_of_Icc zero_le_one)
      (fun _ _ => min_le_left _ _)
  exact mul_le_mul (add_le_add_right (min_le_left _ _) _)
    (Real.log_le_log (by linarith [h₁ t ht]) (add_le_add_right
      (le_min hk' (peak_le hc ht fun _ _ => min_le_right _ _)) _))
    (Real.log_nonneg (by linarith [h₁ t ht])) (by linarith [hn t ht])

end Past

end TruthMines.Results.VacuumHarmonicContinuation
