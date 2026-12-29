module

public import TruthMines.Results.VacuumHarmonicContinuation.PastCost
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integral comparison of scalar increments and square norms -/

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

variable {a b s t : ℝ} {f g : ℝ → ℝ}

theorem gain (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ u ∈ Ioo a b, ∃ v, HasDerivAt f v u ∧ g u ≤ v) :
    (∫ u in a..b, g u) ≤ f b - f a := by
  let G (t : ℝ) := ∫ s in a..t, g s
  have hc : ContinuousOn G (Icc a b) := by
    simpa only [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval
      (f := g) (a := a) (b := b) (μ := volume) (by rw [uIcc_of_le hab]; exact hg.integrableOn_Icc)
  have hh : MonotoneOn (fun t => f t - G t) (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => deriv f t - g t)
      (convex_Icc a b) (hf.sub hc)
    · rw [interior_Icc]
      intro t ht
      obtain ⟨v,hv,_⟩ := hd t ht
      have hi := (hg.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc
        (μ := volume) ht.1.le
      have hd' : HasDerivAt G (g t) t := intervalIntegral.integral_hasDerivAt_right hi
        ((hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
        (hg.continuousAt (Icc_mem_nhds ht.1 ht.2))
      rw [hv.deriv]
      exact (hv.sub hd').hasDerivWithinAt
    rw [interior_Icc]
    intro t ht
    obtain ⟨v,hv,he⟩ := hd t ht
    rw [hv.deriv]
    exact sub_nonneg.mpr he
  have he := hh (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  simp only [G,intervalIntegral.integral_same] at he
  linarith only [he]

theorem segment_bound (hg : ContinuousOn g (Icc a b)) (hn : ∀ u ∈ Icc a b, 0 ≤ g u)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    (∫ u in s..t, g u) ≤ ∫ u in a..b, g u :=
  intervalIntegral.integral_mono_interval hs.1 hst ht.2
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hu => hn _ (Ioc_subset_Icc_self hu))
    (hg.intervalIntegrable_of_Icc (hs.1.trans hs.2))

theorem swing (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hn : ∀ u ∈ Icc a b, 0 ≤ g u)
    (hd : ∀ u ∈ Ioo a b, ∃ v, HasDerivAt f v u ∧ |v| ≤ g u)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    f t - f s ≤ ∫ u in a..b, g u := by
  rcases le_total s t with h|h
  · have he := Icc_subset_Icc hs.1 ht.2
    have hd' : ∀ u ∈ Ioo s t, ∃ v, HasDerivAt (fun s => -f s) v u ∧ -g u ≤ v := by
      intro u hu
      obtain ⟨v,hv,hx⟩ := hd u (Ioo_subset_Ioo hs.1 ht.2 hu)
      exact ⟨-v,hv.neg,neg_le_neg ((le_abs_self v).trans hx)⟩
    have hh := gain h (hf.neg.mono he) (hg.neg.mono he) hd'
    simp only [Pi.neg_apply,intervalIntegral.integral_neg] at hh
    exact le_trans (by linarith only [hh] : f t - f s ≤ ∫ u in s..t, g u)
      (segment_bound hg hn hs ht h)
  have he := Icc_subset_Icc ht.1 hs.2
  have hd' : ∀ u ∈ Ioo t s, ∃ v, HasDerivAt f v u ∧ -g u ≤ v := by
    intro u hu
    obtain ⟨v,hv,hx⟩ := hd u (Ioo_subset_Ioo ht.1 hs.2 hu)
    exact ⟨v,hv,(abs_le.mp hx).1⟩
  have hh := gain h (hf.mono he) (hg.neg.mono he) hd'
  simp only [Pi.neg_apply,intervalIntegral.integral_neg] at hh
  exact le_trans (by linarith only [hh] : f t - f s ≤ ∫ u in t..s, g u)
    (segment_bound hg hn ht hs h)

theorem norm_swing (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hp : ∀ u ∈ Icc a b, 0 ≤ f u) (hn : ∀ u ∈ Icc a b, 0 ≤ g u)
    (hd : ∀ u ∈ Ioo a b, ∃ v, HasDerivAt (fun x => f x ^ 2) v u ∧ |v| ≤ f u * g u)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    f t - f s ≤ ∫ u in a..b, g u := by
  obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨s,hs⟩ hf
  have he := swing (hf.pow 2) (continuousOn_const.mul hg)
    (fun u hu => mul_nonneg (hp _ hm) (hn u hu)) (fun u hu => by
      obtain ⟨v,hv,hx⟩ := hd u hu
      have hh := Ioo_subset_Icc_self hu
      exact ⟨v,hv,hx.trans (mul_le_mul_of_nonneg_right (hmax hh) (hn u hh))⟩) hs hm
  simp only [Pi.pow_apply,Pi.mul_apply,intervalIntegral.integral_const_mul] at he
  have hh : f t ≤ f m := hmax ht
  have hv : f s ≤ f m := hmax hs
  rcases eq_or_lt_of_le (hp m hm) with h|h
  · exact le_trans (by linarith only [hh,h,hp s hs] : f t - f s ≤ 0)
      (intervalIntegral.integral_nonneg (hs.1.trans hs.2) hn)
  apply le_of_mul_le_mul_left _ h
  nlinarith only [he,mul_le_mul_of_nonneg_left hh h.le,mul_le_mul_of_nonneg_left hv (hp s hs)]

end Past

end TruthMines.Results.VacuumHarmonicContinuation
