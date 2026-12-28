module

public import TruthMines.Results.VacuumHarmonicContinuation.PastLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cap costs an arbitrarily small multiple of its logarithm -/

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

/-- A nonnegative loss rate with finite first integral on an open time interval. -/
structure Rate (a : ℝ) (f : ℝ → ℝ) : Prop where
  start : a < 0
  cont : ContinuousOn f (Ico a 0)
  nn : ∀ s ∈ Ico a 0, 0 ≤ f s
  cost : ∃ C : ℝ, ∀ t ∈ Ico a 0, (∫ u in a..t, f u) ≤ C

variable {a b t l m : ℝ} {f : ℝ → ℝ}

lemma start_sub (ht : t ∈ Ico a 0) : Icc a t ⊆ Ico a 0 :=
  fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩

theorem Rate.late (h : Rate a f) {δ : ℝ} (hd : 0 < δ) :
    ∃ u ∈ Ico a 0, ∀ t ∈ Ico a 0, u ≤ t → (∫ s in u..t, 1+f s) ≤ δ := by
  let G (t : ℝ) := ∫ s in a..t, 1 + f s
  let L := G '' Ico a 0
  have hn : L.Nonempty := ⟨_,_,⟨le_rfl,h.start⟩,rfl⟩
  obtain ⟨C,hC⟩ := h.cost
  have hb : BddAbove L := by
    refine ⟨C-a,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    unfold G
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((h.cont.mono (start_sub ht)).intervalIntegrable_of_Icc ht.1),
      intervalIntegral.integral_const,smul_eq_mul]
    linarith [ht.2,hC t ht]
  obtain ⟨_,⟨u,hu,rfl⟩,hu'⟩ := exists_lt_of_lt_csSup hn (sub_lt_self (sSup L) hd)
  refine ⟨u,hu,fun t ht hut => ?_⟩
  have h' : G t ≤ sSup L := le_csSup hb ⟨_,ht,rfl⟩
  have hc : ContinuousOn (fun x => 1+f x) (Icc a t) := continuousOn_const.add (h.cont.mono (start_sub ht))
  have hs : G u + (∫ s in u..t, 1+f s) = G t :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hc.mono (Icc_subset_Icc_right hut)).intervalIntegrable_of_Icc hu.1)
      ((hc.mono (Icc_subset_Icc_left hu.1)).intervalIntegrable_of_Icc hut)
  linarith

theorem Rate.log_bound (h : Rate a f) {δ : ℝ} (hd : 0 < δ) :
    ∃ u ∈ Ico a 0, ∃ C : ℝ, ∀ t ∈ Ico a 0, u ≤ t → ∀ m : ℝ, 0 ≤ m →
      (∫ s in a..t, peak a (clip f m) s) ≤ C + δ * Real.log (1+m) := by
  obtain ⟨u,hu,hl⟩ := h.late hd
  let p := peak a f
  let F (s : ℝ) := (1+f s)*Real.log (1+p s)
  refine ⟨u,hu,(∫ s in a..u, F s),?_⟩
  intro t ht hut m hm
  have hf := h.cont.mono (start_sub ht)
  have hn (s : ℝ) (hs : s ∈ Icc a t) := h.nn s (start_sub ht hs)
  have hp : ContinuousOn p (Icc a t) := peak_cont hf
  have hn' (s : ℝ) (hs : s ∈ Icc a t) : 0 ≤ p s := (hn s hs).trans (peak_self hf hs)
  let g (s : ℝ) := (1+f s)*Real.log (1+min (p s) m)
  have gg : ContinuousOn g (Icc a t) :=
    (continuousOn_const.add hf).mul ((continuousOn_const.add (hp.inf continuousOn_const)).log
      fun s hs => (add_pos_of_pos_of_nonneg zero_lt_one (le_min (hn' _ hs) hm)).ne')
  have ff : ContinuousOn F (Icc a t) :=
    (continuousOn_const.add hf).mul ((continuousOn_const.add hp).log
      fun s hs => (add_pos_of_pos_of_nonneg zero_lt_one (hn' _ hs)).ne')
  have h₀ : Icc a u ⊆ Icc a t := Icc_subset_Icc_right hut
  have h₁ : Icc u t ⊆ Icc a t := Icc_subset_Icc_left hu.1
  have hi := (gg.mono h₀).intervalIntegrable_of_Icc (μ := volume) hu.1
  have hj := (gg.mono h₁).intervalIntegrable_of_Icc (μ := volume) hut
  refine (clipped_log ht.1 hf hn hm).trans ?_
  change (∫ s in a..t, g s) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj]
  apply add_le_add
  · refine intervalIntegral.integral_mono_on hu.1 hi ((ff.mono h₀).intervalIntegrable_of_Icc hu.1)
      (fun s hs => mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) ?_)
    · exact add_pos_of_pos_of_nonneg zero_lt_one (le_min (hn' s (h₀ hs)) hm)
    · exact add_le_add_right (min_le_left _ _) _
    exact add_nonneg zero_le_one (hn s (h₀ hs))
  have hh : ContinuousOn (fun s => (1+f s)*Real.log (1+m)) (Icc u t) :=
    (continuousOn_const.add (hf.mono h₁)).mul continuousOn_const
  refine le_trans (intervalIntegral.integral_mono_on hut hj (hh.intervalIntegrable_of_Icc hut)
    (fun s hs => mul_le_mul_of_nonneg_left
      (Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (le_min (hn' s (h₁ hs)) hm))
        (add_le_add_right (min_le_right _ _) _)) (add_nonneg zero_le_one (hn s (h₁ hs))))) ?_
  rw [intervalIntegral.integral_mul_const]
  exact mul_le_mul_of_nonneg_right (hl t ht hut) (Real.log_nonneg (by linarith))

end Past

end TruthMines.Results.VacuumHarmonicContinuation
