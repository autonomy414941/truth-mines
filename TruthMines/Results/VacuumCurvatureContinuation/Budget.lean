module

public import TruthMines.Results.VacuumCurvatureContinuation.Statement
public import TruthMines.Results.VacuumCumulativeContinuation.IntervalComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Finite first integrals up to an open endpoint -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.Results.VacuumCumulativeContinuation

namespace Time

abbrev span (R : ℝ) := Ico (-R) (0:ℝ)

def total (R : ℝ) (f : ℝ → ℝ) (t : ℝ) := ∫ s in (-R)..t, f s

structure Budget (R : ℝ) (f : ℝ → ℝ) : Prop where
  positive : 0 < R
  smooth : ContinuousOn f (span R)
  sign : ∀ t ∈ span R, 0 ≤ f t
  finite : ∃ B : ℝ, ∀ t ∈ span R, total R f t ≤ B

variable {R r t u : ℝ} {f g : ℝ → ℝ}

theorem earlier (ht : t ∈ span R) : Icc (-R) t ⊆ span R :=
  fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩

theorem restrict (hr : r ≤ R) : span r ⊆ span R :=
  Ico_subset_Ico_left (neg_le_neg hr)

theorem initial (hR : 0 < R) : -R ∈ span R := ⟨le_rfl,neg_neg_of_pos hR⟩

theorem local_int (hf : ContinuousOn f (span R)) (ht : t ∈ span R) :
    IntervalIntegrable f volume (-R) t :=
  (hf.mono (earlier ht)).intervalIntegrable_of_Icc ht.1

theorem total_nn (hf : ∀ t ∈ span R, 0 ≤ f t) (ht : t ∈ span R) :
    0 ≤ total R f t :=
  intervalIntegral.integral_nonneg ht.1 fun _ h => hf _ (earlier ht h)

theorem total_cont (hf : ContinuousOn f (span R)) : ContinuousOn (total R f) (span R) := by
  intro t ht
  obtain ⟨b,htb,hb⟩ := exists_between ht.2
  have hb' : b ∈ span R := ⟨ht.1.trans htb.le,hb⟩
  have hh := primitive_cont hb'.1 (hf.mono (earlier hb'))
  refine (hh t ⟨ht.1,htb.le⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds htb)] with s hs hs'
  exact ⟨hs.1,le_of_lt hs'⟩

theorem split (hf : ContinuousOn f (span R)) (hu : u ∈ span R) (hut : u ≤ t)
    (ht : t ∈ span R) : total R f t = total R f u + ∫ s in u..t, f s := by
  have hh : Icc u t ⊆ span R := (Icc_subset_Icc_left hu.1).trans (earlier ht)
  exact (intervalIntegral.integral_add_adjacent_intervals (local_int hf hu)
    ((hf.mono hh).intervalIntegrable_of_Icc hut)).symm

theorem Budget.small (h : Budget R f) {ε : ℝ} (he : 0 < ε) :
    ∃ u ∈ span R, ∀ t ∈ span R, u ≤ t → (∫ s in u..t, f s) < ε := by
  let S := total R f '' span R
  obtain ⟨C,hC⟩ := h.finite
  have hn : S.Nonempty := ⟨_,_,initial h.positive,rfl⟩
  have hb : BddAbove S := ⟨C, by rintro _ ⟨t,ht,rfl⟩; exact hC t ht⟩
  obtain ⟨_,⟨u,hu,rfl⟩,hlo⟩ := exists_lt_of_lt_csSup hn (sub_lt_self (sSup S) he)
  refine ⟨u,hu,fun t ht hut => ?_⟩
  have hi : total R f t ≤ sSup S := le_csSup hb ⟨t,ht,rfl⟩
  rw [split h.smooth hu hut ht] at hi
  linarith

theorem Budget.cut (h : Budget R f) (hr : 0 < r) (hrR : r ≤ R) : Budget r f := by
  have he := restrict hrR
  refine ⟨hr,h.smooth.mono he,fun _ ht => h.sign _ (he ht),?_⟩
  obtain ⟨C,hC⟩ := h.finite
  refine ⟨C,fun t ht => ?_⟩
  have hu := he (initial hr)
  have hh := hC _ (he ht)
  rw [split h.smooth hu ht.1 (he ht)] at hh
  exact (le_add_of_nonneg_left (total_nn h.sign hu)).trans hh

end Time

end TruthMines.Results.VacuumCurvatureContinuation
