/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.FrequencyFibers

/-!
# Summability and reindexing on active frequency packets
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

namespace Canonical

public abbrev Indices := Base × ℤ

variable {E : Type} [AddCommMonoid E] [TopologicalSpace E]

public lemma finite_packet (F : Indices → E) (hf : ∀ j, ¬ active j → F j = 0) (s : Label) (n : ℤ) :
    (∑' j : ↥(tag ⁻¹' {(s,n)}), F j.val) =
    if lower s ≤ n then ∑ j ∈ packet s n, F j else 0 := by
  rw [_root_.tsum_subtype]
  split
  next hn =>
    rw [tsum_eq_sum (s := packet s n)]
    · exact sum_congr rfl fun j hj => Set.indicator_of_mem
        (show j ∈ tag ⁻¹' {(s,n)} from ((mem_packet hn).mp hj).2) _
    · intro j hj
      by_cases ht : j ∈ tag ⁻¹' {(s,n)}
      · rw [Set.indicator_of_mem ht]
        exact hf j fun ha => hj ((mem_packet hn).mpr ⟨ha,ht⟩)
      · exact Set.indicator_of_notMem ht _
  next hn =>
    refine Eq.trans (tsum_congr ?_) tsum_zero
    intro j
    by_cases ht : j ∈ tag ⁻¹' {(s,n)}
    · rw [Set.indicator_of_mem ht]
      apply hf
      intro ha
      have hm := active_lower ha
      change tag j = (s,n) at ht
      rw [ht] at hm
      exact hn hm
    · exact Set.indicator_of_notMem ht _

public lemma transfer_summable {F G : Indices → ℝ}
    (hp : ∀ j, 0 ≤ F j) (hq : ∀ j, 0 ≤ G j)
    (hf : ∀ j, ¬ active j → F j = 0) (hg : ∀ j, ¬ active j → G j = 0)
    (hs : Summable G)
    (hd : ∀ s n, lower s ≤ n → ∑ j ∈ packet s n, F j ≤ ∑ j ∈ packet s n, G j) :
    Summable F := by
  have he : (∑' j, ENNReal.ofReal (F j)) ≤ ∑' j, ENNReal.ofReal (G j) := by
    rw [← ENNReal.tsum_fiberwise _ tag,← ENNReal.tsum_fiberwise (fun j => ENNReal.ofReal (G j)) tag]
    apply ENNReal.tsum_le_tsum
    rintro ⟨s,n⟩
    rw [finite_packet (fun j => ENNReal.ofReal (F j)) (fun j h => by rw [hf j h,ENNReal.ofReal_zero]),
      finite_packet (fun j => ENNReal.ofReal (G j)) (fun j h => by rw [hg j h,ENNReal.ofReal_zero])]
    split
    next hn =>
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hp j),
        ← ENNReal.ofReal_sum_of_nonneg (fun j _ => hq j)]
      exact ENNReal.ofReal_le_ofReal (hd s n hn)
    next => exact le_rfl
  have ht := ENNReal.summable_toReal ((he.trans_lt hs.tsum_ofReal_lt_top).ne)
  exact ht.congr fun j => ENNReal.toReal_ofReal (hp j)

public lemma transfer_sum {F G : Indices → ℂ} {a : ℂ}
    (hf : ∀ j, ¬ active j → F j = 0) (hg : ∀ j, ¬ active j → G j = 0)
    (hs : Summable F) (ht : HasSum G a)
    (hd : ∀ s n, lower s ≤ n → ∑ j ∈ packet s n, F j = ∑ j ∈ packet s n, G j) :
    HasSum F a := by
  apply hs.hasSum_iff.mpr
  apply (hs.hasSum.tsum_fiberwise tag).unique
  apply (ht.tsum_fiberwise tag).congr_fun
  rintro ⟨s,n⟩
  rw [finite_packet F hf,finite_packet G hg]
  split
  · exact hd s n ‹_›
  · rfl

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
