/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.WindowMass

/-!
# Joint strata visible to the spherical period

The first stratum is an entire ball. Higher strata are annuli.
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

attribute [local instance] probability

variable (x : Base) (w : Angles v) (n : ℤ)

@[expose] public def stratum : Set (Free v) :=
  if n = lower (label x) then window v x w n
  else window v x w n \ window v x w (n-1)

@[expose] public def share : ℝ := (law v x).real (stratum v x 1 n)

public lemma stratum_sub : stratum v x w n ⊆ window v x w n := by
  unfold stratum
  split
  · exact Set.Subset.rfl
  · exact Set.sdiff_subset

public lemma stratum_clopen :
    IsClopen {a : Domain v | a.2 ∈ stratum v x a.1 n} := by
  by_cases h : n = lower (label x)
  · simpa only [stratum,ite_eq_left h] using chart_clopen v x n
  · simp only [stratum,ite_eq_right h]
    exact (chart_clopen v x n).inter (chart_clopen v x (n-1)).compl

public lemma stratum_measurable : MeasurableSet (stratum v x w n) :=
  ((stratum_clopen v x n).preimage (continuous_const.prodMk continuous_id)).isClosed.measurableSet

public lemma share_nonneg : 0 ≤ share v x n := ENNReal.toReal_nonneg

public lemma share_upper (hn : upperBound x < n) (hi : x.integral) : share v x n = 0 := by
  have hl := lower_le hi
  have hz : Disjoint (stratum v x 1 n) (rectangle v x.b) := by
    rw [Set.disjoint_left,stratum,ite_eq_right (show n ≠ lower (label x) by omega)]
    exact fun _ h h' => h.2 (window_max v x 1 (n := n-1) (by omega) h')
  rw [share,Measure.real,law,Measure.smul_apply,Measure.restrict_apply (stratum_measurable v _ _ _),
    Set.disjoint_iff_inter_eq_empty.mp hz,measure_empty,smul_zero,ENNReal.toReal_zero]

public lemma share_lower (hn : n ≤ upperBound x) :
    fieldSize v ^ (n-upperBound x) ≤ 2 * share v x n := by
  unfold share stratum
  split
  · rw [window_mass v x hn]
    exact le_mul_of_one_le_left (zpow_pos (field_pos v) _).le (by norm_num)
  · rw [measureReal_sdiff (window_mono v x 1 (show n-1 ≤ n by omega))
      (window_clopen v _ _ _).isClosed.measurableSet,window_mass v x hn,
      window_mass v x (show n-1 ≤ upperBound x by omega)]
    have he : fieldSize v ^ (n-upperBound x) =
        fieldSize v ^ (n-1-upperBound x) * fieldSize v := by
      rw [← zpow_add_one₀ (field_pos v).ne',show n-1-upperBound x+1 = n-upperBound x by omega]
    linarith [mul_le_mul_of_nonneg_left (field_two v)
      (zpow_pos (field_pos v) (n-1-upperBound x)).le]

public lemma share_pos (hn : n ≤ upperBound x) : 0 < share v x n := by
  have := share_lower v x n hn
  linarith [zpow_pos (field_pos v) (n-upperBound x)]

public lemma stratum_unique {e : ℤ} {c : Free v}
    (hn : lower (label x) ≤ n) (he : lower (label x) ≤ e)
    (h : c ∈ stratum v x w n) (h' : c ∈ stratum v x w e) : n = e := by
  rcases lt_trichotomy n e with hl|hl|hl
  · rw [stratum,ite_eq_right (show e ≠ lower (label x) by omega)] at h'
    exact (h'.2 (window_mono v x w (show n ≤ e-1 by omega) (stratum_sub v x w n h))).elim
  · exact hl
  · rw [stratum,ite_eq_right (show n ≠ lower (label x) by omega)] at h
    exact (h.2 (window_mono v x w (show e ≤ n-1 by omega) (stratum_sub v x w e h'))).elim

public lemma stratum_exists (hi : x.integral) {c : Free v} (hc : c ∈ rectangle v x.b) :
    ∃ e ∈ Icc (lower (label x)) (upperBound x), c ∈ stratum v x w e := by
  let S := (Icc (lower (label x)) (upperBound x)).filter fun e => c ∈ window v x w e
  have hr : S.Nonempty :=
    ⟨upperBound x,mem_filter.mpr ⟨mem_Icc.mpr ⟨lower_le hi,le_rfl⟩,window_max v x w le_rfl hc⟩⟩
  obtain ⟨ha,hb⟩ := mem_filter.mp (S.min'_mem hr)
  refine ⟨_,ha,?_⟩
  rw [stratum]
  split
  · exact hb
  · refine ⟨hb,fun hh => ?_⟩
    rw [mem_Icc] at ha
    have := S.min'_le (S.min' hr - 1) (mem_filter.mpr ⟨mem_Icc.mpr (by omega),hh⟩)
    omega

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
