/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.RadialSymmetry

/-!
# Simultaneous averaging across all frames with the same label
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

@[expose] public def totalShare (s : Label) (n : ℤ) : ℝ :=
  ∑ x ∈ members s, share v x n

@[expose] public def averageOf (f : Section v) : StratumValues := fun s n =>
  (∑ x ∈ members s, piece v f x n) / totalShare v s n

@[expose] public def project (f : Section v) : Section v :=
  assemble v (averageOf v f)

variable {v} {f g : Section v} {s : Label} {n : ℤ}

public lemma share_le {x : Base} (h : x ∈ members s) (n : ℤ) :
    share v x n ≤ totalShare v s n :=
  single_le_sum (f := fun y => share v y n) (fun y _ => share_nonneg v y n) h

public lemma total_nonneg (v : FinPlace K) (s : Label) (n : ℤ) :
    0 ≤ totalShare v s n :=
  sum_nonneg fun x _ => share_nonneg v x n

public lemma vanish_of_empty (hf : Admissible f)
    (hz : totalShare v s n = 0) (x : Base) (hx : x ∈ members s) : piece v f x n = 0 := by
  have hn : upperBound x < n := by
    by_contra! hh
    exact (lt_of_lt_of_le (share_pos v x n hh) (share_le hx n)).ne hz.symm
  exact piece_vanish x n (mem_members.mp hx).1 hn hf.support hf.regular

public lemma projected_piece (C : StratumValues) {x : Base} (hi : x.integral)
    (hn : lower (label x) ≤ n) :
    piece v (assemble v C) x n = (share v x n : ℂ) * C (label x) n := by
  rw [piece,share,← Complex.real_smul,← setIntegral_const]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := law v x) (stratum_measurable v x 1 n),
    ae_restrict_of_ae (box_ae v x)] with c hc hb
  exact assembled_density C hi hb hn hc

public lemma projection_pieces (hf : Admissible f) :
    agreeAt (piece v (project v f)) (piece v f) := by
  intro s n hn
  calc
    _ = ∑ x ∈ members s, (share v x n : ℂ) * averageOf v f s n := by
      apply sum_congr rfl
      intro x hx
      obtain ⟨hi,hx⟩ := mem_members.mp hx
      rw [project,projected_piece _ hi (by rwa [hx]),hx]
    _ = _ := by
      rw [← sum_mul,← Complex.ofReal_sum,averageOf]
      by_cases hz : totalShare v s n = 0
      · rw [sum_eq_zero (vanish_of_empty hf hz),zero_div,mul_zero]
      · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hz)

public lemma projection_observations (hf : Admissible f) (ξ : Scale v) :
    agreeAt (observation v ξ (project v f)) (observation v ξ f) :=
  (observation_iff (admissible_assemble v _) hf ξ).mpr (projection_pieces hf)

public lemma projection_equal (he : agreeAt (piece v f) (piece v g)) :
    project v f = project v g := by
  have ha (s : Label) (n : ℤ) (h : lower s ≤ n) :
      averageOf v f s n = averageOf v g s n := by
    rw [averageOf,averageOf,he _ _ h]
  funext x w y d
  simp only [project,assemble,Set.indicator_apply]
  split_ifs <;> try rfl
  apply sum_congr rfl
  intro n hn
  rw [ha _ _ (mem_Icc.mp hn).1]

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
