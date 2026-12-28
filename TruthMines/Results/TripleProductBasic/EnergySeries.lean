/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.CountLevels

/-!
# Summability and the lower bound for the squared norm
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

@[expose] public def series (n : ℕ) : ℝ :=
  (profileConstant ^ 2 * 960 ^ 107) * ((n + 1 : ℝ) ^ 107 * (v.asIdeal.absNorm : ℝ)⁻¹ ^ n)

public lemma packet_series (n : ℕ) : packetCost v n = ENNReal.ofReal (series v n) := by
  have he : series v n =
      (↑(lengthBound n ^ 12 : ℕ) : ℝ) * ((↑(lengthBound n ^ 3 : ℕ) : ℝ) *
        (factor n ^ 2 * (v.asIdeal.absNorm : ℝ) ^ (-(n : ℤ)))) := by
    rw [series,zpow_neg,zpow_natCast,inv_pow,factor,length_eq]
    push_cast
    generalize (n : ℝ) + 1 = u
    ring
  rw [he,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,
    packetCost,cellCost,unitCost,Q,nsmul_eq_mul,nsmul_eq_mul]

private lemma shifted_series (k : ℕ) (C : ℝ) {q : ℝ} (h : 1 < q) :
    Summable (fun n : ℕ => C * ((n + 1 : ℝ) ^ k * q⁻¹ ^ n)) := by
  have hq := zero_lt_one.trans h
  have hh : ‖q⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (inv_pos.mpr hq).le]
    exact inv_lt_one_of_one_lt₀ h
  have he : (fun n : ℕ => C * ((n + 1 : ℝ) ^ k * q⁻¹ ^ n)) =
      (fun n : ℕ => C * (((↑(n+1 : ℕ) : ℝ) ^ k * q⁻¹ ^ (n+1)) * q)) := by
    funext n
    simp only [Nat.cast_add,Nat.cast_one,pow_succ,mul_assoc,inv_mul_cancel₀ hq.ne',mul_one]
  rw [he]
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ k * q⁻¹ ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one k hh
  exact (((summable_nat_add_iff 1).mpr hs).mul_right q).mul_left C

public lemma series_summable : Summable (series v) :=
  shifted_series 107 (profileConstant ^ 2 * 960 ^ 107) (residue_gt v)

variable {v} {b : Physical v} {F : Bundle v} {χ : Scale v} {f : Section v}
  (hb : Extends F b) (hf : Lifts (opposite v χ) f F)
  (hs : smooth v f) (hu : supported v f) (ht : standard v f)

include hb hf hs hu ht

public lemma generator_finite (hd : decay v f) : squareNorm v (generator v b) < ⊤ := by
  rw [generator_norm hb hf hs]
  refine (total_le hu ht hd).trans_lt ?_
  simp_rw [packet_series]
  exact (series_summable v).tsum_ofReal_lt_top

public lemma generator_positive : 1 ≤ squareNorm v (generator v b) := by
  rw [generator_norm hb hf hs,← origin_mass hu ht]
  exact ENNReal.le_tsum origin

end Fourier

end TruthMines.Results.TripleProductBasic
