/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Projection
public import TruthMines.Results.TripleProductBasic.FrequencyFibers

/-!
# Disintegration of the absolute integral into joint strata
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

@[expose] public def totalAbs (f : Section v) (x : Base) :=
  ∫ c, ‖density v f x c‖ ∂law v x

@[expose] public def pieceAbs (f : Section v) (x : Base) (n : ℤ) :=
  ∫ c in stratum v x 1 n, ‖density v f x c‖ ∂law v x

variable {v} {f : Section v} {x : Base} {s : Label} {n : ℤ}

public lemma totalAbs_eq (hf : Admissible f) (x : Base) :
    totalAbs v f x = ‖coefficient v x‖ * fiberNorm v f x := by
  have he : (∫ c in rectangle v x.b, ‖density v f x c‖ ∂freeMeasure v) =
      ∫ c, ‖density v f x c‖ ∂freeMeasure v := by
    rw [← integral_indicator (rectangle_measurable v _)]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun c => ?_
    by_cases h : c ∈ rectangle v x.b
    · exact Set.indicator_of_mem h _
    · have hz : density v f x c = 0 :=
        (congrFun (density_box x hf.support).symm c).trans (Set.indicator_of_notMem h _)
      simp only [Set.indicator_of_notMem h,hz,norm_zero]
  rw [totalAbs,law,integral_smul_measure,smul_eq_mul,he,coefficient,norm_mul,Q_norm,
    fiber_free x hf.support hf.regular hf.radial,mul_assoc]
  simp only [density,norm_mul,integral_const_mul]

public lemma absolute_split (hf : Admissible f) (hi : x.integral)
    {N : ℤ} (hn : upperBound x ≤ N) :
    totalAbs v f x = ∑ j ∈ Icc (lower (label x)) N, pieceAbs v f x j := by
  let F (j : ℤ) := (stratum v x 1 j).indicator (fun c => ‖density v f x c‖)
  have ht (j) : Integrable (F j) (law v x) :=
    (density_integrable x hf.support hf.regular).norm.indicator (stratum_measurable v _ _ _)
  calc
    _ = ∫ c, ∑ j ∈ Icc (lower (label x)) N, F j c ∂law v x := by
      apply integral_congr_ae
      filter_upwards [box_ae v x] with c hc
      obtain ⟨e,he,ha⟩ := stratum_exists v x 1 hi hc
      obtain ⟨hl,hu⟩ := mem_Icc.mp he
      rw [sum_eq_single_of_mem e (mem_Icc.mpr ⟨hl,hu.trans hn⟩)]
      · exact (Set.indicator_of_mem ha (fun c => ‖density v f x c‖)).symm
      · intro j hj hje
        exact Set.indicator_of_notMem (fun h => hje
          (stratum_unique v x 1 j (mem_Icc.mp hj).1 hl h ha)) _
    _ = _ := by
      rw [integral_finsetSum _ (fun j _ => ht j)]
      exact sum_congr rfl fun j _ => integral_indicator (stratum_measurable v _ _ _)

public lemma projected_pieceAbs (C : StratumValues) (hi : x.integral)
    (hn : lower (label x) ≤ n) :
    pieceAbs v (assemble v C) x n = share v x n * ‖C (label x) n‖ := by
  rw [pieceAbs,share,← smul_eq_mul,← setIntegral_const]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := law v x) (stratum_measurable v x 1 n),
    ae_restrict_of_ae (box_ae v x)] with c hc hb
  exact congrArg norm (assembled_density C hi hb hn hc)

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
