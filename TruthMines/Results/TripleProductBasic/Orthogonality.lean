/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.BoxEnergy

/-!
# Orthogonal projection onto the sections constant on joint strata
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

variable {v} {f g : Section v} (C : StratumValues)

public lemma pair_value {x : Base} (hi : x.integral) {N : ℤ} (hn : upperBound x ≤ N)
    {c : Free v} (hc : c ∈ rectangle v x.b) (z : ℂ) :
    inner ℝ (density v (assemble v C) x c) z =
      ∑ e ∈ Icc (lower (label x)) N,
        (stratum v x 1 e).indicator (fun _ => inner ℝ (C (label x) e) z) c := by
  obtain ⟨e,he,ha⟩ := stratum_exists v x 1 hi hc
  obtain ⟨hl,hu⟩ := mem_Icc.mp he
  rw [assembled_density C hi hc hl ha,
    sum_eq_single_of_mem e (mem_Icc.mpr ⟨hl,hu.trans hn⟩),Set.indicator_of_mem ha]
  intro j hj hje
  exact Set.indicator_of_notMem (fun h => hje
    (stratum_unique v x 1 j (mem_Icc.mp hj).1 hl h ha)) _

public lemma pair_pieces {s : Label} {x : Base} (hx : x ∈ members s) (hf : Admissible f) :
    pairing v (assemble v C) f x =
      ∑ n ∈ Icc (lower s) (ceilingAt s), inner ℝ (C s n) (piece v f x n) := by
  obtain ⟨hi,rfl⟩ := mem_members.mp hx
  let H := fun n : ℤ => (stratum v x 1 n).indicator
    (fun c => inner ℝ (C (label x) n) (density v f x c))
  have ht (n : ℤ) : Integrable (H n) (law v x) :=
    (on_law x (continuous_const.inner (density_continuous x hf.regular))).indicator
      (stratum_measurable v x 1 n)
  unfold pairing
  calc
    _ = ∫ c, ∑ n ∈ Icc (lower (label x)) (ceilingAt (label x)), H n c ∂law v x := by
      apply integral_congr_ae
      exact (box_ae v x).mono fun c hc => pair_value C hi (ceiling_bound hx) hc _
    _ = _ := by
      rw [integral_finsetSum _ (fun n _ => ht n)]
      apply sum_congr rfl
      intro n _
      unfold H piece
      rw [integral_indicator (stratum_measurable v _ _ _)]
      exact integral_inner (density_integrable x hf.support hf.regular).restrict _

public lemma piece_sub (hf : Admissible f) (hg : Admissible g) (x : Base) (n : ℤ) :
    piece v (f-g) x n = piece v f x n - piece v g x n := by
  simp only [piece,density_sub]
  exact integral_sub (density_integrable x hf.support hf.regular).restrict
    (density_integrable x hg.support hg.regular).restrict

public lemma cross_zero (hf : Admissible f)
    (he : agreeAt (piece v f) (piece v (assemble v C))) (s : Label) :
    (∑ x ∈ members s, pairing v (assemble v C) (f-assemble v C) x) = 0 := by
  have hg := admissible_assemble v C
  rw [sum_congr rfl (fun x hx => pair_pieces C hx (difference hf hg)),sum_comm]
  apply sum_eq_zero
  intro n hn
  simp only [← inner_sum,piece_sub hf hg,sum_sub_distrib,he s n (mem_Icc.mp hn).1,
    sub_self,inner_zero_right]

public theorem finite_pythagoras (hf : Admissible f)
    (he : agreeAt (piece v f) (piece v (assemble v C))) (s : Label) :
    (∑ x ∈ members s, squared v f x) =
      (∑ x ∈ members s, squared v (assemble v C) x) +
      ∑ x ∈ members s, squared v (f-assemble v C) x := by
  simp only [square_split _ hf (admissible_assemble v C),sum_add_distrib,← mul_sum,
    cross_zero C hf he,mul_zero,add_zero]

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
