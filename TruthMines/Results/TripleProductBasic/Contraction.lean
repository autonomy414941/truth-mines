/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.AbsolutePieces

/-!
# Projection contracts the whole absolute integral on each label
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

variable {v} {f : Section v}

public lemma total_projected_piece (C : StratumValues) (s : Label) (n : ℤ)
    (hn : lower s ≤ n) :
    (∑ x ∈ members s, pieceAbs v (assemble v C) x n) =
    ‖∑ x ∈ members s, piece v (assemble v C) x n‖ := by
  have h₁ : ∑ x ∈ members s, pieceAbs v (assemble v C) x n =
      totalShare v s n * ‖C s n‖ := by
    rw [totalShare,sum_mul]
    apply sum_congr rfl
    intro x hx
    obtain ⟨hi,hx⟩ := mem_members.mp hx
    rw [projected_pieceAbs C hi (by rwa [hx]),hx]
  have h₂ : ∑ x ∈ members s, piece v (assemble v C) x n =
      (totalShare v s n : ℂ) * C s n := by
    rw [totalShare,Complex.ofReal_sum,sum_mul]
    apply sum_congr rfl
    intro x hx
    obtain ⟨hi,hx⟩ := mem_members.mp hx
    rw [projected_piece C hi (by rwa [hx]),hx]
  rw [h₁,h₂,norm_mul,Complex.norm_of_nonneg (total_nonneg _ _ _)]

public lemma abs_by_strata (hf : Admissible f) (s : Label) :
    ∑ x ∈ members s, totalAbs v f x =
      ∑ j ∈ Icc (lower s) (ceilingAt s), ∑ x ∈ members s, pieceAbs v f x j := by
  rw [sum_comm (s := Icc _ _)]
  apply sum_congr rfl
  intro x hx
  rw [absolute_split hf (mem_members.mp hx).1 (ceiling_bound hx),(mem_members.mp hx).2]

public lemma abs_projected (hf : Admissible f) (s : Label) :
    ∑ x ∈ members s, totalAbs v (project v f) x =
      ∑ j ∈ Icc (lower s) (ceilingAt s), ‖∑ x ∈ members s, piece v f x j‖ := by
  rw [project,abs_by_strata (admissible_assemble v _)]
  apply sum_congr rfl
  intro n hn
  exact (total_projected_piece (v := v) (averageOf v f) s n (mem_Icc.mp hn).1).trans
    (congrArg norm (projection_pieces hf s n (mem_Icc.mp hn).1))

public lemma contraction (hf : Admissible f) (s : Label) :
    ∑ x ∈ members s, totalAbs v (project v f) x ≤ ∑ x ∈ members s, totalAbs v f x := by
  rw [abs_projected hf,abs_by_strata hf]
  apply sum_le_sum
  intro j _
  exact (norm_sum_le _ _).trans (sum_le_sum fun x _ => norm_integral_le_integral_norm _)

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
