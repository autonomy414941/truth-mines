/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.GroupValue
import Mathlib.Tactic.FinCases

/-!
# The split direction fixes the physical point

Scaling the last row of every short block contributes twice at
each tip. The extra scalar absorbs exactly that power.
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

variable (l : ℤ)

private lemma embedded_axis :
    embedding v (iwasawaDiagonal v (d2 l)) = iwasawaDiagonal v (d3 l) := by
  let m : Level := ⟨0,fun _ => d2 l,0⟩
  have h : (embedding v (iwasawaDiagonal v (d2 l)))⁻¹ = Gn.diag (m.inverseAxes 0 v) :=
    m.embedding_diag 0
  apply inv_injective
  rw [h,iwasawaDiagonal,← map_inv]
  congr 1
  funext i
  fin_cases i <;> simp [m,Level.inverseAxes,Level.P,Level.R,d2,d3]

private lemma tip_scaled (g : Gamma v) (a : Corner) (i : B) :
    (∏ j, ((dilation v l * g).2.1 j).val (tip i j) (a j)) =
      power v (2*l) * ∏ j, (g.2.1 j).val (tip i j) (a j) := by
  have h (j : B) :
      ((dilation v l * g).2.1 j).val (tip i j) (a j) =
        power v (d2 l (tip i j)) * (g.2.1 j).val (tip i j) (a j) :=
    Matrix.diagonal_mul _ _ _ _
  simp_rw [h]
  rw [prod_mul_distrib,Fin.prod_univ_three,← power_add,← power_add]
  have he : d2 l (tip i 0) + d2 l (tip i 1) + d2 l (tip i 2) = 2*l := by
    fin_cases i <;> simp [tip,d2,two_mul]
  rw [he]

public lemma base_dilation (g : Gamma v) :
    basePoint v (dilation v l * g) = basePoint v g := by
  apply Prod.ext
  · funext i j
    change ((iwasawaDiagonal v (d2 l) * g.2.1 i)⁻¹).val j 0 = ((g.2.1 i)⁻¹).val j 0
    rw [mul_inv_rev,iwasawaDiagonal,← map_inv,Units.val_mul,Gn.val_diag,Matrix.mul_diagonal]
    simp [d2]
  · funext a
    change power v (-(2*l + g.2.2.toAdd)) *
      (∑ i, ∏ j, ((dilation v l * g).2.1 j).val (tip i j) (a j)) = _
    simp_rw [tip_scaled]
    rw [← mul_sum,← mul_assoc,← power_add,show -(2*l + g.2.2.toAdd) + 2*l =
      -g.2.2.toAdd by ring]
    rfl

public lemma generator_dilation (b : Physical v) (g : Gamma v) :
    generator v b (dilation v l * g) =
      (rootQ v : ℂ) ^ (5*l) * generator v b g := by
  have hn : (rootQ v : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (zero_lt_one.trans (rootQ_pos v)).ne'
  rw [generator,generator,base_dilation,order_mul,order_dilation,← mul_assoc,← zpow_add₀ hn]
  have he : (dilation v l * g).2.2.toAdd + (3*l + order v g) =
      5*l + (g.2.2.toAdd + order v g) := by
    change 2*l + g.2.2.toAdd + _ = _
    ring
  rw [he]
  congr 2
  funext i
  change (embedding v (iwasawaDiagonal v (d2 l) * g.2.1 i))⁻¹ *
    (iwasawaDiagonal v (d3 l) * g.1 i) = _
  rw [embedding_mul,embedded_axis,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

end Fourier

end TruthMines.Results.TripleProductBasic
