/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.GroupMatrix
public import TruthMines.Results.TripleProductBasic.FreeMeasure

/-!
# Three by three coordinates on the physical section

The first root contributes the source character. The last root is
the difference between the two simple coordinates, scaled by R−P.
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

variable {v}

namespace Level

variable (m : Level) (u : Uppers v) (h : ShortUppers v) (k : KParts v)

@[expose] public def reduced : Uppers v :=
  fun i => Upper.conjugate (m.inverseAxes i v) (Upper.translate (-short h i) * u i)

public lemma first_reduced (i : B) :
    (m.reduced u h i).val.val 0 1 = (u i).val.val 0 1 * power v (m.P i) := by
  rw [reduced,Upper.conjugate_val,Upper.first,Upper.translate_first,zero_add]
  change 1 * _ * (power v (-m.P i))⁻¹ = _
  rw [one_mul,power_neg,inv_inv]

public lemma last_reduced :
    lastRoot (m.reduced u h) = (change v m.gap m.w (free u h)).1 := by
  funext i
  rw [lastRoot,reduced,Upper.conjugate_val,Upper.second,Upper.translate_second]
  change power v (-m.P i) * (-short h i + (u i).val.val 1 2) * (power v (-m.R i))⁻¹ =
    power v (m.R i - m.P i) * ((u i).val.val 1 2 - short h i)
  rw [power_neg v (m.R i),inv_inv,sub_eq_add_neg _ (m.P i),power_add,neg_add_eq_sub]
  ac_rfl

public lemma charge_reduced (χ : Scale v) (ht : 0 ≤ m.T) :
    charge v (opposite v χ) m.base.T (m.reduced u h) = phase v χ (start u) := by
  have he (i) : power v (m.base.T i) * (m.reduced u h i).val.val 0 1 =
      (u i).val.val 0 1 := by
    rw [first_reduced]
    have hT : (m.base.T i : ℤ) = -m.P i := Int.toNat_of_nonneg (ht i)
    rw [hT,power_neg,mul_comm _ (power v _),inv_mul_cancel_left₀ (power_ne v _)]
  simp only [charge,he]
  change (Place.fin v).psi ((-χ.val.val) * (-start u)) = (Place.fin v).psi (χ.val.val * start u)
  rw [neg_mul_neg]

public lemma reduced_matrices :
    block v (rotate k) * (fun i => (embedding v ((m.frame u h k).2.1 i))⁻¹ *
      (m.frame u h k).1 i) = matrixTuple (m.reduced u h) m.diag k.1 := by
  funext i
  change embedding v (k.2 i).val * ((embedding v
    ((h i).val * iwasawaDiagonal v (m.H i) * (k.2 i).val))⁻¹ *
      ((u i).val * iwasawaDiagonal v (m.L i) * (k.1 i).val)) =
        (m.reduced u h i).val * iwasawaDiagonal v (m.diag i) * (k.1 i).val
  rw [embedding_mul,embedding_mul,mul_inv_rev,mul_inv_rev,m.embedding_diag,embedding_upper,
    mul_assoc,mul_inv_cancel_left]
  conv_rhs => rw [reduced,← m.diag_mul,← mul_assoc,Upper.conjugate_mul]
  simp only [Subgroup.coe_mul,short,mul_assoc]

end Level

end Fourier

end TruthMines.Results.TripleProductBasic
