/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.GroupLevels
import Mathlib.Tactic.FinCases

/-!
# Base point, block matrices and long rows
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open Geometry
open scoped Classical ENNReal

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

namespace Fourier

/-!
## The physical orbit map on every Iwasawa frame

The last coordinate uses the sum of the short roots. No diagonal
average and no inverse of the field element three occurs.
-/

section

variable {v}

namespace Level

variable (m : Level) (u : Uppers v) (h : ShortUppers v) (k : KParts v)

@[expose] public def frame : Gamma v := upper v u h * m.torus v * pack v k

public lemma frameTime : (m.frame u h k).2.2.toAdd = m.t := by
  change (1 * Multiplicative.ofAdd m.t * 1).toAdd = _
  rw [one_mul,mul_one]
  rfl

public lemma frameOrder : order v (m.frame u h k) = m.aux := by
  rw [frame,order_mul,order_mul,order_torus,order_upper,order_pack,zero_add,add_zero]

public lemma base_frame :
    basePoint v (m.frame u h k) =
      turn v (coordinates v m.T m.κ 1 (power v m.w * ∑ i, short h i)) (rotate k) := by
  apply Prod.ext
  · funext i j
    rw [turn_row]
    exact m.short_row h k i j
  · funext a
    rw [turn_tensor]
    change power v (-(m.frame u h k).2.2.toAdd) *
      (∑ i, ∏ j, (m.shortMatrix h k j).val (tip i j) (a j)) =
      (1 : LocalField v) * _
    rw [one_mul,frameTime]
    simp_rw [m.short_product h k]
    rw [← mul_sum,← mul_assoc,← power_add,
      show -m.t + ∑ i, m.R i = m.w by unfold w; omega, sum_add_distrib,
      mul_add,← sum_mul,mul_assoc,add_comm]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc,← power_add,entry,
      show m.w + (m.P i - m.R i) = m.κ i by unfold κ; omega]
    change _ = power v (m.κ i) * 1 * _
    rw [mul_one]

end Level

end

/-!
## Removing the two by two block from the long matrix
-/

section

open Matrix
open scoped Matrix

variable {v}

public lemma embedding_mul (h h' : FinitePlaceGL 2 v) :
    embedding v (h*h') = embedding v h * embedding v h' :=
  map_mul (Units.map (blockMatrix v)) h h'

public lemma embedding_val (h : FinitePlaceGL 2 v) :
    (embedding v h).val = !![1,0,0; 0,h.val 0 0,h.val 0 1; 0,h.val 1 0,h.val 1 1] := by
  ext i j
  change Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) (LocalField v)) 0 0 h.val
    (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) = _
  fin_cases i <;> fin_cases j <;> rfl

public lemma embedding_upper (h : Short v) :
    (embedding v h.val)⁻¹ = (Upper.translate (-h.val.val 0 1)).val := by
  apply Units.ext
  rw [show (embedding v h.val)⁻¹ = embedding v (h⁻¹).val from
    (map_inv (Units.map (blockMatrix v)) h.val).symm,embedding_val]
  have he : (h⁻¹).val.val 0 1 = -h.val.val 0 1 := by
    have e := short_mul (fun _ => h⁻¹) (fun _ => h) 0
    have eh : (fun _ : B => h⁻¹) * (fun _ => h) = 1 :=
      funext fun _ => inv_mul_cancel _
    rw [eh] at e
    exact eq_neg_of_add_eq_zero_left (e.symm.trans (Matrix.one_apply_ne (by decide)))
  rw [short_entry h⁻¹ (le_refl 0),short_entry h⁻¹ (le_refl 1),
    short_entry h⁻¹ (by decide : (0 : Fin 2) ≤ 1),he]
  change _ = Matrix.transvection (1 : B) 2 (-h.val.val 0 1)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.transvection]

namespace Level

variable (m : Level) (i : B)

@[expose] public def inverseAxes (v : FinPlace K) : B → (LocalField v)ˣ :=
  ![1,v.uniformizer ^ (-m.P i),v.uniformizer ^ (-m.R i)]

public lemma embedding_diag :
    (embedding v (iwasawaDiagonal v (m.H i)))⁻¹ = Gn.diag (m.inverseAxes i v) := by
  rw [inv_eq_iff_eq_inv,← map_inv]
  apply Units.ext
  rw [embedding_val,Gn.val_diag]
  ext j l
  fin_cases j <;> fin_cases l <;>
    simp [iwasawaDiagonal,inverseAxes,P,R]

public lemma diag_mul :
    Gn.diag (m.inverseAxes i v) * iwasawaDiagonal v (m.L i) =
      iwasawaDiagonal v (m.diag i) := by
  unfold iwasawaDiagonal
  rw [← map_mul]
  congr 1
  funext j
  fin_cases j
  · exact one_mul _
  · change v.uniformizer ^ (-m.P i) * v.uniformizer ^ m.L i 1 =
      v.uniformizer ^ (m.L i 1 - m.P i)
    rw [← _root_.zpow_add,neg_add_eq_sub]
  · change v.uniformizer ^ (-m.R i) * v.uniformizer ^ m.L i 2 =
      v.uniformizer ^ (m.L i 2 - m.R i)
    rw [← _root_.zpow_add,neg_add_eq_sub]

end Level

end

/-!
## Three by three coordinates on the physical section

The first root contributes the source character. The last root is
the difference between the two simple coordinates, scaled by R−P.
-/

section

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

end

end Fourier

end TruthMines.Results.TripleProductBasic
