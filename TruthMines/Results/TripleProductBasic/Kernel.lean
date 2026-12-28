/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.WhittakerMatrix
public import TruthMines.Results.TripleProductBasic.RowsTransform

/-!
# Cancellation on a matrix orbit

Before integration the product of the three Whittaker functions
cancels the top radical character. All dependence on the remaining
root is through an additive translation.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open Finset

variable {v}

open Whittaker.Spherical Whittaker.StandardCharacter

@[expose] public def rows (y : Triple v) (u : Uppers v) : Uppers v :=
  fun i => Upper.translate (y i) * u i

public lemma last_rows (y : Triple v) (u : Uppers v) : lastRoot (rows y u) = y + lastRoot u := by
  funext i
  rw [lastRoot,rows,Upper.second,Upper.translate_second]
  rfl

public lemma translate_tuple (y : Triple v) (u : Uppers v) (m : Exponents) (k : CompactFactors v) :
    translateRows v y (matrixTuple u m k) = matrixTuple (rows y u) m k := by
  funext i
  simp only [translateRows,matrixTuple,rows,Subgroup.coe_mul,mul_assoc]
  rfl

@[expose] public def prefactor (P : Parameters) (α : Satake) (W : Functions v) (x : Base)
    (p : ℤ) : ℂ :=
  P.X ^ p *
    ∏ i, P.Y i ^ x.κ i * P.Z (rootQ v) i ^ x.T i *
      (q v ^ ((x.T i : ℤ) + p + x.κ i) * centralMonomial (α i) (-(x.T i : ℤ)) *
        W i (iwasawaDiagonal v (x.orders p i)))

variable {χ : Scale v} {f : Section v} {F : Bundle v} {α : Satake}
  {W : Functions v} (h : Lifts χ f F) (hw : unramified v χ α W)

private lemma total_phase (χ : Scale v) (x : Base) (p : ℤ) (z : Angular v) (w : Angles v)
    (d : LocalField v) (u : Uppers v) :
    (∏ i, phase v χ (power v (x.T i) * (u i).val.val 0 1 +
        entry v p z * entry v (x.κ i) (w i) * (u i).val.val 1 2)) *
      charge v χ x.T u * phase v χ (entry v p z * d) =
        oscillator v χ x p z w (lastRoot u) d := by
  rw [← phase_sum,charge,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul,oscillator]
  congr 1
  simp only [sum_add_distrib,joint,fiber,lastRoot,mul_add,mul_sum,← mul_assoc]
  abel

include h in
public lemma Lifts.kernel_zero (P : Parameters) (α : Satake) (W : Functions v)
    (t : Shell) (u : Uppers v) (m : Exponents) (k : CompactFactors v)
    (hm : (Base.read t.T t.κ m).diagonal ≠ m) :
    kernel v χ F P α W t (matrixTuple u m k) = 0 := by
  funext a
  rw [kernel]
  rw [translate_tuple,h,value,ite_eq_right hm,zero_mul,mul_zero,Pi.zero_apply]

include h hw in
public lemma Lifts.kernel_value (P : Parameters)
    (x : Base) (p : ℤ) (u : Uppers v) (k : CompactFactors v) (a : Variables v) :
    kernel v χ F P α W ⟨x.T,x.κ,p⟩ (matrixTuple u x.diagonal k) a =
      prefactor P α W x p * (f x a.2.1 (a.2.2.1 + lastRoot u) a.2.2.2 *
        oscillator v χ x p a.1 a.2.1 (a.2.2.1 + lastRoot u) a.2.2.2) := by
  rw [kernel]
  dsimp only
  rw [translate_tuple,h.at_point,← last_rows]
  let r := rows a.2.2.1 u
  let w := a.2.1
  let z := a.1
  have hg (i : B) : P.Y i ^ x.κ i * P.Z (rootQ v) i ^ x.T i *
      (q v ^ ((x.T i : ℤ) + p + x.κ i) * centralMonomial (α i) (-(x.T i : ℤ)) *
        W i (twist v (x.T i) (x.κ i) p z (w i) * matrixTuple r x.diagonal k i)) =
      (P.Y i ^ x.κ i * P.Z (rootQ v) i ^ x.T i *
        (q v ^ ((x.T i : ℤ) + p + x.κ i) * centralMonomial (α i) (-(x.T i : ℤ)) *
          W i (iwasawaDiagonal v (x.orders p i)))) *
        phase v χ (power v (x.T i) * (r i).val.val 0 1 +
          entry v p z * entry v (x.κ i) (w i) * (r i).val.val 1 2) := by
    rw [matrixTuple,whittaker_matrix (hw i).1]
    ac_rfl
  rw [prod_congr rfl fun i _ => hg i]
  rw [prod_mul_distrib,prefactor,← total_phase]
  ac_rfl

end TruthMines.Results.TripleProductBasic
