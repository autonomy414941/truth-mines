/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.SphericalMass
import Mathlib.Tactic.FinCases

/-!
# The unrestricted integral levels and the grade-zero slice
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

namespace Level

variable (x : Base) (p : ℤ)

@[expose] public def total := ∑ i, (x.κ i : ℤ)
@[expose] public def low (i : B) : ℤ := -(x.T i : ℤ)
@[expose] public def high (i : B) : ℤ := low x i - p - x.κ i

/-- The unrestricted similitude levels of the group integral. -/
@[expose] public def fromChart : Level where
  L i := ![x.diagonal i 0,x.diagonal i 1 + low x i,x.diagonal i 2 + high x p i]
  H i := ![low x i,high x p i]
  t := (∑ i, high x p i) + p

public lemma chart_P (i : B) : (fromChart x p).P i = low x i := rfl
public lemma chart_R (i : B) : (fromChart x p).R i = high x p i := rfl

public lemma chart_w : (fromChart x p).w = -p := by
  rw [w]
  change (∑ i, high x p i) - ((∑ i, high x p i) + p) = _
  abel

public lemma chart_index : (fromChart x p).index = total x + p := by
  rw [index,aux,sum_add_distrib]
  change (∑ i, low x i) + (∑ i, high x p i) - 2 * ((∑ i, high x p i) + p) = _
  simp only [high,total,Fin.sum_univ_three]
  ring

public lemma chart_diag : (fromChart x p).diag = x.diagonal := by
  funext i j
  fin_cases j <;> simp [diag,fromChart,P,R]

public lemma chart_T (i : B) : (fromChart x p).T i = (x.T i : ℤ) := by
  simp only [T,chart_P,low,neg_neg]

public lemma chart_k (i : B) : (fromChart x p).κ i = (x.κ i : ℤ) := by
  rw [κ,chart_w,chart_P,chart_R,high]
  ring

public lemma chart_base : (fromChart x p).base = x := by
  simp only [base,chart_T,chart_k,Int.toNat_natCast,chart_diag,Base.read_diagonal]

public lemma chart_valid : (fromChart x p).valid := by
  refine ⟨fun i => ?_,fun i => ?_,by rw [chart_base,chart_diag]⟩
  · rw [chart_T]
    exact Int.natCast_nonneg _
  · rw [chart_k]
    exact Int.natCast_nonneg _

@[expose] public def levelOf (a : Base × ℤ) := fromChart a.1 a.2

public lemma chart_inj : Function.Injective levelOf := by
  apply Function.LeftInverse.injective (g := fun m => (m.base,-m.w))
  intro a
  simp only [levelOf,chart_base,chart_w,neg_neg]

variable {m : Level}

public lemma chart_back (h : m.valid) : fromChart m.base (-m.w) = m := by
  have hn (i) : low m.base i = m.P i := by
    change -((m.T i).toNat : ℤ) = _
    rw [Int.toNat_of_nonneg (h.1 i),T,neg_neg]
  have hr (i) : high m.base (-m.w) i = m.R i := by
    have he : (m.base.κ i : ℤ) = m.w + m.P i - m.R i :=
      Int.toNat_of_nonneg (h.2.1 i)
    rw [high,hn,he]
    ring
  have hL : (fromChart m.base (-m.w)).L = m.L := by
    funext i j
    fin_cases j <;> simp [fromChart,h.2.2,diag,hn,hr]
  have hH : (fromChart m.base (-m.w)).H = m.H := by
    funext i j
    fin_cases j <;> simp [fromChart,hn,hr,P,R]
  have ht : (fromChart m.base (-m.w)).t = m.t := by
    simp only [fromChart,hr]
    rw [w]
    abel
  have he := congr (congr (congrArg Level.mk hL) hH) ht
  exact he

/-- Grade zero picks out a single chart frequency. -/
@[expose] public def resolve := fromChart x (-total x)

public lemma resolve_index : (resolve x).index = 0 := by
  rw [resolve,chart_index,add_neg_cancel]

public lemma resolve_base : (resolve x).base = x := chart_base _ _

public lemma resolve_valid : (resolve x).valid := chart_valid _ _

public lemma resolve_inj : Function.Injective resolve :=
  Function.LeftInverse.injective resolve_base

public lemma resolve_back (h : m.valid) (hi : m.index = 0) : resolve m.base = m := by
  have he := chart_index m.base (-m.w)
  rw [chart_back h,hi] at he
  rw [resolve,show total m.base = m.w by omega,chart_back h]

end Level

end Fourier

end TruthMines.Results.TripleProductBasic
