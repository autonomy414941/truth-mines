/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.SphericalMass
import Mathlib.Tactic.FinCases

/-!
# A bijection on the admissible similitude slice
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

variable (x : Base)

@[expose] public def total := ∑ i, (x.κ i : ℤ)
@[expose] public def low (i : B) : ℤ := -(x.T i : ℤ)
@[expose] public def high (i : B) : ℤ := low x i + total x - x.κ i

@[expose] public def resolve : Level where
  L i := ![x.diagonal i 0,x.diagonal i 1 + low x i,x.diagonal i 2 + high x i]
  H i := ![low x i,high x i]
  t := (∑ i, low x i) + total x

public lemma resolve_P (i : B) : (resolve x).P i = low x i := rfl
public lemma resolve_R (i : B) : (resolve x).R i = high x i := rfl

public lemma resolve_w : (resolve x).w = total x := by
  simp only [w,resolve_R,high]
  change (∑ i, (low x i + total x - (x.κ i : ℤ))) - ((∑ i, low x i) + total x) = _
  rw [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,show Fintype.card B = 3 from rfl,
    nsmul_eq_mul,← total]
  ring

public lemma resolve_index : (resolve x).index = 0 := by
  have h := resolve_w x
  rw [w] at h
  rw [index,aux,sum_add_distrib]
  simp only [resolve_P]
  change (∑ i, low x i) + _ - 2 * ((∑ i, low x i) + total x) = 0
  change _ - ((∑ i, low x i) + total x) = _ at h
  omega

public lemma resolve_diag : (resolve x).diag = x.diagonal := by
  funext i j
  fin_cases j <;> simp [diag,resolve,P,R]

public lemma resolve_T (i : B) : (resolve x).T i = (x.T i : ℤ) := by
  simp only [T,resolve_P,low,neg_neg]

public lemma resolve_k (i : B) : (resolve x).κ i = (x.κ i : ℤ) := by
  rw [κ,resolve_w,resolve_P,resolve_R,high]
  ring

public lemma resolve_base : (resolve x).base = x := by
  simp only [base,resolve_T,resolve_k,Int.toNat_natCast,resolve_diag,Base.read_diagonal]

public lemma resolve_valid : (resolve x).valid := by
  refine ⟨fun i => ?_,fun i => ?_,by rw [resolve_base,resolve_diag]⟩
  · rw [resolve_T]
    exact Int.natCast_nonneg _
  · rw [resolve_k]
    exact Int.natCast_nonneg _

public lemma resolve_inj : Function.Injective resolve :=
  Function.LeftInverse.injective resolve_base

variable {m : Level}

public lemma total_base (h : m.valid) (hi : m.index = 0) : total m.base = m.w := by
  have he (i) : (m.base.κ i : ℤ) = m.w + m.P i - m.R i :=
    Int.toNat_of_nonneg (h.2.1 i)
  rw [index,aux,sum_add_distrib] at hi
  simp only [total,he,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,
    show Fintype.card B = 3 from rfl,nsmul_eq_mul,Nat.cast_ofNat,w]
  omega

public lemma resolve_back (h : m.valid) (hi : m.index = 0) : resolve m.base = m := by
  have hn (i) : low m.base i = m.P i := by
    change -((m.T i).toNat : ℤ) = _
    rw [Int.toNat_of_nonneg (h.1 i),T,neg_neg]
  have hr (i) : high m.base i = m.R i := by
    have he : (m.base.κ i : ℤ) = m.w + m.P i - m.R i :=
      Int.toNat_of_nonneg (h.2.1 i)
    rw [high,hn,total_base h hi,he]
    ring
  have hL : (resolve m.base).L = m.L := by
    funext i j
    fin_cases j <;> simp [resolve,h.2.2,diag,hn,hr]
  have hH : (resolve m.base).H = m.H := by
    funext i j
    fin_cases j <;> simp [resolve,hn,hr,P,R]
  have ht : (resolve m.base).t = m.t := by
    simp only [resolve,hn,total_base h hi,w]
    rw [index,aux,sum_add_distrib] at hi
    omega
  cases m
  exact congr (congr (congrArg Level.mk hL) hH) ht

end Level

end Fourier

end TruthMines.Results.TripleProductBasic
