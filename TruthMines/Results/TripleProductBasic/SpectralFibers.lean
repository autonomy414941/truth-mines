/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.OrdersBound
public import TruthMines.Results.TripleProductBasic.CountLevels

/-!
# Finite fibers of the radial parameter and the three highest weights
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

/-- The two short rows in each highest weight and the exponents
of the three singleton parameters after eliminating the pair parameters. -/
public structure Label where
  u : Orders
  tail : Orders
  k : Levels

@[expose] public def label (x : Base) : Label where
  u i := x.T i - x.a i
  tail i := x.a i + x.b i
  k i := x.κ i + 2 * (x.T i : ℤ) - size x.T

@[expose] public def frequency (x : Base) (p : ℤ) := p + size x.T
@[expose] public def orderAt (x : Base) (n : ℤ) := n - size x.T
@[expose] public def degreeAt (x : Base) (p : ℤ) := 2*p + x.mass

@[expose] public def heightIndex (s : Label) : ℤ := ∑ i, (s.k i + s.u i + s.tail i)

variable {x y : Base} {p : ℤ}

public lemma height_formula (hi : x.integral) :
    heightIndex (label x) = (size x.κ : ℤ) + size x.b := by
  have hu (i) : (x.T i - x.a i : ℕ) + x.a i = x.T i :=
    Nat.sub_add_cancel (by have := hi i; omega)
  simp only [heightIndex,label,size,Fin.sum_univ_three,Nat.cast_add]
  have := hu 0
  have := hu 1
  have := hu 2
  omega

public lemma size_between (hi : x.integral) :
    size (label x).u ≤ size x.T ∧ size x.T ≤ 2 * size (label x).u := by
  constructor
  · exact sum_le_sum fun i _ => Nat.sub_le _ _
  · rw [size,size,mul_sum]
    apply sum_le_sum
    intro i _
    change x.T i ≤ 2 * (x.T i - x.a i)
    have := hi i
    omega

public lemma sum_singleton (x : Base) :
    ∑ i, (label x).k i = (size x.κ : ℤ) - size x.T := by
  simp only [label,size,Fin.sum_univ_three,Nat.cast_add]
  ring

public lemma mass_le (hi : x.integral) (hj : y.integral) (h : label x = label y) :
    x.mass ≤ 3 * y.mass := by
  have h1 := sum_singleton x
  have h2 := sum_singleton y
  have h3 := size_between hi
  have h4 := size_between hj
  rw [h] at h1 h3
  rw [Base.mass_eq,Base.mass_eq]
  omega

public lemma charge_bound (hi : x.integral) (hd : x.dominant p) :
    (x.mass : ℤ) ≤ 3 * degreeAt x p := by
  have ht (i) : 0 ≤ 2*p + 2 * (x.κ i : ℤ) + x.T i := by
    have := hi i
    have := hd i
    omega
  rw [degreeAt,Base.mass_eq]
  simp only [size,Fin.sum_univ_three,Nat.cast_add]
  have := ht 0
  have := ht 1
  have := ht 2
  omega

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
