/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.ClassList

/-!
# The common lower radius and the upper radius of an integral chart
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

@[expose] public def lower (s : Label) : ℤ :=
  univ.sup' univ_nonempty fun i => 2 * (s.u i : ℤ) + s.tail i - s.k i

@[expose] public def upperBound (x : Base) : ℤ :=
  max (size x.T : ℤ) (univ.sup' univ_nonempty fun i =>
    (size x.T : ℤ) + x.b i - x.κ i)

variable {x : Base} {n p : ℤ}

public lemma upper_iff : upperBound x ≤ n ↔
    (size x.T : ℤ) ≤ n ∧ ∀ i, (size x.T : ℤ) + x.b i - x.κ i ≤ n := by
  simp only [upperBound,max_le_iff,sup'_le_iff,mem_univ,true_implies]

public lemma lower_iff (hi : x.integral) : lower (label x) ≤ n ↔
    ∀ i, (size x.T : ℤ) + x.b i - x.a i - x.κ i ≤ n := by
  simp only [lower,label,sup'_le_iff,mem_univ,true_implies]
  exact forall_congr' fun i => by have := hi i; omega

public lemma dominant_iff (hi : x.integral) :
    x.dominant p ↔ lower (label x) ≤ frequency x p := by
  rw [lower_iff hi,Base.dominant,frequency]
  exact forall_congr' fun i => by omega

public lemma dominant_order (hi : x.integral) :
    x.dominant (orderAt x n) ↔ lower (label x) ≤ n := by
  rw [dominant_iff hi,frequency,orderAt,sub_add_cancel]

public lemma lower_le (hi : x.integral) : lower (label x) ≤ upperBound x := by
  rw [lower_iff hi]
  intro i
  have := (upper_iff (x := x)).mp le_rfl |>.2 i
  omega

public lemma lower_bound (hi : x.integral) : -(x.mass : ℤ) ≤ lower (label x) := by
  have h := (lower_iff hi).mp le_rfl 0
  have ha : x.a 0 ≤ size x.T := by
    have h₁ : x.T 0 ≤ size x.T := single_le_sum (f := x.T)
      (fun i _ => Nat.zero_le _) (mem_univ _)
    have := hi 0
    omega
  have hk := (entries hi 0).2.1
  omega

public lemma upper_bound (hi : x.integral) : upperBound x ≤ 2 * (x.mass : ℤ) := by
  have hs : size x.T ≤ x.mass := by rw [Base.mass_eq]; omega
  exact upper_iff.mpr ⟨by omega,fun i => by have := (entries hi i).2.2.2; omega⟩

public lemma span_bound (hi : x.integral) {e : ℤ} (he : lower (label x) ≤ e) :
    upperBound x - e ≤ 3 * (x.mass : ℤ) := by
  have := upper_bound hi
  have := lower_bound hi
  omega

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
