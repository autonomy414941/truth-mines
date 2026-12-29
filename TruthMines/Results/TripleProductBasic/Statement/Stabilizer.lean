/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Action

/-!
# Unipotent stabilizer and maximal compact subgroup

The last-root differences and the sum of the short roots detect
the unipotent stabilizer on the open orbit.
-/

@[expose] public noncomputable section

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

abbrev KParts := CompactFactors v × (B → ↥(finitePlaceIntegralSubgroup 2 v))

def pack (k : KParts v) : Gamma v :=
  (fun i => (k.1 i).val,fun i => (k.2 i).val,1)

abbrev ShortUppers := B → ↥(Gn.N 2 (LocalField v))

def upper (u : Uppers v) (h : ShortUppers v) : Gamma v :=
  (fun i => (u i).val,fun i => (h i).val,1)

variable {v}

def short (h : ShortUppers v) : Triple v := fun i => (h i).val.val 0 1

def start (u : Uppers v) : LocalField v := ∑ i, (u i).val.val 0 1

def free (u : Uppers v) (h : ShortUppers v) : Free v :=
  (lastRoot u - short h,∑ i, short h i)

end Fourier

end TruthMines.Results.TripleProductBasic
