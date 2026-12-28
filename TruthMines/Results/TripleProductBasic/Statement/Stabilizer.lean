/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Action

/-!
# Stabilizer, maximal compact and the twisted group action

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

/-- The unit and uniformizer directions of the one-dimensional
torus in the stabilizer of the base point. -/
def axis (ε : Angular v) : FinitePlaceGL 2 v :=
  Gn.diag ![(1 : (LocalField v)ˣ),ε.val]

def rotation (ε : Angular v) : Gamma v :=
  (fun _ => embedding v (axis v ε),fun _ => axis v ε,1)

def d3 (l : ℤ) : B → ℤ := ![0,0,l]
def d2 (l : ℤ) : Fin 2 → ℤ := ![0,l]

def dilation (l : ℤ) : Gamma v :=
  (fun _ => iwasawaDiagonal v (d3 l),fun _ => iwasawaDiagonal v (d2 l),
    Multiplicative.ofAdd (2*l))

/-- Inner twist on the three short factors in (3.4.3). -/
def twist (β : Angles v) : Gamma v :=
  (1,fun i => axis v (β i),1)

def dualAction (β : Angles v) (g : Gamma v) : Gamma v :=
  twist v β * theta v g * (twist v β)⁻¹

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
