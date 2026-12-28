/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Convergence
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.IwasawaQuotientIntegral

/-!
# The affine character bundle in the rank-one row frame

Use the integral frame mᵢ = (π^Tᵢ,0) and cᵢ = π^κᵢ wᵢ on the
open fiber. The scalar here has been divided by the Plücker
density. Keep arbitrary GL₃ matrices and the full top radical.
The minus sign pairs the section with the positive Whittaker
character. See (3.4.4), (3.5.3), (3.6.4) and (5.2.5).
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

abbrev Groups := B → FinitePlaceGL 3 v
abbrev CompactFactors := B → ↥(finitePlaceIntegralSubgroup 3 v)
abbrev Upper := ↥(Gn.N 3 (LocalField v))
abbrev Uppers := B → Upper v

abbrev Bundle := Orders → Orders → Angles v → LocalField v → Groups v → ℂ

variable {v} in
def lastRoot (u : Uppers v) : Triple v :=
  fun i => (u i).val.val 1 2

def shear (s : LocalField v) : FinitePlaceGL 3 v :=
  Matrix.GeneralLinearGroup.transvection (1 : B) (2 : B) (by decide) s

def Base.diagonal (x : Base) (i : B) : B → ℤ :=
  ![-((x.a i : ℤ) + x.b i), x.a i, x.b i]

def restriction (F : Bundle v) : Section v :=
  fun x w y d => F x.T x.κ w d (fun i => shear v (y i) * iwasawaDiagonal v (x.diagonal i))

end TruthMines.Results.TripleProductBasic
