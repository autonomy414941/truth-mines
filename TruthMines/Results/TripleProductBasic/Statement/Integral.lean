/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Section
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CasselmanShalika

/-!
# Spherical Whittaker inputs

We use the scaled arithmetic character in the Core normalization.
The auxiliary GL₁ function will be the inverse central character.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

abbrev Satake := B → B → ℂˣ
abbrev Functions := B → FinitePlaceGL 3 v → ℂ

def unramified (χ : Scale v) (α : Satake) (W : Functions v) : Prop :=
  ∀ i, IsSphericalWhittaker v (conductorScaledCharacter v χ.val) (W i) ∧
    HasMinusculeEigenvalues v (α i) (W i)

end TruthMines.Results.TripleProductBasic
