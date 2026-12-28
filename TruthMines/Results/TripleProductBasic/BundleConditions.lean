/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Bundle
public import TruthMines.Results.TripleProductBasic.ChartFormulas

/-!
# Intermediate properties of a lift to all matrices
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

@[expose] public def charge (χ : Scale v) (T : Orders) (u : Uppers v) : ℂ :=
  phase v χ (-(∑ i, power v (T i) * (u i).val.val 0 1))

@[expose] public def compactRight (F : Bundle v) : Prop :=
  ∀ T κ w d g (k : CompactFactors v), F T κ w d (fun i => g i * (k i).val) = F T κ w d g

@[expose] public def radical (χ : Scale v) (F : Bundle v) : Prop :=
  ∀ T κ w d g (u : Uppers v), (∀ i, (u i).val.val 1 2 = 0) →
    F T κ w d (fun i => (u i).val * g i) = charge v χ T u * F T κ w d g

@[expose] public def integralModel (F : Bundle v) : Prop :=
  ∀ T κ w d g, F T κ w d g ≠ 0 →
    ‖d‖ ≤ 1 ∧ ∀ i, ‖(g i).val.det‖ = 1 ∧
      ∀ j : B, j ≠ 0 → ∀ l, ‖(g i).val j l‖ ≤ 1

@[expose] public def bundleSmooth (F : Bundle v) : Prop :=
  ∀ T κ, IsLocallyConstant (fun z : Angles v × LocalField v × Groups v =>
    F T κ z.1 z.2.1 z.2.2)

/-- The triangular compact stabilizer in the row frame. The scalar
diagonal unit in each GL₃ can be absorbed by right invariance. -/
@[expose] public def frameInvariant (F : Bundle v) : Prop :=
  ∀ T κ (w w' : Angles v) d g (ε : LocalField v) (u : Angles v) (s : Triple v),
    ‖ε‖ = 1 → (∀ i, ‖s i‖ ≤ 1 ∧
      (w' i).val.val = ε * (u i).val.val * (w i).val.val) →
    F T κ w' (ε*d + ∑ i, entry v (κ i) (w' i) * s i)
      (fun i => shear v (-s i) * Gn.diag ![1,1,(u i).val] * g i) = F T κ w d g

end TruthMines.Results.TripleProductBasic
