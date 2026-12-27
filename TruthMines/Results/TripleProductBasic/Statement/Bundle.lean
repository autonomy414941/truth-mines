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

def shear (s : LocalField v) : FinitePlaceGL 3 v :=
  Matrix.GeneralLinearGroup.transvection (1 : B) (2 : B) (by decide) s

def Base.diagonal (x : Base) (i : B) : B → ℤ :=
  ![-((x.a i : ℤ) + x.b i), x.a i, x.b i]

def restriction (F : Bundle v) : Section v :=
  fun x w y d => F x.T x.κ w d (fun i => shear v (y i) * iwasawaDiagonal v (x.diagonal i))

def charge (χ : Scale v) (T : Orders) (u : Uppers v) : ℂ :=
  phase v χ (-(∑ i, power v (T i) * (u i).val.val 0 1))

def compactRight (F : Bundle v) : Prop :=
  ∀ T κ w d g (k : CompactFactors v), F T κ w d (fun i => g i * (k i).val) = F T κ w d g

def radical (χ : Scale v) (F : Bundle v) : Prop :=
  ∀ T κ w d g (u : Uppers v), (∀ i, (u i).val.val 1 2 = 0) →
    F T κ w d (fun i => (u i).val * g i) = charge v χ T u * F T κ w d g

def integralModel (F : Bundle v) : Prop :=
  ∀ T κ w d g, F T κ w d g ≠ 0 →
    ‖d‖ ≤ 1 ∧ ∀ i, ‖(g i).val.det‖ = 1 ∧
      ∀ j : B, j ≠ 0 → ∀ l, ‖(g i).val j l‖ ≤ 1

def bundleSmooth (F : Bundle v) : Prop :=
  ∀ T κ, IsLocallyConstant (fun z : Angles v × LocalField v × Groups v =>
    F T κ z.1 z.2.1 z.2.2)

/-- The triangular compact stabilizer in the row frame. The scalar
diagonal unit in each GL₃ can be absorbed by right invariance. -/
def frameInvariant (F : Bundle v) : Prop :=
  ∀ T κ (w w' : Angles v) d g (ε : LocalField v) (u : Angles v) (s : Triple v),
    ‖ε‖ = 1 → (∀ i, ‖s i‖ ≤ 1 ∧
      (w' i).val.val = ε * (u i).val.val * (w i).val.val) →
    F T κ w' (ε*d + ∑ i, entry v (κ i) (w' i) * s i)
      (fun i => shear v (-s i) * Gn.diag ![1,1,(u i).val] * g i) = F T κ w d g

end TruthMines.Results.TripleProductBasic
