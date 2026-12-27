/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Bundle
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Data.Matrix.Block

/-!
# Row vectors and the eight tensor coordinates of the open orbit

Use the tensor basis from (3.3.5), with the indicated sign on
246, and absorb the unit β of (3.6.4) into the second entry of
each paired row. Write paired rows as columns so the action of
(3.4.4) is by inverse matrices. The compact GL₁ factors are
absorbed in the GL₂ matrices up to right scalar GL₃ units and
a common tensor unit. The open set is the image of the frames in
(3.5.3) and (4.1.3), with all signed orders allowed.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open Matrix
open scoped Matrix

namespace Geometry

abbrev Corner := B → Fin 2
abbrev Directions := B → Fin 2 → LocalField v
abbrev Tensor := Corner → LocalField v
abbrev Ambient := Directions v × Tensor v
abbrev Rotation := (B → ↥(finitePlaceIntegralSubgroup 2 v)) × Angular v
abbrev Levels := B → ℤ

def tip (i : B) : Corner := fun j => if j = i then 0 else 1

def top : Corner := fun _ => 1

def coordinates (T κ : Levels) (w : Angles v) (d : LocalField v) : Ambient v :=
  (fun i => ![power v (T i),0],
    Pi.single top d + ∑ i, Pi.single (tip i) (entry v (κ i) (w i)))

def tensorMatrix (r : Rotation v) : Matrix Corner Corner (LocalField v) :=
  Matrix.of fun a b => ∏ i, (r.1 i).val.val (a i) (b i)

def turn (p : Ambient v) (r : Rotation v) : Ambient v :=
  (fun i => ((r.1 i)⁻¹).val.val *ᵥ p.1 i, r.2.val.val • (p.2 ᵥ* tensorMatrix v r))

def openOrbit : Set (Ambient v) :=
  {p | ∃ T κ w d r, p = turn v (coordinates v T κ w d) r}

def blockMatrix : Matrix (Fin 2) (Fin 2) (LocalField v) →*
    Matrix B B (LocalField v) where
  toFun M := Matrix.reindexRingEquiv (LocalField v)
    (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ B)
      (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) (LocalField v)) 0 0 M)
  map_one' := by rw [Matrix.fromBlocks_one,map_one]
  map_mul' A C := by rw [← map_mul,Matrix.fromBlocks_multiply]; simp

def block (r : Rotation v) : Groups v :=
  fun i => Units.map (blockMatrix v) (r.1 i).val

abbrev Physical := Ambient v → Groups v → ℂ

def physicalSmooth (b : Physical v) : Prop :=
  IsLocallyConstant (fun a : ↥(openOrbit v) × Groups v => b a.1.val a.2)

def physicalCompact (b : Physical v) : Prop :=
  ∀ p r g (k : CompactFactors v),
    b (turn v p r) (fun i => (block v r i)⁻¹ * g i * (k i).val) = b p g

def physicalRadical (χ : Scale v) (b : Physical v) : Prop :=
  ∀ p g (u : Uppers v), (∀ i, (u i).val.val 1 2 = 0) →
    b p (fun i => (u i).val * g i) =
      phase v χ (-(∑ i, ∑ j : Fin 2, p.1 i j * (u i).val.val 0 j.succ)) * b p g

def physicalSupport (b : Physical v) : Prop :=
  ∀ p g, b p g ≠ 0 → p ∈ openOrbit v ∧ (∀ i j, ‖p.1 i j‖ ≤ 1) ∧
    (∀ a, ‖p.2 a‖ ≤ 1) ∧ ∀ i, ‖(g i).val.det‖ = 1 ∧
      ∀ j : B, j ≠ 0 → ∀ l, ‖(g i).val j l‖ ≤ 1

/-- Divide the physical section by the Plücker factor of (3.5.9)
in the normalized row frame. -/
def normalized (b : Physical v) : Bundle v :=
  fun T κ w d g => (rootQ v : ℂ) ^ (∑ i, (κ i : ℤ)) *
    b (coordinates v (fun i => T i) (fun i => κ i) w d) g

end Geometry

end TruthMines.Results.TripleProductBasic
