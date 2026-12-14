-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines to group interface lemmas with their definitions.
module

public import TruthMines.Core.NumberTheory.Transcendence.Lefschetz.An
public import TruthMines.Core.NumberTheory.Transcendence.Geo.Betti.Scalar
public import TruthMines.Core.NumberTheory.Transcendence.Geo.Betti.Point
public import TruthMines.Core.NumberTheory.Transcendence.Lefschetz.HSOps
public import TruthMines.Core.NumberTheory.Transcendence.Geo.Point.Yoneda

/-! # Betti cohomology of a cell

Abbreviations for Betti cohomology of a cell of schemes at a complex point.
Includes the single-cell identification and its unit class.
-/
@[expose] public section
noncomputable section

open AlgebraicGeometry

namespace TruthMines.Core.NumberTheory.Transcendence.Cell

variable {S : Scheme.{0}}

/-- Betti cochains of a cell. -/
abbrev CB (X : Cell (SFT S)) (s : S.pt ℂ) (A : Type) [AddCommGroup A] : Cx.{0} :=
  X.CS (SFT.anFunctor s) A

/-- Betti cohomology of a cell. -/
abbrev HB (X : Cell (SFT S)) (s : S.pt ℂ) (A : Type) [AddCommGroup A] (i : ℤ) :
    AddCommGrpCat.{0} :=
  X.HS (SFT.anFunctor s) A i

open Betti

variable (s : S.pt ℂ) (R : Type) [Ring R]

abbrev singleB (i : ℤ) (A : SFT S) : (single A).HB s R i ≃ₗ[R] cohom R (A.pt s) i :=
  singleS (SFT.anFunctor s) R i A

/-- Betti unit. -/
def unitB : R ≃ₗ[R] (single (SFT.base S)).HB s R 0 :=
  have : Nonempty ((SFT.base S).pt s) := ⟨SFT.basePt s⟩
  constEquiv _ R R ≪≫ₗ (singleB s R _ _).symm

lemma singleB_unitB (a : R) :
    singleB s R 0 _ (unitB s R a) = constClass _ a := by
  unfold unitB
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

end TruthMines.Core.NumberTheory.Transcendence.Cell
