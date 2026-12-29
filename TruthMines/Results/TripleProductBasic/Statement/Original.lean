/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Period

/-!
# The matrix period with the three GL₁ variables retained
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

open Whittaker.Spherical

abbrev Scalars := B → (LocalField v)ˣ
abbrev ShortBlocks := B → FinitePlaceGL 2 v

/-- Three long blocks, three short blocks, the auxiliary GL₁ triple
and the scalar τ in the GL₂³ × GL₁ description of Hᵉ. -/
structure Arguments where
  g : Groups v
  h : ShortBlocks v
  a : Scalars v
  τ : (LocalField v)ˣ

variable {v}

def Arguments.point (r : Arguments v) : Ambient v :=
  (fun i j => (r.a i).val * ((r.h i)⁻¹).val j 0,fun c =>
    r.τ.val⁻¹ * ∑ i, ∏ j, (r.h j).val (tip i j) (c j))

def Arguments.blocks (r : Arguments v) : Groups v :=
  fun i => (Gn.diag ![r.a i,1,1] * embedding v (r.h i))⁻¹ * r.g i

def Arguments.total (r : Arguments v) : ℤ := ∑ i, v.ord (Gn.det (r.h i))

def Arguments.aux (r : Arguments v) : ℤ := ∑ i, v.ord (r.a i)

/-- The character in (5.2.1), before (5.2.3), in the four shifted
arguments. The order of the similitude is D − 2t. -/
def Arguments.character (r : Arguments v) (P : Parameters) : ℂ :=
  let t := v.ord r.τ
  let D := r.total
  P.X ^ (t - D + r.aux) *
    (∏ i, P.Y i ^ (D - t - v.ord (Gn.det (r.h i)) + 2 * v.ord (r.a i) - r.aux)) *
    (rootQ v : ℂ) ^ (D - 2*t)

/-- The first line of (5.2.5) in ranks three. The second Whittaker
input is the normalized inverse central character. -/
def Arguments.value (r : Arguments v) (P : Parameters) (α : Satake)
    (W : Functions v) (b : Physical v) : ℂ :=
  r.character P *
    ((rootQ v : ℂ) ^ (v.ord r.τ + r.total - 3*r.aux) * b r.point r.blocks) *
    ∏ i, W i (r.g i) * centralMonomial (α i) (-v.ord (r.a i))

/-- Representatives before removing the three simultaneous central
scalars and the compact unit of τ. -/
def representative (a : Scalars v) (ε : Angular v) (x : Gamma v) : Arguments v where
  g i := Gn.diag (fun _ => a i) * x.1 i
  h i := Gn.diag (fun _ => a i) * x.2.1 i
  a := a
  τ := (∏ i, a i) * v.uniformizer ^ x.2.2.toAdd * ε.val

/-- Allow arbitrary choices of the central and unit representatives,
even varying with the evaluation point. -/
def originalFormula (P : Parameters) (α : Satake) (W : Functions v)
    (A : Weights) (b : Physical v) : Prop :=
  ∀ (a : Gamma v → Scalars v) (ε : Gamma v → Angular v),
    groupFormula v P W A (fun g => (representative (a g) (ε g) g).value P α W b)

end Fourier

end TruthMines.Results.TripleProductBasic
