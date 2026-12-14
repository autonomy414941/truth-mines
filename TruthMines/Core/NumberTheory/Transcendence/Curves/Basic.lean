-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module

public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Analysis.Complex.Basic

/-! ## Basic naming conventions

The papers work with curves finite étale over punctured lines. Finite punctures are
indexed by a `Finset ℂ`. For path classes recall `.trans` is in chronological order
(not categorical order).
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Transcendence.Curves

/-- A punctured affine line. -/
abbrev U (S : Finset ℂ) : Set ℂ := (S : Set ℂ)ᶜ

@[simp] lemma mem_U {S : Finset ℂ} {z : ℂ} : z ∈ U S ↔ z ∉ S := Iff.rfl

lemma isOpen_U (S : Finset ℂ) : IsOpen (U S) := S.finite_toSet.isClosed.isOpen_compl

/-- Alias for path classes. -/
abbrev πpath {X : Type*} [TopologicalSpace X] := (Path.Homotopic.Quotient (X := X))

end TruthMines.Core.NumberTheory.Transcendence.Curves
