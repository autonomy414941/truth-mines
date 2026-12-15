-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines to use the shared number-field arithmetic API.
module

public import TruthMines.Core.NumberTheory.Arith.Local.Pointed
public import TruthMines.Core.NumberTheory.Arith.CFT.Char

/-!
# Finite places and Galois characters
Shared definitions with Gross. Frobenius existence and independence results elsewhere.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory

open TruthMines.Core.NumberTheory.Transcendence

namespace Arith.CFT.Char

open Classical
open scoped Local

variable {K : IntermediateField ℚ ℂ} [NumberField K] (χ : GalChar K) (v : FinPlace K)

/-- Unramified at v. -/
def IsUnramified : Prop :=
  inertiaGroup v ≤ χ.ker

/-- Split (locally trivial) at v. -/
def Split : Prop :=
  decompGroup v ≤ χ.ker

/-- Value on arithmetic Frobenius if unramified, else zero. -/
def atPrime : qbar :=
  if χ.IsUnramified v then χ (arithFrob v) else 0

@[simp] theorem atPrime_ne_zero_iff : χ.atPrime v ≠ 0 ↔ χ.IsUnramified v := by
  simp [atPrime]

variable {χ v}

theorem Split.isUnramified (h : χ.Split v) : χ.IsUnramified v :=
  (inertiaAt_le_decompAt K _).trans h

theorem Split.atPrime_eq_one (h : χ.Split v) : χ.atPrime v = 1 := by
  rw [atPrime, ite_eq_left h.isUnramified]
  exact h (arithFrobAt_mem_decompAt K _)

end Arith.CFT.Char

end TruthMines.Core.NumberTheory
