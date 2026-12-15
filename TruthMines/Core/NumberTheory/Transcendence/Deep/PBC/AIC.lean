-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Retain the descent of absolute integral closedness to quotients.
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Polynomial.Lifts

/-! # Absolute integral closedness and quotient rings -/

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.Deep

open Polynomial

/-- Absolute integral closedness: every nonconstant monic polynomial has a root. -/
def IsAIC (R : Type*) [CommRing R] : Prop :=
  ∀ p : R[X], p.Monic → p.natDegree ≠ 0 → ∃ x : R, p.eval x = 0

namespace IsAIC

variable {R S : Type*} [CommRing R] [CommRing S]

variable (h : IsAIC R)

section
include h

private theorem root_of_lifts {f : R →+* S} {p : S[X]} (hl : p ∈ lifts f)
    (hm : p.Monic) (hd : p.natDegree ≠ 0) : ∃ x : S, p.eval x = 0 := by
  obtain ⟨q, rfl, hqd, hqm⟩ := lifts_and_natDegree_eq_and_monic hl hm
  obtain ⟨x, hx⟩ := h q hqm (hqd.trans_ne hd)
  exact ⟨f x, by rw [eval_map_apply, hx, map_zero]⟩

theorem of_surjective (f : R →+* S) (hf : Function.Surjective f) : IsAIC S :=
  fun p => h.root_of_lifts (f := f) (map_surjective f hf p)


end

theorem iff_isAlgClosed (F : Type*) [Field F] : IsAIC F ↔ IsAlgClosed F :=
  ⟨fun hf => IsAlgClosed.of_exists_root F (fun p hm hi => hf p hm hi.natDegree_pos.ne'),
   fun _ p _ hd => IsAlgClosed.exists_root p
     (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)).ne'⟩

end IsAIC

end TruthMines.Core.NumberTheory.Transcendence.Deep
