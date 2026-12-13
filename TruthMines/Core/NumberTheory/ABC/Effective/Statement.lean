-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Retain the two definitions used in counting triples.
-- Prove pairwise coprimality from admissibility.
module

public import TruthMines.Core.NumberTheory.ABC.Basic

@[expose] public section

namespace TruthMines.Core.NumberTheory.ABC.Effective

/-- Ordered triples (a, b, c). -/
abbrev RawTriple := ℕ × ℕ × ℕ

/-- Primitive positive triples, with no ordering condition on the two summands. -/
abbrev Admissible (t : RawTriple) : Prop :=
  0 < t.1 ∧ 0 < t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ Nat.Coprime t.1 t.2.1

theorem Admissible.pairwise {a b c : ℕ} (ht : Admissible (a,b,c)) :
    ({a,b,c} : Set ℕ).Pairwise Nat.Coprime := by
  have hb : a+b = c := ht.2.2.1
  have h : Nat.Coprime a b := ht.2.2.2
  have hac : Nat.Coprime a c := by rwa [← hb,Nat.coprime_self_add_right]
  have hbc : Nat.Coprime b c := by rw [← hb, add_comm, Nat.coprime_self_add_right]; exact h.symm
  intro i hi j hj hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    first | exact h | exact h.symm | exact hac | exact hac.symm | exact hbc |
      exact hbc.symm | exact (hn rfl).elim

end TruthMines.Core.NumberTheory.ABC.Effective
