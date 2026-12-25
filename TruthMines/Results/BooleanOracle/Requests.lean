-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Tags
public import TruthMines.Results.BooleanOracle.Wires

/-!
# A complete inner language with explicit extra query forms

In addition to any supplied family of positive tests, allow slot occupancy
and a raw row test. On malformed descriptions the length guard prevents
access beyond the input length. The tags alone do not assume any structural
conditions on the oracle.
-/

@[expose] public section
namespace TruthMines.Results.BooleanOracle.Oracle
open Switch
noncomputable section


lemma unary_ones {n : ℕ} (hn : 1 ≤ n) : unary (ones n) := ⟨hn,fun _ ↦ rfl⟩


@[simp] lemma resize_self (y : Key) : resize y y.1 = y.2 := by
  funext i
  simp [resize, i.isLt]


lemma mark_iff {A : Table} {b : Room} :
    mark b A = true ↔ ∃ l, l < capacity b ∧ A (b,l) = true := by
  rw [mark,decide_eq_true_eq]
  exact ⟨fun ⟨l,h⟩ ↦ ⟨l,l.isLt,h⟩,fun ⟨l,hl,h⟩ ↦ ⟨⟨l,hl⟩,h⟩⟩


lemma inner_at (P : Library) (u : Request) : inner P u.encode = u.eval P := by
  simp [inner,u.enough]


end
end TruthMines.Results.BooleanOracle.Oracle
