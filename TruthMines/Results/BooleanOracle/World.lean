-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Experiments
public import TruthMines.Results.BooleanOracle.Unambiguous

/-!
# One oracle for the clocked binary model

NP and deterministic NP-oracle time use reductions to the two complete
bounded problems. Every clocked stack program has such a reduction. BPP
with an NP oracle uses the program semantics directly. The extra family
of coherent machines may be any countable list with polynomial bounds on
the query count and query lengths.

The class names below use the complete-language presentations and closure
operations on binary languages. Their identification with ordinary machine
classes, including the choice of a uniform circuit list, is a paper argument
in boolean-oracle/Details.md.
-/

@[expose] public section
namespace TruthMines.Results.BooleanOracle.Oracle.Stack
noncomputable section


variable {A : Table} {M : ℕ → Observer} {δ : ℝ}

lemma make_world (h : Separation seeds universal (experiments M) δ A) (hd : 1/3 ≤ δ) :
    World A ∧ ∀ i m, ∃ n, m < n ∧ δ < error (tagged universal) (M i) A n := by
  have hr (z : Key) (d m : ℕ) : ∃ n, m < n ∧
      1/3 < |randomRate A z d (ones n) - yes (tally A (ones n))| := by
    obtain ⟨n,hn,hg⟩ := h.defeats (Nat.pair 0 (index z d)) m
    rw [experiments_random] at hg
    refine ⟨n,hn,?_⟩
    rw [tally_ones A (by omega)]
    exact hd.trans_lt hg
  have hu := difference_UP h.valid
  obtain ⟨hb,hdp,hco,_⟩ := h.collapse
  refine ⟨⟨h.valid,h.valid.recover,cert_iff h.valid,nondet_in A,?_,?_,⟨hb,hdp,hco,hu⟩,h.strict,
    ⟨h.positive,h.outside⟩,projections h.valid,hr,?_⟩,fun i m ↦ ?_⟩
  · intro z d
    refine ⟨.basic (Nat.pair 0 (index z d)),fun x ↦ ?_⟩
    rw [MapExpr.apply,transducer]
    rfl
  · intro z d
    rw [hu]
    exact det_in A z d
  · rintro ⟨z,d,ha⟩
    obtain ⟨n,_,hn⟩ := hr z d 0
    exact not_lt_of_ge (ha (ones n)) hn
  · simpa only [experiments_other] using h.defeats (Nat.pair 1 i) m

/-- Every machine and every reduction in World is included automatically. -/
theorem world_aux : ∃ A, World A := by
  obtain ⟨A,h⟩ := separation seeds universal (experiments fun _ ↦ coins nilKey 0)
  exact ⟨A,(make_world h (by norm_num)).1⟩


lemma with_circuits {C : ℕ → CircuitFamily}
    (h : Separation seeds universal (experiments fun i ↦ (C i).observer) δ A)
    (hd : 1/3 ≤ δ) : World A ∧ HardFor A C δ := by
  obtain ⟨hw,he⟩ := make_world h hd
  refine ⟨hw,fun i m ↦ ?_⟩
  obtain ⟨n,hn,hg⟩ := he i m
  refine ⟨n,hn,?_⟩
  rw [tally_ones A (by omega)]
  exact hg

theorem quantum_world_aux (C : ℕ → CircuitFamily) : ∃ A, World A ∧ HardFor A C (5/12) := by
  obtain ⟨A,h⟩ := separation seeds universal (experiments fun i ↦ (C i).observer)
  exact ⟨A,with_circuits h (by norm_num)⟩

end
end TruthMines.Results.BooleanOracle.Oracle.Stack
