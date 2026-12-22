module

public import TruthMines.LogicalVertexCoverSubgraph.Defs
import TruthMines.LogicalVertexCoverSubgraph.Circuit

/-!
# Refutation of Dawar–Pago–Seppelt Conjecture 11 / Conjecture 7.7

Main theorem refuting Conjecture 11 of Anuj Dawar, Benedikt Pago, and Tim Seppelt
(*Symmetric Algebraic Circuits and Homomorphism Polynomials*, ITCS 2026, LIPIcs vol. 362,
pp. 46:1–46:15, Section 3.3, p. 46:11 & Section 4 Conclusion, p. 46:12; full version
`arXiv:2502.06740v4`, March 17, 2026, Conjecture 7.7, p. 41 & Section 9 Conclusion, p. 51).
-/

@[expose] public section

namespace TruthMines.LogicalVertexCoverSubgraph

/-- **Main Theorem — Refutation of Conjecture 11 / Conjecture 7.7 of Dawar, Pago, and Seppelt
(ITCS 2026 / `arXiv:2502.06740v4`):**
There exists an explicit family `F : ℕ → ℕ → SimpleBipartiteGraph` of spanning simple
bipartite graphs (`(F n m).left = n` and `(F n m).right = m`), isolate-free together with
their bipartite complements for all `n ≥ 4` and `m ≥ 3`, such that:
1. `lvc_{n,m}(F_{n,m})` grows linearly (`n / 2 + 1 ≤ lvc_{n,m}(F_{n,m})` whenever `n ≥ 4`
   and `n / 2 + 1 ≤ m`, so `lvc_{n,m}(F_{n,m})` is unbounded);
2. For all `n, m ∈ ℕ`, `sub_{F_{n,m}, n, m}` has counting width at most `3` on `(n, m)`-vertex
   `ℚ`-edge-weighted bipartite graphs; and
3. For all `n, m ∈ ℕ`, `sub_{F_{n,m}, n, m}` is computed by an explicit rigid
   `(Sym_n × Sym_m)`-symmetric algebraic circuit `C` over `ℚ` of cubic total gate-plus-wire
   size `‖C‖ ≤ 12 * (n + m + 1) ^ 3` and quadratic maximum gate orbit size
   `maxOrb(C) ≤ (n + m + 1) ^ 2`;
in particular, `¬ LogicalVertexCoverConjecture` (all three conjectured converse implications
`(4) ⇒ (1)`, `(3) ⇒ (1)`, and `(2) ⇒ (1)` fail simultaneously). -/
theorem refute_logical_vertex_cover_conjecture :
    (∃ F : ℕ → ℕ → SimpleBipartiteGraph,
      (∀ n m : ℕ, (F n m).left = n ∧ (F n m).right = m) ∧
      (∀ n m : ℕ, 4 ≤ n → 3 ≤ m →
        (F n m).HasNoIsolatedVertices ∧ (F n m).bipComplement.HasNoIsolatedVertices) ∧
      (∀ n m : ℕ, 4 ≤ n → n / 2 + 1 ≤ m →
        n / 2 + 1 ≤ (F n m).logicalVertexCoverNum n m) ∧
      (∀ n m : ℕ, HasEdgeWeightedCountingWidthLe 3 ((F n m).subPoly n m)) ∧
      (∀ n m : ℕ,
        ∃ C : MatrixCircuit n m ℚ,
          C.IsMatrixSymmetric ∧
          C.IsRigid ∧
          C.eval = (F n m).subPoly n m ∧
          C.totalSize ≤ 12 * (n + m + 1) ^ 3 ∧
          C.maxOrb ≤ (n + m + 1) ^ 2)) ∧
    ¬ LogicalVertexCoverConjecture := by
  refine ⟨⟨counterexamplePattern,
    counterexamplePattern_dims,
    fun n m hn hm => counterexamplePattern_noIsolated hn hm,
    fun n m hn hm => counterexamplePattern_lvc_ge hn hm,
    counterexamplePattern_countingWidth,
    counterexamplePattern_circuit⟩, ?_⟩
  intro hConj
  rcases hConj counterexamplePattern with ⟨h12, h23, h34⟩
  have hP4 :
      ∃ c d : ℕ, ∀ n m : ℕ,
        ∃ C : MatrixCircuit n m ℚ,
          C.IsMatrixSymmetric ∧
          C.eval = (counterexamplePattern n m).subPoly n m ∧
          C.totalSize ≤ c * (n + m + 1) ^ d := by
    refine ⟨12, 3, fun n m => ?_⟩
    obtain ⟨C, hSym, _, hEval, hSize, _⟩ := counterexamplePattern_circuit n m
    exact ⟨C, hSym, hEval, hSize⟩
  obtain ⟨B, hB⟩ := (h12.trans (h23.trans h34)).mpr hP4
  let N : ℕ := 2 * B + 4
  have hge : N / 2 + 1 ≤ (counterexamplePattern N N).logicalVertexCoverNum N N :=
    counterexamplePattern_lvc_ge (by dsimp [N]; omega) (by dsimp [N]; omega)
  have hle : (counterexamplePattern N N).logicalVertexCoverNum N N ≤ B :=
    hB N N
  dsimp [N] at hge hle
  omega

end TruthMines.LogicalVertexCoverSubgraph
