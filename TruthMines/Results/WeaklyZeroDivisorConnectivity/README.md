# Vertex Connectivity of Weakly Zero-Divisor Graphs of Commutative Rings

This directory formalizes the complete resolution of **both** open problems (Problem 5.1 and Problem 5.2, for rings with nonempty vertex set `Z(R)* ≠ ∅`) from Mohd Shariq and Jitender Kumar, *On the vertex connectivity of the weakly zero-divisor graph of commutative rings* (`arXiv:2609.02103`), together with the universal complete-multipartite structure theorem and exact prime-ideal field-localization classification of `WΓ(R)` for every commutative ring `R` with identity and `Z(R)* ≠ ∅`. Every proof uses standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no `native_decide`.

## Source problems and prior literature

For a commutative ring `R` with identity, the weakly zero-divisor graph `WΓ(R)` has vertex set `Z(R)*` consisting of all nonzero zero-divisors of `R`, with distinct vertices `x` and `y` adjacent iff there exist nonzero elements `w ∈ ann(x)` and `z ∈ ann(y)` such that `w * z = 0`. In prior literature:

- Nikmehr, Azadi, and Nikandish (*Rev. Un. Mat. Argentina* **62**(1), 2021, Theorem 2.2) introduced `WΓ(R)` and proved that it is connected with diameter at most `2` whenever `Z(R)* ≠ ∅`, and characterized when `WΓ(R)` is complete for Artinian rings (Theorem 2.6).
- Shylla, Mawiong, and Kharbhih (`arXiv:2605.24640`, Theorem 3.2) described the complete multipartite structure of `WΓ(R)` for finite commutative rings via local-ring decompositions.
- Shariq and Kumar (`arXiv:2609.02103`) established `κ(WΓ(R)) = δ(WΓ(R))` for Artinian commutative rings and for reduced commutative rings with finitely many minimal prime ideals, leaving open:

- **Problem 5.1 (`arXiv:2609.02103`)**: Let `R` be a reduced commutative ring with infinitely many minimal prime ideals. Does `κ(WΓ(R)) = δ(WΓ(R))` hold?
- **Problem 5.2 (`arXiv:2609.02103`)**: Classify all non-Artinian commutative rings `R` such that `κ(WΓ(R)) = δ(WΓ(R))`.

We settle both problems (universe-polymorphic `R : Type*` in `Main.lean`; instantiated at `R : Type` in `Statement.lean` / `Solution.lean`) by proving the stronger universal theorem that **for every commutative ring `R` with identity and `Z(R)* ≠ ∅`** (every reduced ring with infinitely many minimal primes automatically satisfies `Z(R)* ≠ ∅`, while integral domains such as `ℤ` and the zero ring have empty `Z(R)*`, where `WΓ(R)` is the empty graph whose `κ` and `δ` are not specified in `arXiv:2609.02103`), `WΓ(R)` is a complete multipartite graph satisfying `κ(WΓ(R)) = δ(WΓ(R))` as cardinals, and its inclusion-minimal cut-sets are classified exactly by minimal prime ideals whose localization is a field. Note that Section 2 of `arXiv:2609.02103` builds inclusion-minimality directly into its definition of "cut-set"; `vertexConnectivity_eq_iInf_isMinimalCutSet_of_completeMultipartite` confirms that for every non-complete complete multipartite graph (hence every non-complete `WΓ(R)`), the infimum over all separating sets (`IsCutSet`) equals the infimum over inclusion-minimal cut-sets (`IsMinimalCutSet`).

## Proof architecture

1. **Complete-multipartite structure (`WeaklyZeroDivisorGraph.lean`)**:
   - Defines `IsNonzeroZeroDivisor`, `NonzeroZeroDivisor`, `weaklyZeroDivisorGraph R`, and the non-adjacency relation `nonAdjRel R`.
   - Proves `nonAdjRel_equivalence`: non-adjacency is an equivalence relation on `Z(R)*` for every commutative ring `R` — if `w ∈ ann(x)*`, `t ∈ ann(z)*`, `w * t = 0`, and `s ∈ ann(y)*` with `¬ Adj x y`, then `w * s ∈ ann(y)*` annihilates `t`, forcing `Adj y z`.
   - Proves `exists_adj_of_nontrivial`: whenever `Z(R)*` has at least two elements, `WΓ(R)` has at least one edge.
2. **Cardinal connectivity of complete multipartite graphs (`CompleteMultipartiteConnectivity.lean`)**:
   - Defines `vertexDegree`, `minDegree`, `IsCutSet`, `IsMinimalCutSet`, and `vertexConnectivity` for any simple graph `G : SimpleGraph V`.
   - Verifies the complete-graph convention (`vertexConnectivity_top_eq_of_fintype` gives `Fintype.card V - 1`; `vertexConnectivity_top_eq_of_infinite` gives `#V`).
   - Proves `isMinimalCutSet_iff_of_completeMultipartite` and `vertexConnectivity_eq_iInf_isMinimalCutSet_of_completeMultipartite`: every cut-set contains `G.neighborSet u` for some vertex `u` in a non-singleton part, so the minimal cut-sets are precisely these neighbor sets.
   - Proves `vertexConnectivity_eq_minDegree_of_completeMultipartite`: for every nonempty complete multipartite graph, `vertexConnectivity G = minDegree G` as cardinals (handling universal vertices via an explicit swap injection into their neighbor sets).
3. **Prime-ideal field-localization classification (`PrimeIdealClassification.lean`)**:
   - For every non-universal vertex `x ∈ Z(R)*`, proves `annNonzero_mul_mem` (`annNonzero x` is multiplicatively closed) and constructs the minimal prime ideal `primeIdealOfNonUniversal x := { a : R | ∃ r ∈ annNonzero x, a * r = 0 }`.
   - Characterizes `IsField (Localization.AtPrime P)` (`isField_localization_atPrime_iff`) and proves `IsField (Localization.AtPrime P)` holds for `P = primeIdealOfNonUniversal x`, whence `P ∈ minimalPrimes R`.
   - Proves `nonAdjClass_eq_primeZeroDivisorClass` and its converse/uniqueness (`primeIdealOfNonUniversal_eq_of_isField_localization`, `primeZeroDivisorClass_eq_nonAdjClass`): the non-singleton parts of `WΓ(R)` correspond bijectively to minimal prime ideals `P` with field localization and nontrivial `primeZeroDivisorClass P := { w ∈ Z(R)* | ann(w) ∩ P = {0} }`.
   - Deduces `isMinimalCutSet_weaklyZeroDivisorGraph_iff` and `weaklyZeroDivisorGraph_eq_top_iff`, plus `nonempty_nonzeroZeroDivisor_of_infinite_minimalPrimes` showing `Z(R)* ≠ ∅` holds automatically whenever `(minimalPrimes R).Infinite`.
4. **Main theorems and public claims (`Main.lean`, `Statement.lean` / `Solution.lean`)**:
   - Exports `weaklyZeroDivisorGraph_connected`, `weaklyZeroDivisorGraph_vertexConnectivity_eq_minDegree`, `reduced_infiniteMinimalPrimes_connectivity_eq_minDegree`, `nonArtinian_connectivity_eq_minDegree`, and `weaklyZeroDivisorGraph_completeMultipartite_and_cutSets`.
   - Declares all seven headline `Claim.*` propositions in `Statement.lean` and proves the matching public theorems in `Solution.lean` (including `reducedInfiniteMinimalPrimesWeaklyZeroDivisorConnectivity` and `arbitraryCommRingWeaklyZeroDivisorConnectivityClassification`).

## File inventory

- `WeaklyZeroDivisorGraph.lean`: definition of `weaklyZeroDivisorGraph R`, `nonAdjRel_equivalence`, `nonAdjSetoid`, and `exists_adj_of_nontrivial`.
- `CompleteMultipartiteConnectivity.lean`: cardinal `vertexDegree`, `minDegree`, `IsCutSet`, `IsMinimalCutSet`, `vertexConnectivity`, complete-graph evaluations, `isMinimalCutSet_iff_of_completeMultipartite`, `vertexConnectivity_eq_minDegree_of_completeMultipartite`, and `connected_of_completeMultipartite`.
- `PrimeIdealClassification.lean`: `primeIdealOfNonUniversal`, `isField_localization_atPrime_iff`, `primeZeroDivisorClass`, `isMinimalCutSet_weaklyZeroDivisorGraph_iff`, `weaklyZeroDivisorGraph_eq_top_iff`, and `nonempty_nonzeroZeroDivisor_of_infinite_minimalPrimes`.
- `Main.lean`: universal connectivity theorem, explicit Problem 5.1 and Problem 5.2 corollaries, and bundled classification theorem.
- `Statement.lean` / `Solution.lean`: declares all seven headline `Claim.*` propositions (including `Claim.reducedInfiniteMinimalPrimesWeaklyZeroDivisorConnectivity` and `Claim.arbitraryCommRingWeaklyZeroDivisorConnectivityClassification`) and proves their matching public theorems.

## Verification commands

Run these commands from the repository root:

```bash
lake build TruthMines.Results.WeaklyZeroDivisorConnectivity.Solution
python3 -B tools/verify_lean.py --compiled --json TruthMines/Results/WeaklyZeroDivisorConnectivity/*.lean
```
