# Disproof at `k = 5` of Voss's 1991 conjecture as stated by Ma–Ning–Zhao (`arXiv:2606.03696v1`, Section 7.2)

This directory contains a self-contained Lean 4 formalization extending the refutation in
Section 7.2 of Ma, Ning, and Zhao (*Longest cycles and Dirac-type results in highly connected
graphs*, `arXiv:2606.03696v1`; indexed by OpenAlex as *Int. Math. Res. Not. IMRN* 2026(21),
`rnag249`, `doi:10.1093/imrn/rnag249`) from `k ≥ 6` to `k = 5` (and uniformly all `k ≥ 5`), for
the component-order wording of Voss's 1991 conjecture stated there (citing H.-J. Voss, *Cycles
and Bridges in Graphs*, 1991, p. 151).

## Background, component order vs. path order, and scope

Following Veldman (1983) and Ma–Ning–Zhao (`arXiv:2606.03696v1`, Section 7.2), a cycle `C` in a
graph `G` is a **`D_ℓ`-cycle** if every connected component of `G - V(C)` has order strictly less
than `ℓ`. Section 7.2 of `arXiv:2606.03696v1` attributes the following conjecture to Voss (1991,
p. 151):

> If `G` is `k`-connected and `δ(G) ≥ r ≥ 2k`, then every longest cycle of `G` is either a
> `D_{k-1}`-cycle or has length at least `k(r - k + 2)`.

**Important scope and primary-source caveats:**
- **Primary sources not inspected:** The statement above is taken verbatim from
  `arXiv:2606.03696v1`, Section 7.2. We have not directly read Voss's 1991 monograph (p. 151), nor
  have we read the published IMRN text (`doi:10.1093/imrn/rnag249`), so we have not verified
  whether Voss's original wording uses component order or path order, or whether Section 7.2 was
  revised in the journal version.
- **Component order vs. path order (Jung's conjecture):** For `2 ≤ k ≤ 4`, a connected component
  `H` of `G - V(C)` satisfies `|V(H)| ≥ k - 1` if and only if `H` contains a path on at least
  `k - 1` vertices (every connected graph on at least `3` vertices has a `P₃`). At `k = 5`, the
  two conditions diverge for the first time, and the **only** connected graphs with `|V(H)| ≥ 4`
  and no `P₄` are stars `K_{1, m}` (`m ≥ 3`). In the Introduction of `arXiv:2606.03696v1`,
  Ma–Ning–Zhao state Jung's conjecture using the **path-order** hypothesis (`G - V(C)` contains a
  path on at least `k - 1` vertices) and report that it has been verified for `k ≤ 6` (citing
  Vumar–Jung 2005); in particular, the path-order version holds at `k = 5`. Consequently, the
  star-based counterexamples here specifically refute the **component-order** (`D_{k-1}`-cycle)
  statement in `arXiv:2606.03696v1`, Section 7.2; if Voss's original p. 151 is stated in terms of
  path order rather than component order, that statement is not refuted by stars.
- **Status reported in `arXiv:2606.03696v1`, Section 7.2:**
  - `2 ≤ k ≤ 4`: reported as proved (citing Voss 1991, p. 151; `k = 2` is Dirac's 1952 theorem).
    This positive range is cited second-hand from `arXiv:2606.03696v1` and is not formalized here.
  - `k ≥ 6`: disproved in `arXiv:2606.03696v1`, Section 7.2 via
    `K_{2k} ∨ (K_{1, 2k} ∪ 2k K₃)` at `r = 2k + 1`, which has circumference `8k < k(k + 3)` for
    `k ≥ 6` but ties `40 = 40` at `k = 5`.
  - `k = 5`: not mentioned in Section 7.2 of `arXiv:2606.03696v1` (the preprint neither addresses
    nor explicitly labels `k = 5` as open).
- **Convention invariance for `D_ℓ`:** To cover both strict (`< k - 1`) and non-strict (`≤ k - 1`)
  component-order conventions, `voss_conjecture_counterexample_all_ge_five` refutes
  `IsDlCycle C ℓ` for arbitrary `ℓ : ℕ`.

## Relation to Ma–Ning–Zhao's construction, Nagayama (2003), and results

This result is a direct modification of Ma–Ning–Zhao's own Section 7.2 construction
`K_{2k} ∨ (K_{1, 2k} ∪ 2k K₃)`: simply raising the order of the central clique `A` from `2k` to
`r - 1` (at `k = 5`, taking `a = 11` and `r = 12` instead of `a = 10` and `r = 11`, where MNZ's
graph ties `40 = 40`) already breaks the bound. For instance, `K₁₁ ∨ (K_{1, 3} ∪ 11 K₃)` is a
48-vertex counterexample at `k = 5` (`11 + 4 + 33 = 48` vertices; using `K_{1, 4}` gives 49
vertices) for a longest cycle avoiding the star. Using star components `K_{1, m}` to separate
component order from longest-path order also appears in the context of Nagayama (2003) on Fan's
conjecture for `k ≥ 5` (see the prior-art caveat below).

Here we formalize the uniform family

$$G(a, m) := K_a \vee (a + 1)\, K_{1, m}$$

on `a + (a + 1)(m + 1)` vertices (`VossVert a m` and `vossGraph a m` in
`TruthMines/Combinatorics/LongestCycles/Proof/Counterexample.lean`), where `a ≥ 1` and `m ≥ 2`. Replacing the triangles with stars ensures that
**every** cycle (not only one chosen longest cycle) avoids an entire star of arbitrary order
`m + 1`, while keeping the formalization to a single component type. We prove in Lean 4:

1. **Connectivity (`vossGraph_isKConnected`, `vossGraph_not_isKConnected_succ`)**:
   `IsKConnected (vossGraph a m) k` holds for every `k ≤ a`, and fails at `a + 1`
   (vertex connectivity equals `a`).
2. **Minimum degree (`vossGraph_minDegree`)**:
   `(vossGraph a m).minDegree = a + 1` (achieved at every leaf of every star `K_{1, m}`).
3. **Exact circumference (`vossGraph_cycle_length_le`, `vossGraph_exists_cycle_4a`, `vossGraph_circumference`)**:
   - Every cycle of length `L ≥ 4` contains a vertex of `K_a` in every block of 4 consecutive
     vertices (since no star `K_{1, m}` contains a 4-vertex path), so double-counting yields
     `L ≤ 4a`.
   - An explicit cycle visiting all `a` vertices of `K_a` and two leaves plus the center of each
     of `a` stars attains length `4a`.
   - Hence `circumference (vossGraph a m) = 4a`.
4. **Universal failure of `D_ℓ`-cycle (`vossGraph_exists_missed_star`, `vossGraph_not_isDlCycle`)**:
   - Every cycle `C` visits at least one vertex of `K_a` (stars are triangle-free and contain no
     4-vertex path), and each visited star `j` requires a distinct entry vertex in `K_a`.
   - By pigeonhole (`a < a + 1`), **every** cycle `C` of `vossGraph a m` misses at least one
     entire star `K_{1, m}` of order `m + 1`.
   - Hence every cycle fails `IsDlCycle C ℓ` whenever `ℓ ≤ m + 1`.

Taking `a = r - 1` and `m = max 2 ℓ` yields:
- **`vossConjectureAtFive_disproved : Claim.vossConjectureAtFive_disproved`** (`¬ VossConjectureAtFive`): At `k = 5, r = 12, m = 3`,
  `vossGraph 11 3` (59 vertices) is `5`-connected (in fact `11`-connected) with `minDegree = 12`,
  `circumference = 44 < 45 = 5(12 - 5 + 2)`, and every cycle misses a `K_{1, 3}` of order `4`.
- **`vossConjectureFailsForAllKGeFive : Claim.vossConjectureFailsForAllKGeFive`** (`VossConjectureFailsForAllKGeFive`): Proves
  `∀ k ≥ 5, ¬ VossConjecture k`, deduced from `voss_conjecture_counterexample_all_ge_five` (which
  holds for every `k ≥ 5`, every `r ≥ max (2k) 12`, every `ℓ : ℕ`, and every cycle `C`).

Combined with the `2 ≤ k ≤ 4` cases attributed to Voss (1991, p. 151) as reported in
`arXiv:2606.03696v1`, Section 7.2 (not verified from Voss's monograph or formalized here), this
gives a connectivity threshold of `k = 5` for the component-order statement in
`arXiv:2606.03696v1`, Section 7.2.

**Small-degree boundary (`k = 5, r ∈ {10, 11}`):** For the two remaining small-degree values
`r ∈ {10, 11}` at `k = 5` (a boundary question not stated as an open problem in the literature),
the family `K_{r-1} ∨ r K_{1, m}` has circumference `4(r - 1) = 40 = 5(11 - 3)` at `r = 11` and
`36 > 35 = 5(10 - 3)` at `r = 10`, so any counterexample for `r ∈ {10, 11}` would require a
different structure.

## Files

- `Statement.lean`: `module` specification file defining `IsKConnected`, `cycleLengths`,
  `circumference`, `offWalk` (matching `FormalConjecturesForMathlib.Combinatorics.SimpleGraph`
  and `FormalConjectures.Arxiv.«2606.03696».BondyLongestCycles`), `IsDlCycle`,
  `VossConjecture (k : ℕ)`, `VossConjectureAtFive`, `VossConjectureFailsForAllKGeFive`, and the
  closed claims
  `Claim.vossConjectureAtFive_disproved` and `Claim.vossConjectureFailsForAllKGeFive`.
- `Proof/Counterexample.lean`: `module` proof file containing the helper lemma
  `circumference_eq_of_bounds`, together with `vossGraph`, connectivity, minimum degree, exact
  circumference `4a`, universal missed-star theorem, and main parametric and concrete disproof
  theorems (`voss_conjecture_counterexample_all_ge_five`, `voss_conjecture_counterexample_k5_59`).
- `Theorem.lean`: `module` proof entry point proving the exact bijection of public theorems
  `vossConjectureAtFive_disproved : Claim.vossConjectureAtFive_disproved` and
  `vossConjectureFailsForAllKGeFive : Claim.vossConjectureFailsForAllKGeFive`.

## Verification

```sh
lake build TruthMines.Combinatorics.LongestCycles.Statement TruthMines.Combinatorics.LongestCycles.Proof.Counterexample TruthMines.Combinatorics.LongestCycles.Theorem
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Combinatorics/LongestCycles/Statement.lean TruthMines/Combinatorics/LongestCycles/Proof/Counterexample.lean TruthMines/Combinatorics/LongestCycles/Theorem.lean
```

## Prior-art check

Two 8-venue prior-art checks (`upstream_prs_issues`, `github_issues`, `github_repositories`,
`github_code`, `palomar`, `lefttosolve`, `arxiv`, `openalex`, all 8/8 `ok`, covering both
`2606.03696` and plain non-LaTeX queries `Voss conjecture longest cycle`, `Veldman longest cycle`,
`D_4-cycle`, `Voss Cycles and Bridges in Graphs 151`, plus web and OpenAlex citation searches on
2026-12-01) found no prior note extending Ma–Ning–Zhao's Section 7.2 refutation to `k = 5`.
Specifically checked and distinguished:
- `arXiv:2606.03696v1` Section 7.2 proves the refutation only for `k ≥ 6` (as noted above, the
  published IMRN text was not read directly, so it is unverified whether Section 7.2 was revised).
- `arXiv:2609.20724` (the sole work citing `doi:10.1093/imrn/rnag249` in OpenAlex as of
  2026-12-01) does not discuss Voss's conjecture.
- `arXiv:2509.06345` (Ma–Xu) concerns a different 1991 conjecture of Voss on tree-like bridges,
  and `arXiv:2607.15501` (Chen–Ning) concerns Voss's 1991 conjectures on chords of cycles in
  `k`-critical graphs (Voss 1991, pp. 168–169).
- **Caveat on Nagayama (2003):** `arXiv:2606.03696v1` Section 7.1 cites T. Nagayama (*SUT J.
  Math.* 39(2), 2003, 225–250, `doi:10.55937/sut/1078825021`) as showing that Fan's (1990)
  average-degree conjecture is false for every `k ≥ 5` (using star components). We inspected
  Nagayama's abstract via OpenAlex (which treats locally longest cycles and average degree of `H`)
  but did not obtain the full PDF, so we cannot rule out from first-hand reading whether any
  counterexample in Nagayama (2003) also satisfies the global hypotheses (`k`-connected,
  `δ(G) ≥ r ≥ 2k`, global longest cycle) of `arXiv:2606.03696v1`, Section 7.2.
