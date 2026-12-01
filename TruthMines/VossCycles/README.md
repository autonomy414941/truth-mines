# Disproof of Voss's 1991 Conjecture at `k = 5` (and All `k ≥ 5`)

This directory contains a self-contained Lean 4 formalization disproving the `k = 5` case (and
uniformly all `k ≥ 5`) of Voss's 1991 conjecture on `D_{k-1}`-cycles and longest cycles, as stated
in Section 7.2 of Ma, Ning, and Zhao (*Longest cycles and Dirac-type results in highly connected
graphs*, `arXiv:2606.03696v1`; indexed by OpenAlex as *Int. Math. Res. Not. IMRN* 2026(21),
`rnag249`, `doi:10.1093/imrn/rnag249`), citing H.-J. Voss, *Cycles and Bridges in Graphs* (1991),
p. 151.

## Background and scope

Following Veldman (1983) and Ma–Ning–Zhao (`arXiv:2606.03696v1`, Section 7.2), a cycle `C` in a
graph `G` is a **`D_ℓ`-cycle** if every connected component of `G - V(C)` has order strictly less
than `ℓ`. Voss (1991, p. 151) conjectured:

> If `G` is `k`-connected and `δ(G) ≥ r ≥ 2k`, then every longest cycle of `G` is either a
> `D_{k-1}`-cycle or has length at least `k(r - k + 2)`.

*Note on primary sources:* The statement above is taken verbatim from `arXiv:2606.03696v1`,
Section 7.2. We did not directly read either Voss's 1991 monograph (p. 151) or the published IMRN
text (`doi:10.1093/imrn/rnag249`). To be invariant to strict (`< k - 1`) versus non-strict
(`≤ k - 1`) conventions for `D_ℓ`-cycles, our general theorem
`voss_conjecture_counterexample_all_ge_five` refutes `IsDlCycle C ℓ` for arbitrary `ℓ : ℕ`.

Status reported in `arXiv:2606.03696v1`, Section 7.2:
- `2 ≤ k ≤ 4`: stated as proved (citing Voss 1991, p. 151; `k = 2` is Dirac's 1952 theorem).
  This positive range is cited second-hand from `arXiv:2606.03696v1` and is not formalized here.
- `k ≥ 6`: disproved in `arXiv:2606.03696v1`, Section 7.2 via
  `K_{2k} ∨ (K_{1, 2k} ∪ 2k K₃)` at `r = 2k + 1`, which has circumference `8k < k(k + 3)` for
  `k ≥ 6` but ties `40 = 40` at `k = 5`.
- `k = 5`: falls outside the scope of the theorem in `arXiv:2606.03696v1`, Section 7.2 (the
  preprint proves only `k ≥ 6` and does not explicitly state whether `k = 5` is open).

## Relation to Ma–Ning–Zhao's construction and results

Merely raising the central clique order in Ma–Ning–Zhao's own construction from `2k = 10` to
`a = r - 1 = 11` (`r = 12`) already gives a 48-vertex counterexample at `k = 5`
(`K₁₁ ∨ (K_{1, 4} ∪ 11 K₃)` for a longest cycle avoiding the star). Here we formalize the closely
related uniform family

$$G(a, m) := K_a \vee (a + 1)\, K_{1, m}$$

on `a + (a + 1)(m + 1)` vertices (`VossVert a m` and `vossGraph a m` in
`Counterexample.lean`), where `a ≥ 1` and `m ≥ 2`. Replacing the triangles with stars ensures that
**every** cycle (not only a chosen longest cycle) avoids an entire star of arbitrary order `m + 1`,
while keeping the formalization to a single component type. We prove in Lean 4:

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
- **`vossConjectureAtFive_disproved : ¬ VossConjectureAtFive`**: At `k = 5, r = 12, m = 3`,
  `vossGraph 11 3` (59 vertices) is `5`-connected (in fact `11`-connected) with `minDegree = 12`,
  `circumference = 44 < 45 = 5(12 - 5 + 2)`, and every cycle misses a `K_{1, 3}` of order `4`.
- **`vossConjectureFailsForAllKGeFive_proved : VossConjectureFailsForAllKGeFive`**: Proves
  `∀ k ≥ 5, ¬ VossConjecture k`, deduced from `voss_conjecture_counterexample_all_ge_five` (which
  holds for every `k ≥ 5`, every `r ≥ max (2k) 12`, every `ℓ : ℕ`, and every cycle `C`).

Combined with the `2 ≤ k ≤ 4` result attributed to Voss (1991, p. 151) in `arXiv:2606.03696v1`
(not formalized here), the connectivity threshold for Voss's conjecture is `k = 5`.

## Files

- `Defs.lean`: `IsKConnected`, `cycleLengths`, `circumference`, `offWalk` (matching
  `FormalConjecturesForMathlib.Combinatorics.SimpleGraph` and
  `FormalConjectures.Arxiv.«2606.03696».BondyLongestCycles`), and `IsDlCycle`.
- `Counterexample.lean`: `vossGraph`, connectivity, minimum degree, exact circumference `4a`,
  universal missed-star theorem, and main parametric and concrete disproof theorems.
- `Questions.lean`: `VossConjecture (k : ℕ)` together with `@[open_question]` declarations
  `VossConjectureAtFive` (settled as `false`), `VossConjectureFailsForAllKGeFive` (settled as
  `true`), and `VossConjectureAtFiveSmallR` (a boundary question formulated here for
  `k = 5, r ∈ {10, 11}`, not an open problem from the literature).

## Prior-art check

Two 8-venue prior-art checks (`upstream_prs_issues`, `github_issues`, `github_repositories`,
`github_code`, `palomar`, `lefttosolve`, `arxiv`, `openalex`, all 8/8 `ok`, covering both
`2606.03696` and plain non-LaTeX queries `Voss conjecture longest cycle`, `Veldman longest cycle`,
`D_4-cycle`, `Voss Cycles and Bridges in Graphs 151`, plus web and OpenAlex citation searches on
2026-12-01) found no prior counterexample to Voss's 1991 `D_{k-1}`-cycle conjecture at `k = 5`.
Specifically checked and distinguished:
- `arXiv:2606.03696v1` Section 7.2 proves the refutation only for `k ≥ 6` (as noted above, the
  published IMRN text was not read directly).
- `arXiv:2609.20724` (the sole work citing `doi:10.1093/imrn/rnag249` in OpenAlex as of
  2026-12-01) does not discuss Voss's conjecture.
- `arXiv:2509.06345` (Ma–Xu) concerns a different 1991 conjecture of Voss on tree-like bridges,
  and `arXiv:2607.15501` (Chen–Ning) concerns Voss's 1991 conjectures on chords of cycles in
  `k`-critical graphs (Voss 1991, pp. 168–169).
- **Caveat on Nagayama (2003):** `arXiv:2606.03696v1` Section 7.1 cites T. Nagayama (*SUT J.
  Math.* 39(2), 2003, 225–250, `doi:10.55937/sut/1078825021`) as showing that Fan's (1990)
  average-degree conjecture is false for every `k ≥ 5`. We inspected Nagayama's abstract via
  OpenAlex (which treats locally longest cycles and average degree of `H`) but did not obtain the
  full PDF, so we cannot rule out from first-hand reading whether any counterexample in Nagayama
  (2003) also satisfies Voss's global hypotheses (`k`-connected, `δ(G) ≥ r ≥ 2k`, global longest
  cycle).
