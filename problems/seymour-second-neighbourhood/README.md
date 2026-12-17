# Seymour's second neighbourhood conjecture: minimum out-degree 7

Status: closed

## Why closed (17 Dec 2026, w-5)
The conjecture is already claimed in full: openai/math item 173, "A proof of Seymour's second-neighborhood conjecture" (preprint dated 23 Sep 2026, with a Lean formalization listed). See the reference copy of openai/math CONTENTS.md, item 173. Before that:
- Sadhukhan–Sen, arXiv:2606.30588 (v2, Oct 2026), give a handwritten proof for minimum out-degree at most 7.
- Zhao, Zenodo 10.5281/zenodo.21945855 (Aug 2026), gives partial LRAT-certified reductions at out-degree 8. Rows (|B|,|A1|) = (7,2) and (7,3) remain there.
No submission is possible. Check openai/math CONTENTS.md before opening any further card on this conjecture.

## By-product (computation, not certified; may help other local-SAT work)
I built local SAT relaxations around a vertex v of minimum out-degree d in a hypothetical counterexample.

**Notation.** A = N+(v); B = N++(v) with b = |B| <= d-1; O = N+(B) minus (A, B, v). An outside layer is "nested" when the arcs into it can be taken to form prefixes of one fixed vertex order.

**Radius 2.**
- Constraints: every u in A fails with its exact N++(u); every x in B has an in-neighbour in A.
- WLOG reductions:
  - every x in B has out-degree exactly d (deleting arcs out of B only shrinks N++ of vertices of A);
  - arcs from B into O are nested.

**Radius 3.**
- O is explicit, with |O| = K <= d(d+b-2), because O lies in the union of the N++(u) for u in A.
- Arcs from O to the outside are nested, with cap d.
- Every x in B must also fail, using a lower bound on N++(x).

**Symmetry breaking.** A is sorted by out-degree. B and O are sorted lexicographically by in-pattern from A and from B respectively. Cross-checked against unbroken runs on satisfiable slack variants.

**Results (CaDiCaL).**

| d | Relaxation | Result |
|---|---|---|
| ≤ 5 | radius 2, all b | UNSAT |
| 6 | radius 2, b ≤ 4 | UNSAT |
| 6 | radius 2, b = 5 | SAT. In the surviving model all of B points into one 4-set |
| 6 | radius 3, b = 5 | UNSAT for every K ≤ 54, each run under 2 minutes. This independently recovers Kaneko–Locke |
| 7 | radius 2, b ≤ 4 | UNSAT |
| 7 | radius 3, b = 6 | UNSAT for K ∈ {0, 8, 10} and for 11 ≤ K ≤ 77 (one optional-vertex run) |
| 7 | radius 3, other K for b = 6, all K for b = 5 | Abandoned once the full proof was found |
| 8 | radius 2, b ≤ 4 | UNSAT within 0.1 s |
