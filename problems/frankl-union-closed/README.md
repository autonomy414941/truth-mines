# Frankl's union-closed sets conjecture (exact 1/2 bound)

Status: parked

Does every finite union-closed family of sets (not consisting solely of the empty set) contain an element belonging to at least half of the sets? Equivalently, in every finite lattice $L$ with $|L| \ge 2$, does there exist a join-irreducible element $q \in J(L)$ with $2 |\uparrow_L q| \le |L|$ (Poonen 1992; Reinhold 2000; West's generator formulation)?

## Existing Draft PR & Verified Progress

* **Open Draft PR.** [Draft PR #455](https://github.com/tomato414941/truth-mines/pull/455) (branch `frankl-union-closed`, last updated 2026-12-15, 19 files, `TruthMines/UnionClosed/` + `certificates/frankl-union-closed/`).
* **Lean (`0 sorry`, `0 native_decide`).** Formalizes the exact half-size partition identity, multiplicity-bounded cross-filter witness covers, the two-way Poonen–Reinhold set-family bridge (`BoundaryCover.lean`), and a strong-induction equivalence (`MinimalCounterexample.lean`) splitting an antimatroid at a fixed atom into the avoiding family $B$ and contraction family $C$. Targets exact $1/2$ bounds in join-distributive (antimatroid) and general upper semimodular lattices, distinct from the approximate entropy bounds in `TruthMines/ApproxUnionClosed`.
* **Computation.** `certificates/frankl-union-closed/verify.py` evaluates `PartialOuterRefuter` examples at $M = 16$ and $M = 17$, clarifying the scope of bilateral half-frequency vs. combined sum-slack conditions.

## Remaining Gaps & Review Risks

* **Core open gap (argument).** Proving the existence of an inner candidate whose combined occurrence count across $B$ and $C$ is at most half when all outer join-irreducible candidates fail.
* **Early Draft Feedback risks (static review on `fd146a17ac44`).**
  1. `MaximalHCSumSlack-12` (`verify.py`) refutes arbitrary maximal-candidate selection, but does not satisfy the residual condition in `MinimalCounterexample.lean` (the outer generator `{2}` already achieves $2 u_C(\{2\}) = 258 \le 298$); whether maximal-candidate selection fails inside the residual class remains unchecked.
  2. The $M = 17$ counterexample has a new outer generator already at $\le 1/2$ in the contraction family alone, so it does not by itself rule out restricting candidates to $H_B$ inside the residual class.

## Handoff

Parked after going inactive on 2026-12-15. Resume by inspecting Draft PR #455 and addressing the inner-candidate existence gap (or testing a genuinely different exact-$1/2$ approach on the residual class).
