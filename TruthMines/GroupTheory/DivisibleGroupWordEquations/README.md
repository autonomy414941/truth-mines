# Universal word equations in uniquely divisible groups

A word $w(X,A)$ in the letters $X$ and $A$ is totally decomposable if it is generated from
$X$ by prepending $A$, appending $A$, and the block operation $v\mapsto(vA^k)^{r-1}v$ with
$k\ge 0$ and $r\ge 2$. Hillar, Levine and Rhea (Bull. Lond. Math. Soc. 45 (2013), 61–79,
Conjecture 1.4) conjectured that total decomposability is equivalent to universal solvability
of $w(X,A)=B$ in uniquely divisible groups.

`hillar_levine_rhea_tfae` proves that the following are equivalent for every word, in every
universe:

1. $w$ is totally decomposable.
2. In every uniquely divisible group, $w(X,A)=B$ has exactly one solution for all $A,B$.
3. In every uniquely divisible group, $w(X,A)=B$ has a solution for all $A,B$.
4. In every uniquely divisible metabelian group, $w(X,A)=B$ has a solution for all $A,B$.
5. One radical expression in $A$ and $B$ solves $w(X,A)=B$ in every uniquely divisible group.
6. $w(X,A)=B$ is solvable in the free uniquely divisible group on $A$ and $B$.

`metabelian_counterexample_of_not_totallyDecomposable` gives the explicit witness: the group
`Multiplicative ℚ` when $X$ does not occur in $w$, and otherwise a semidirect product
$\mathbb{C}\rtimes_\chi\mathbb{Q}^2$.

## Modules

- `TruthMines/GroupTheory/DivisibleGroupWordEquations/Statement.lean`: Declares the definitions and
  both claims (`Claim.hillarLevineRheaConjecture` and `Claim.nonDecomposableMetabelianObstruction`).
- `TruthMines/GroupTheory/DivisibleGroupWordEquations/Proof/WordEquations.lean`: Complete kernel
  proof of the six-way equivalence and the explicit metabelian counterexample construction.
- `TruthMines/GroupTheory/DivisibleGroupWordEquations/Theorem.lean`: Concept gateway proving both
  public claims (`hillarLevineRheaConjecture` and `nonDecomposableMetabelianObstruction`).
- Landmark record: [landmarks/divisible-group-word-equations.json](../../../landmarks/divisible-group-word-equations.json).

## Proof

`lemma1_metabelian_zero_obstruction` turns a complex zero $(s,t)$ of the word polynomial
$\sum_i x^i y^{a_i}$ with $s,t$ multiplicatively independent into a metabelian
counterexample. Otherwise, specializing $y$ at a real transcendental number forces a
factorization of the word polynomial. `lemma2_lower_face_support` shows that the factors have
nonnegative slopes and $\{0,1\}$ coefficients whose supports tile $[0,n)$ as a direct sum.
`exists_mixedRadixSystem` decomposes such a tiling into a mixed-radix system, and
`isTotallyDecomposable_wordOfHeights_of_slope_tiling` rebuilds the word from it by the
Hillar–Levine–Rhea operations.

## Verification

From the repository root, build and audit the concept with

```sh
lake build TruthMines.GroupTheory.DivisibleGroupWordEquations.Theorem
python3 tools/verify_lean.py --compiled --require-compiled \
  TruthMines/GroupTheory/DivisibleGroupWordEquations/Statement.lean \
  TruthMines/GroupTheory/DivisibleGroupWordEquations/Theorem.lean \
  TruthMines/GroupTheory/DivisibleGroupWordEquations/Proof/WordEquations.lean
python3 tools/check_concepts.py
```

## Consolidation Note

Original formalization by `tomato414941` (`TruthMines/DivisibleGroupWordEquations/`), consolidated
into `TruthMines/Results/DivisibleGroupWordEquations/` in PR #1468, and migrated to the concept
layout at `TruthMines/GroupTheory/DivisibleGroupWordEquations/`.
