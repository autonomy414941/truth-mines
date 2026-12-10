# Algebraic-to-Boolean Quotient-Ring and Extended-Formulation Barriers for P vs NP

This directory formalizes machine-checked complexity obstructions explaining why two major 2026 lines of attack on the Millennium Prize **P versus NP** problem fail to collapse or separate $\mathrm{P}$ and $\mathrm{NP}$ without fundamentally new non-quotient / non-projection ingredients:

1. **Algebraic-to-Boolean Quotient-Ring and Multilinearization Barrier (`AlgebraicToBooleanBarrier.lean`)**:
   Following the November 2026 proof of $\mathrm{VNP} \not\subseteq \overline{\mathrm{VP}}$ over all fields (`hexagon:2611.00954v1`), proves why formal-polynomial tensor-cut and evaluation-matrix rank lower bounds over $\mathbb{F}_2$ do not transfer directly to Boolean circuits ($\mathrm{NP} \not\subseteq \mathrm{P/poly}$):
   - `permanent_eq_det_of_two_eq_zero`, `permanent_eq_det_zmod_two`, and `permanent_eq_det_mvPolynomial_zmod_two`: proves $\operatorname{perm}(M) = \det(M)$ over every commutative ring $R$ with $2 = 0$, including both $\mathbb{F}_2$ and $\mathbb{F}_2[x_1,\dots,x_n]$.
   - `evalBool_add_idealCombination`, `evalBool_multilinearInterpolant`, and `exists_same_evalBool_totalDegree_gt`: proves that every Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$ has an explicit multilinear polynomial interpolant while admitting formal representatives in the same Boolean coset modulo $(X_i^2 - X_i)$ of arbitrarily high total degree.
   - `bipartiteEqualityMatrix_eq_one` and `bipartiteEqualityMatrix_det_eq_one`: proves that the $m$-factor product $\prod_{i=1}^m (1 + x_i + y_i)$ over $\mathbb{F}_2$ realizes the $2^m \times 2^m$ identity bipartite evaluation matrix ($\det = 1$, full rank $2^m$), showing that any Boolean-quotient-invariant matrix-rank complexity measure across a variable partition already reaches maximum exponential value $2^m$ on linear-size formulas.

2. **Yannakakis Nonnegative-Factorization and Fooling-Set Barrier for Linear / Multicommodity-Flow Polytope Lifts (`YannakakisExtensionBarrier.lean`)**:
   Addresses June/October 2026 pedigree-polytope multicommodity-flow $\mathrm{P} = \mathrm{NP}$ claims (`arXiv:2606.03194`, `arXiv:2610.15914`):
   - `slackMatrix_hasNonnegFactorization_of_farkasLift`: proves that every linear or multicommodity-flow feasibility characterization $\{y \mid E(y) = 0 \land \forall k \in K,\, C_k(y) \ge 0\}$ projecting onto a polytope $P$ with nonnegative Farkas multipliers certifying the facet slacks of $P$ induces an explicit nonnegative factorization of `polytopeSlackMatrix` through $K$.
   - `hasNonnegFactorization_of_nonnegBimult`: proves monotonicity of nonnegative factorizations under nonnegative left-right slack pullbacks $S_2 = L S_1 R$ (capturing affine projections $P_1 \twoheadrightarrow P_2$ such as pedigree polytopes projecting onto $\mathrm{STSP}_n$ or correlation polytopes).
   - `foolingSet_card_le_of_hasNonnegFactorization` and `projected_foolingSet_le_mcf_constraints`: proves unconditionally that an $r$-element fooling set in a projected slack matrix $S_2$ forces $r \le |K|$, ruling out polynomial-size fixed-constraint MCF characterizations whenever the projected polytope has a superpolynomial fooling set or nonnegative rank.

Every proof compiles under pure-kernel Lean 4 (`-DwarningAsError=true -DautoImplicit=false`) using standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero `native_decide`.

## Verification commands

```bash
lake build TruthMines.PvsNPBarriers.Questions
python3 -B tools/verify_lean.py --standalone TruthMines/PvsNPBarriers/*.lean
python3 -B tools/check_records.py experiments/p-vs-np-barriers TruthMines/PvsNPBarriers/Questions.lean
```
