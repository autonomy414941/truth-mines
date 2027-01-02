# Linear alternating label counts in ultra-formal pseudo-rotations

An ultra-formal pseudo-rotation ([Çineli, Ginzburg, and Gürel, *On the Hofer–Zehnder conjecture for Reeb flows without symmetry*, arXiv:2611.17542v1](https://arxiv.org/abs/2611.17542), Definition 5.1) consists of disjoint finite sets $X, Y \subset \mathbb{R}_{>0}$ whose union $\mathcal{U} = X \cup Y$ satisfies:

- **(I)** for all distinct $u, v \in \mathcal{U}$, $u / v \notin \mathbb{Q}$;
- **(P)** for every $z \in \mathcal{U}$, the partner set $\mathcal{W}_z = (\mathcal{U} \setminus \{z\}) \cup \{-y/2 \mid y \in Y,\ y \ne z\}$ contains at least $|Y|$ pairwise disjoint $2$-element subsets $\{a, b\}$ with $a + b \in \mathbb{Z} z$.

By Theorem 5.2 of Çineli–Ginzburg–Gürel, adding the normalization condition **(N)** $\sum_{x \in X} x + \frac{1}{2}\sum_{y \in Y} y = \frac{1}{2}$ characterizes reciprocals of mean indices of closed orbits in formal symplectic pseudo-rotations (with $X$ encoding non-alternating orbits and $Y$ encoding alternating orbits). Theorem 5.4 proves $|Y| \le \max(0, |X| - 3)$, while Section 6.3.2 constructs examples with $|X| = 2((q+1)^q - 1)$ for $q = |Y| \ge 3$, leaving the minimal size of $|X|$ as a function of $q$ open in Remark 6.4.

This concept (`TruthMines/Dynamics/LinearAlternatingPseudoRotations/Proof/Main.lean`) kernel-checks both sides of the linear growth law $Q(n) = \Theta(n)$ for the extremal function `maxAlternatingCount n` ($Q(n) = \max \{|Y| : \exists (X, Y),\ |X| = n\}$):

- `ultraFormalPseudoRotation_add_three_le` and `ultraFormalPseudoRotation_card_le` formalize Lemmas 6.1 and 6.2 and the three-step inductive argument of Theorem 5.4, proving $|Y| + 3 \le |X|$ whenever $|Y| \ge 1$ (so $|Y| \le |X| - 3$ for all $(X, Y)$).
- `IsUltraFormalPseudoRotation.exists_normalized` proves positive scaling invariance of `(I)` and `(P)`, invariance of the rational rank $\dim_{\mathbb{Q}} \operatorname{span}_{\mathbb{Q}}(X \cup Y)$, and rescaling to satisfy condition `(N)`.
- `exists_twoRow_ultraFormalPseudoRotation` and `exists_normalized_rankTwo_ultraFormalPseudoRotation` formalize the two-row lattice construction on $(r, k) \mapsto r + k\sqrt{2}$ ($r \in \{1, 2\}$): for every $q \ge 1$ and $n \ge 11q + 4$, there exists a normalized ultra-formal pseudo-rotation $(X, Y)$ with $|X| = n$, $|Y| = q$, rational rank $2$, and all matching multipliers in $\{1, 2\}$.
- `maxAlternatingCount_bounds` combines the $q = 0$ baseline (`exists_zero_alternating`), the two-row construction, and Theorem 5.4 to prove $\lfloor (n - 4) / 11 \rfloor \le Q(n) \le n - 3$ for every $n \ge 4$.

## Modules

- [`Statement.lean`](Statement.lean): Declares the transparent definitions and all five closed `Claim.*` propositions (including `Claim.linearlyManyNonAlternatingLabelsSuffice`, settled with $C = 15$).
- [`Proof/Main.lean`](Proof/Main.lean): Complete kernel proof of the upper bound, the two-row rational-rank-two construction, normalization, and the two-sided linear growth law.
- [`Theorem.lean`](Theorem.lean): Concept gateway proving all five `Claim.*` propositions in 1-to-1 bijection.
- Landmark record: [landmarks/linear-alternating-pseudo-rotations.json](../../../landmarks/linear-alternating-pseudo-rotations.json).

## Proof

For the upper bound, `cgg_lemma_6_1` and `cgg_lemma_6_2` restrict irrational-ratio matched pairs inside $\mathcal{W}_z$ to avoid parallel rays and cross-sign positive multiples of $z$, forcing an outermost label $z \in \mathcal{U}$ to leave at least two unmatched positive labels (`|X| ≥ |Y| + 1`), then ruling out $|X| = |Y| + 1$ and $|X| = |Y| + 2$ by counting negative half-labels paired across the second-largest element of $\mathcal{U}$.

For the lower bound, `nonAltPts` and `altPts` place $Y = \{2 + 2j\sqrt{2} \mid j \in J\}$ on a central block $J = [a, a + q - 1]$ above the odd endpoint $M \in \{n - 1, n - 2\}$, augment the second row by $J$ and $M + J$ (plus $M$ when $n$ is odd), and delete the $2q$ parallel-ray holes $H = \{k/2 \mid k \in \text{upperIdx},\ k \text{ even}\}$ from $\{0, \dots, M\}$ on the first row. `survFirstRowIdx_card_ge_q` and `twoRow_hasUnitOrDoubleMatchedPairs` verify `q` pairwise disjoint $\{1, 2\}$-matched pairs for every interior and near-endpoint target.

The optimal linear coefficient and realization by actual Reeb flows stay open.

## Verification

From the repository root, build and audit the concept with:

```sh
lake build TruthMines.Dynamics.LinearAlternatingPseudoRotations.Theorem
python3 tools/verify_lean.py --compiled --require-compiled \
  TruthMines/Dynamics/LinearAlternatingPseudoRotations/Statement.lean \
  TruthMines/Dynamics/LinearAlternatingPseudoRotations/Theorem.lean \
  TruthMines/Dynamics/LinearAlternatingPseudoRotations/Proof/Main.lean
python3 tools/check_concepts.py
```

## Consolidation Note

Original formalization by `tomato414941` (`TruthMines/LinearAlternatingPseudoRotations/`), consolidated into `TruthMines/Results/LinearAlternatingPseudoRotations/` in PR #1454, and migrated to the concept layout at `TruthMines/Dynamics/LinearAlternatingPseudoRotations/`.
