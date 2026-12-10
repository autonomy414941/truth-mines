# Harmonic Feedback Arc Bound $\beta(D) \le \frac{2063}{2500}\gamma(D)$ for $3$-Free Digraphs

Self-contained Lean 4 formalization establishing a new upper bound on the minimum feedback arc set size $\beta(D)$ of a finite $3$-free digraph $D$ (no digons and no directed triangles) in terms of its unordered missing-edge count $\gamma(D)$, advancing toward the Chudnovsky–Seymour–Sullivan conjecture $\beta(D) \le \frac{1}{2}\gamma(D)$.

## Main Formally Verified Results

* **Harmonic Feedback Arc Theorem (`exists_acyclic_deleteEdges_twoThousandFiveHundred_mul_card_le_twoThousandSixtyThree_mul_nonedgeCount`, `exists_acyclic_deleteEdges_twoThousandFiveHundred_mul_card_lt_twoThousandSixtyThree_mul_nonedgeCount`)**:
  Every finite $3$-free digraph $D$ admits a feedback arc set $X$ making $D \setminus X$ acyclic with
  $$\beta(D) \le |X| \le \frac{2063}{2500}\,\gamma(D) = 0.8252\,\gamma(D),$$
  and strict inequality $2500\,|X| < 2063\,\gamma(D)$ whenever $\gamma(D) > 0$. This improves the standing $0.8616\,\gamma(D)$ bound of Chen, Karson, Liu, and Shen (*Electronic Journal of Linear Algebra* 28/29 (2015), 117–123) as well as the recent two-bin threshold bound $\frac{1037}{1250}\,\gamma(D) = 0.8296\,\gamma(D)$ (`doi:10.5281/zenodo.24853002`).
* **Minimum Out-Degree and Out-Regular Fork Corollaries (`twoThousandFiveHundred_mul_minOutDegree_mul_succ_le_twoThousandSixtyThree_mul_orderedNonedges`, `twoThousandSixtyThree_mul_sum_orderedForksAt_ge`)**:
  Every nonempty finite $3$-free digraph $D$ with minimum out-degree at least $\delta$ satisfies $2500\,\delta(\delta + 1) \le 2063 \cdot \mathrm{orderedNonedges}(D)$ (equivalently $1250\,\delta(\delta + 1) \le 2063\,\gamma(D)$), and every $d$-out-regular $3$-free digraph on $N \le 3d + 1$ vertices satisfies $2500\,N(3d - N + 1)^2 \le 2063 \sum_u \mathrm{orderedForksAt}(D, u)$.
* **Four-Vertex Flag-Algebra Showcase (`exists_outDegree_lt_of_isThreeFree`, `hasCycleAtMost_three_of_minOutDegree_ge`)**:
  Self-contained end-to-end four-vertex Razborov flag-algebra and blow-up regularization proof deriving the unconditional directed-triangle out-degree bound $\delta^+(D) < \frac{43299}{125000}\,|V(D)|$ from the $\frac{5}{6}$ fork inequality (`five_mul_sum_orderedForksAt_ge`; improving the published four-vertex flag-algebra bound $0.3465$ of Hladký, Král', and Norin 2017; higher-order five- and six-vertex flag certificates in the literature reach stronger directed-triangle constants).

## Architecture

| Module | Contents |
| --- | --- |
| [`DigraphGirth.lean`](DigraphGirth.lean) | Finite loopless digraphs, walks, directed cycles, `IsThreeFree`, and out-regularity |
| [`FeedbackArcNonedges.lean`](FeedbackArcNonedges.lean) | Acyclic digraphs, feedback arc sets, minimum-out-degree peeling $\delta(\delta + 1) \le 2|X|$, and baseline $\beta(D) \le \gamma(D)$ |
| [`HarmonicArcKernel.lean`](HarmonicArcKernel.lean) | Continuous harmonic cut probability $p_u = \frac{l_u}{k_u + l_u}$, single-vertex completed-square identity, nonedge kernel, and four-quadrant exact rational Sum-of-Squares positivity of the $\vec{C}_3$-exclusion arc kernel |
| [`HarmonicFeedbackArcBound.lean`](HarmonicFeedbackArcBound.lean) | Three-way Step-1 global triple-counting mixture, continuous harmonic random partition with $\vec{C}_3$-exclusion, inductive gluing proof of $\beta(D) \le \frac{2063}{2500}\,\gamma(D)$, and out-degree / out-fork corollaries |
| [`FourVertexFlagCertificate.lean`](FourVertexFlagCertificate.lean) | Kernel-checked exact integer four-vertex flag-algebra certificate over all $3^6 = 729$ labeled oriented four-vertex configurations |
| [`DirectedTriangleThreshold.lean`](DirectedTriangleThreshold.lean) | End-to-end four-vertex directed-triangle threshold assembly via blow-up regularization and `HarmonicFeedbackArcBound` |
| [`Questions.lean`](Questions.lean) | `#frontier` registrations of the settled $\frac{2063}{2500}$ feedback arc and out-degree nonedge bounds alongside the open Chudnovsky–Seymour–Sullivan and Caccetta–Häggkvist conjectures |
