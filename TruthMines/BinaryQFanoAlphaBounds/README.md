# Hyperplane-Section Shadow-Defect Bounds and $\alpha$-Points of a Binary $q$-Analogue of the Fano Plane

Whether there exists a binary $q$-analogue of the Fano plane — a $2\text{-}(7, 3, 1)_2$ subspace design $\mathcal{D}$ of $381$ planes ($3$-dimensional subspaces) in $\mathbb{F}_2^7$ covering each of the $2667$ lines ($2$-dimensional subspaces) of $\mathbb{F}_2^7$ exactly once — is the smallest open existence problem for $q$-analogues of Steiner systems, posed by Simon Thomas ([*Designs over finite fields*](https://doi.org/10.1007/BF00181515), *Geom. Dedicata* **24**, 237–242, 1987).

For each nonzero point $P \in \mathbb{F}_2^7 \setminus \{0\}$, the $21$ blocks of $\mathcal{D}$ containing $P$ induce a line spread of $\mathbb{F}_2^7 / \langle P \rangle \cong \mathbb{F}_2^6$. Following Michael Kiermaier, Sascha Kurz, and Alfred Wassermann ([*The order of the automorphism group of a binary $q$-analog of the Fano plane is at most two*](https://doi.org/10.1007/s10623-017-0360-6), *Des. Codes Cryptogr.* **86**, 239–250, 2018) and Michael Kiermaier ([*On $\alpha$-points of $q$-analogs of the Fano plane*](https://doi.org/10.1007/s10623-022-01045-3), *Des. Codes Cryptogr.* **90**, 1335–1345, 2022), $P$ is called an **$\alpha$-point** ($P \in \mathcal{A}$) if its derived spread is the geometric Desarguesian spread of $\mathbb{F}_2^6$, and a **non-$\alpha$-point** ($P \in \mathcal{N}$) otherwise; a $5$-subspace $F \le \mathbb{F}_2^7$ is called a **design $\beta$-flat** if its five contained blocks of $\mathcal{D}$ share a common point.

Restricting $\mathcal{D}$ to any $6$-dimensional hyperplane $H \le \mathbb{F}_2^7$ yields a **hyperplane section** $\mathcal{K}_H$ consisting of $45$ planes in $H \cong \mathbb{F}_2^6$ covering each of the $63$ nonzero points of $H$ exactly $5$ times with no line contained in two planes. A $5$-subspace $G \le H$ containing $5$ inner blocks sharing a focus $q \in G \setminus \{0\}$ is a **section $\beta$-flat** ($\mathcal{B}_H$), $q$ is its **focal point** ($\mathcal{A}'_H$), and $\mathcal{X}_H := (H \setminus \{0\}) \setminus \mathcal{A}'_H$ is the set of **non-focal points** ($|\mathcal{X}_H| + |\mathcal{B}_H| = 63$). Every $\alpha$-point of $\mathcal{D}$ lying in $H$ belongs to $\mathcal{A}'_H$, so $|\mathcal{N} \cap H| \ge |\mathcal{X}_H|$.

In [*Alpha-points of a putative binary $q$-analog of the Fano plane*](https://arxiv.org/abs/2611.30333v1) (`arXiv:2611.30333v1`, November 23, 2026), Sascha Kurz proved:

* $|\mathcal{X}_H| \ge 44$ when the focal points span $H$ ($\langle \mathcal{A}'_H \rangle = H$, Theorem 5.7), and $|\mathcal{X}_H| \ge 41$ when $\langle \mathcal{A}'_H \rangle \ne H$ (Proposition 6.9), giving the unconditional bound $|\mathcal{X}_H| \ge 41$ and $|\mathcal{B}_H| \le 22$ (Theorem 6.10);
* globally, $|\mathcal{N} \cap H| \ge 41$ for every hyperplane $H$, $|\mathcal{N}| \ge 85$, $|\mathcal{A}| \le 42$, and at least $\lceil 127 \cdot 41 / 3 \rceil = 1736$ of the $2667$ five-subspaces of $\mathbb{F}_2^7$ are not $\beta$-flats (Corollary 6.12);
* an explicit hyperplane section in $\mathrm{PG}(5, 2)$ attaining $15$ $\beta$-flats ($|\mathcal{X}_H| = 48$, Appendix B);
* **Problem 8.1**: improve the lower bound $|\mathcal{X}_H| \ge 41$ of Theorem 6.10 (every bound $|\mathcal{X}_H| \ge t$ transfers directly to $2\text{-}(7, 3, 1)_2$ designs via Lemma 6.11 and binary Griesmer coding bounds);
* **Problem 8.2**: determine the maximum number of $\beta$-flats in a hyperplane section of $\mathrm{PG}(5, 2)$ (known to lie in $[15, 22]$).

## Sharp bounds with an independently checked finite search

The [exhaustion and classification](../../experiments/binary-q-fano-extremal-sections/)
give the exact maximum **15** for Problem 8.2 and the sharp minimum **48**
for Problem 8.1. Eight classes under $\mathrm{GL}(6,2)$ attain the maximum.
The maximum is **11** when the foci span the section.

A putative design has at most **19** $\alpha$-points, at least **108**
non-$\alpha$-points and at most **635** design $\beta$-flats. If there are
more than 15 $\alpha$-points globally, a hyperplane maximizing their
number must have them span it. This lets us use the eleven-point bound
before applying Griesmer. Existence of the design remains open.

The Lean theorems `sharp_section_bound`, `spanning_bound`,
`no_sixteen_beta_flats_of_starBounds` and `global_bounds_of_starBounds`
take `AnchoredStars.StarBounds` as an explicit hypothesis. The independent
Python verifier checks this finite assertion, the orbit classification
and the spanning example. The following earlier bounds hold in Lean
without any certificate hypothesis.

## Unconditional Lean results

All proofs in `TruthMines/BinaryQFanoAlphaBounds/` are checked in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard axioms only):

* **Non-Spanning Shadow-Defect Theorem (`card_nonFocalPoints_ge_forty_five_of_span_ne_top`, `card_betaFlats_le_eighteen_of_span_ne_top`)**:
  Proves that whenever $\langle \mathcal{A}'_H \rangle \ne H$, a hyperplane section $\mathcal{K}$ satisfies
  $$|\mathcal{X}_H| \ge 45 \quad \text{and} \quad |\mathcal{B}_H| \le 18,$$
  improving Kurz's non-spanning bound (Proposition 6.9) from $41$ to $45$. When $|\mathcal{X}_H| \le 44$ ($|\mathcal{A}'_H| \ge 19$), $F := \langle \mathcal{A}'_H \rangle$ is a $5$-subspace carrying a rank-$4$ alternating form $\omega_F$ with $1$-dimensional radical $\langle r \rangle$ (`r \ne 0`). Counting inner blocks through $r$ eliminates $m \le 3$ ($|\mathcal{A}'_H| \le 5 + 4m \le 17 < 19$) and splits the remaining configurations into:
  1. **$\beta$-flat regime ($m = 5$, $F = G(r)$, $t := |\mathcal{X}_H \cap F| \le 12$)**: parity of non-TI spread lines in $\mathrm{PG}(3, 2)$ and degree excess rule out $4$ and $2$ non-TI inner blocks, so the quotient spread $S_0$ is a $5$-line spread of $W(2)$. Double counting missed quotient fibers across all $32$ outer points $a \in H \setminus F$ yields the exact primal shadow-defect inequality $4k + 5|\mathcal{O}_W| \ge 32$, which is refuted across all $3^{15}$ capacity profiles of weight $\le 12$ by the `Stab(S_0)`-pruned integer Farkas LP dual tree `betaFlatFarkasTree12`.
  2. **Four-radical-block regime ($m = 4$, pattern $t_2$, $|\mathcal{A}'_H| \ge 19$)**: explicit $\mathrm{Sp}(4, 2)$ and rank-$4$-symplectic transitivity maps the $4$ TI inner blocks through $r$ and the $24$ candidate fifth inner blocks $B_5 \not\ni r$ onto a single canonical configuration (`w2FourDisjointTIMapToCanonical`, `t2AllB5MapToCanonical`). Outer-block cardinality rules out `cnt = 0` points ($5 \cdot 4 = 20 > 16 = |G(x) \setminus F|$) and non-TI intersection rules out `cnt = 2` points, confining $\mathcal{A}'_H$ to the $21$-point eligible set, where all $1 + 21 + 210 = 232$ subsets of size $\ge 19$ are refuted by exact integer Farkas LP duals (`patternT2FarkasTree19`).
* **Unconditional Hyperplane Section Bounds — Kurz Problems 8.1 and 8.2 (`card_nonFocalPoints_ge_forty_four`, `card_betaFlats_le_nineteen`, `card_nonBetaFlats_ge_forty_four`, `max_betaFlats_bracket_fifteen_nineteen`)**:
  Combining our non-spanning bound $|\mathcal{X}_H| \ge 45$ with a complete machine-checked proof of Kurz's spanning bound $|\mathcal{X}_H| \ge 44$ (`card_nonFocalPoints_ge_forty_four_of_span_top`) proves that **every** hyperplane section $\mathcal{K}$ in $\mathrm{PG}(5, 2)$ satisfies
  $$|\mathcal{X}_H| = |\mathcal{Y}_H| \ge 44 \quad \text{and} \quad |\mathcal{B}_H| \le 19,$$
  improving Theorem 6.10 from $41$ to $44$ (**Problem 8.1**) and narrowing the maximum number of $\beta$-flats in a hyperplane section from $[15, 22]$ to **$[15, 19]$** (**Problem 8.2**), with the lower bracket $15$ ($|\mathcal{X}_H| = 48$) certified by `fortyEightHyperplaneSection_betaFlats_and_nonFocalPoints`.
* **Improved Global Bounds for Putative $2\text{-}(7, 3, 1)_2$ Subspace Designs (`card_nonAlphaPoints_inter_hyperplane_ge_forty_four`, `card_nonAlphaPoints_ge_ninety_two`, `card_alphaPoints_le_thirty_five`, `card_nonDesignBetaFlats_ge_1863`, `card_designBetaFlats_le_804`)**:
  Transferring $|\mathcal{N} \cap H| \ge |\mathcal{X}_H| \ge 44$ to the projective binary linear code attached to the multi-set of non-$\alpha$-points and applying a from-scratch formalization of the binary Griesmer bound ([J. H. Griesmer, *IBM J. Res. Develop.* **4**, 532–542, 1960](https://doi.org/10.1147/rd.45.0532); `binary_griesmer_bound`, `griesmerThreshold7 44 = 92`) proves that every binary $q$-analogue of the Fano plane $\mathcal{D}$ satisfies:
  * $|\mathcal{N} \cap H| \ge 44$ and $|\mathcal{A} \cap H| \le 19$ for every hyperplane $H \le \mathbb{F}_2^7$;
  * **$|\mathcal{N}| \ge 92$** non-$\alpha$-points and **$|\mathcal{A}| \le 35$** $\alpha$-points globally (improving Kurz 2026 from $|\mathcal{N}| \ge 85$ and $|\mathcal{A}| \le 42$ by $+7$ non-$\alpha$-points);
  * at least **$\lceil 127 \cdot 44 / 3 \rceil = 1863$** of the $2667$ five-subspaces of $\mathbb{F}_2^7$ are **not** design $\beta$-flats, leaving at most **$804$** design $\beta$-flats (improving Kurz 2026 from $1736$ and $931$ by $+127$).

## Architecture

| Module | Contents |
| --- | --- |
| [`ShadowDefectCertificates.lean`](ShadowDefectCertificates.lean) | Dependency-free pure-kernel `decide` certificates: $\mathrm{PG}(3, 2)$ spread parity, $W(2)$ non-disjointness and excess $e_a \ge 2$, $\mathrm{Sp}(4, 2)$ and pattern-$t_2$ transitivity witnesses, integer Farkas LP dual trees `betaFlatFarkasTree12` and `patternT2FarkasTree19`, $15$-$\beta$-flat sharpness witness, and Griesmer thresholds |
| [`GriesmerTransfer.lean`](GriesmerTransfer.lean) | Residual-code proof of the binary Griesmer bound `binary_griesmer_bound` over $\mathbb{F}_2$ and projective hyperplane-intersection transfer `card_ge_griesmerThreshold7_of_hyperplane_inter` in $\mathbb{F}_2^7$ |
| [`HyperplaneSectionDefs.lean`](HyperplaneSectionDefs.lean) | `BinaryQFanoDesign`, $\alpha$-points, `HyperplaneSection`, section $\beta$-flats and focal points, `card_betaFlats_eq_card_focalPoints`, `card_nonBetaFlats_eq_card_nonFocalPoints`, design-to-hyperplane restriction `restrictToHyperplane` (`|\mathcal{X}_H| \le |\mathcal{N} \cap H|`), and concrete realization `fortyEightHyperplaneSection` ($15$ $\beta$-flats, $48$ non-focal points) |
| [`SymplecticPolarityBound.lean`](SymplecticPolarityBound.lean) | Alternating $\mathbb{F}_2$-bilinear forms, hyperbolic splitting and canonical coordinate equivalences in dimensions $4$ and $5$, spanning polarity existence, spread parity Lemma 5.5, $W(2)$ focal orthogonality Lemma 5.6, and spanning bound `card_nonFocalPoints_ge_forty_four_of_span_top` |
| [`FarkasCertificateSoundness.lean`](FarkasCertificateSoundness.lean) | Soundness of the integer Farkas/symmetry branch-and-bound certificates (`no_betaFlat_profile_le_twelve`, `no_patternT2_subset_ge_nineteen`), rank-`4` degenerate polarity on `span(𝒜'_H)` (`exists_rank_four_polarity_on_focal_span`), and bit-coordinate `Sp(4, 2)` / Pattern-`t_2` automorphism infrastructure |
| [`NonSpanningAndMainBounds.lean`](NonSpanningAndMainBounds.lean) | Rank-$4$ degenerate polarity on $F = \langle \mathcal{A}'_H \rangle$, elimination of $m \le 3$ and mixed-TI $m = 5$ spreads, primal shadow-defect bounds and Farkas tree soundness for $m = 5$ (`betaFlatFarkasTree12`) and $m = 4$ (`patternT2FarkasTree19`), unconditional section bounds $44 \le |\mathcal{X}_H|$ and $|\mathcal{B}_H| \le 19$, and global $2\text{-}(7, 3, 1)_2$ bounds $|\mathcal{N}| \ge 92$, $|\mathcal{A}| \le 35$, and $\ge 1863$ non-$\beta$-flats |
| [`Questions.lean`](Questions.lean) | `#frontier` registrations of the settled hyperplane-section and $2\text{-}(7, 3, 1)_2$ theorems and the existence, Problem 8.2 extremal-section, and zero-$\alpha$-point questions |
| [`AnchoredStars.lean`](AnchoredStars.lean) | Reduction to the finite marked-star assertion, section maximum and bound for spanning foci |
| [`ExtremalSections.lean`](ExtremalSections.lean) | Exclusion of sixteen $\beta$-flats and global design bounds from `AnchoredStars.StarBounds` |
