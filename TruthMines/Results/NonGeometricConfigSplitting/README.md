# Multicolor Capped-Averaging and Directed-Overlap Naive-Refinement Splitting for Higher-Rank Coherent Configurations

## Overview and Contribution to the Graph Isomorphism in P (`GI ∈ P`) Core Route

In Babai's quasipolynomial-time Graph Isomorphism framework ([`arXiv:1512.03547`](https://arxiv.org/abs/1512.03547)),
the **Split-or-Johnson theorem (Theorem 7.3.1, p. 45)** takes a **uniprimitive** coherent
configuration $\mathfrak{X} = (V, c)$ on $n = |V|$ vertices as input and outputs either a
symmetry-breaking canonical colored equipartition (of block size $\le n / 2$, or a nontrivial
canonical color refinement) or an embedded Johnson scheme. In the combinatorial
individualization-refinement (`1-WL` / `cfgWlColor`) analysis of primitive coherent configurations
(PCCs) of rank $r = |C| \ge 3$ (Sun & Wilmes, *STOC 2015*,
[`arXiv:1510.02195v2`](https://arxiv.org/abs/1510.02195), §2, p. 10), letting
$\rho = n - 1 - \max_{i \ne \mathrm{diag}} n_i$, configurations divide into those **without** a
color of valency $\ge n / 2$ ($\rho > n / 2 - 1$, as in the 5-cycle scheme where $n = 5$ and
$\rho = 2$) and those **with** a dominant color of valency $\ge n / 2$ ($\rho \le n / 2 - 1$).
Within this package, `coherentConfig_directed_overlap_splitting` applies to **any** homogeneous
coherent configuration without assuming primitivity, color symmetry, or a dominant color, whereas
`coherentConfig_multicolor_averaging_splitting` works in that exact dominant-color regime written in
integer form $2(1 + \rho) \le |V|$ (equivalently $\rho + 1 \le |V| / 2$, where
$\rho = \sum_{e \in J} n_e = |V| - 1 - n_{\mathrm{dom}}$, so
$n_{\mathrm{dom}} \ge |V| / 2 \ge \rho + 1$ and $\mathrm{domColor}^* = \mathrm{domColor}$ is
uniquely determined and symmetric) together with a symmetric active nondominant color $k \in J$
($k^* = k$).

For general non-exceptional PCCs of rank $r = |C| \ge 3$ (including asymmetric/oriented
configurations with $e^* \ne e$ and non-Schurian schemes), the best-known naive 1-dimensional
individualization-refinement (`1-WL` / `cfgWlColor`) splitting bounds in the literature come from
Babai (*Ann. of Math.* (2) 113 (1981), 553–568) and Sun and Wilmes (*STOC 2015*,
[`arXiv:1510.02195v2`](https://arxiv.org/abs/1510.02195)):

1. **Large-$\rho$ distinguishing regime ($\rho \ge n^{2/3} (\log n)^{-1/3}$, Sun & Wilmes
   Definition 3.2 and Lemma 3.1; Babai 1981)**:
   $O(n^{1/3} (\log n)^{4/3})$ individualizations via 1-step distinguishing numbers
   $O((n / D_{\min}) \log n)$ (Babai 1981, Lemma 5.4), while for **bounded rank $r$**, Babai
   (*Ann. of Math.* 113 (1981), Theorem 2.4; cf. Sun & Wilmes `arXiv:1510.02195v2`, §3 p. 14 and
   §10) gives $O((n / \rho) \log n)$ individualizations (and $O(\sqrt{n} \log n)$ for arbitrary-rank
   non-complete PCCs). At $\rho = \Theta(n^{2/3})$, the rank-4 Cameron schemes $H(3, m)$ and
   $J(m, 3)$ admit $O(m) = O(n^{1/3})$ resolving sets/bases, witnessing tightness only of the
   **$n^{1/3}$ polynomial exponent**—not the logarithmic factor—when those geometric exceptions are
   included.
2. **Diameter-2 regime ($\rho = o(n^{2/3})$, Sun & Wilmes Lemma 2.2 and Lemma 3.4)**:
   $O(n^{1/4} (\log n)^{1/2})$ individualizations via two-step good triples (Sun & Wilmes §9,
   Definition 9.1, p. 43: two naive refinement steps after individualizing two vertices), split at
   $\lambda_i \lessgtr \varepsilon \sqrt{n}$ into:
   - **High-$\lambda$ clique-geometric PCCs ($\forall i \in J,\, \lambda_i \ge \varepsilon \sqrt{n}$,
     Theorem 2.4 and Lemma 3.4(b))**:
     formalized in [`TruthMines.Results.CliqueGeometrySplitting`](../CliqueGeometrySplitting/README.md)
     (`pcc_high_lambda_dichotomy`), which under $\lambda_{\min} \ge 32$,
     $\forall i \in J,\, \lambda_{\min} \le \lambda_i$, $64 \rho \mu \le \lambda_{\min}^2$, and
     $8 \rho^3 \le \lambda_{\min}^4$ proves that **either** $\mathfrak{X}$ is a rank-3 triangular
     or square-lattice exception (`|C| = 3` and `IsTriangularOrSquareLattice`, which requires
     $\Omega(\sqrt{n})$ pins) **or** `cfgWlColor` splits in
     $O\bigl((1 + n / \lambda_{\min}^2)^4 \log n\bigr)$ individualizations ($O(\log n)$ for
     $\lambda_{\min} = \Omega(\sqrt{n})$).
   - **Low-$\lambda$ non-geometric regime ($\exists k \in J,\, \lambda_k < \varepsilon \sqrt{n}$,
     Lemma 3.4(a))**:
     for **rank-3 symmetric strongly regular graphs (SRGs)**, Dbouk, Germany, Mouawad, and Najem
     ([`arXiv:2612.24914`](https://arxiv.org/abs/2612.24914), Dec. 15, 2026) proved $O(\log n)$
     automorphism-group base size $b(G) = O(\log n)$ across all **nontrivial** SRGs—defined there
     as SRGs with **both $G$ and $\overline{G}$ connected** (excluding complete/edgeless graphs as
     well as all imprimitive SRGs, i.e., disjoint unions of equal-sized cliques $m K_c$ and their
     complete-multipartite complements)—other than $T(m)$, $L_2(m)$, and their complements
     (**Theorem 1.1**, p. 4, while covering other geometric SRGs such as Steiner and Latin-square
     graphs in their Section 5), proved $\dim_{\mathrm{WL}}(G) = O(\log n)$
     across **every SRG** (**Corollary 1.1**, p. 8, using restricted-walk / bounded-variable
     counting-logic predicates from Theorem 1.2), and established $O(\log n)$ ordinary `1-WL`
     colour-refinement splitting in three specific SRG parameter ranges (**Theorem 2.1**, p. 13);
     Novotný ([`arXiv:2612.29404v1`](https://arxiv.org/abs/2612.29404), **Theorem 1.3**, p. 2, and
     §1.5, p. 5, Dec. 17, 2026) proved that **ordinary `1-WL` colour refinement** after $O(\log n)$
     individualizations produces a discrete coloring across **all** primitive SRGs outside the
     triangular and square-lattice graphs and their complements (building on his internal
     bounded-clique subcase **Theorem 5.1**, p. 14, for $d \le (n - 1)/2$ and
     $\lambda \le 3 m \mu$).

In Section 9 (*Concluding remarks*, p. 33) of `arXiv:2612.29404v1`, Novotný poses the higher-rank
open question:

> "A more conceptual question is whether the methods extend to other classes of highly regular
> structures, such as primitive coherent configurations of bounded rank or distance-regular graphs
> of bounded diameter, whose automorphism groups have been studied, for instance, in [SW15, Wil16]."

Meanwhile, on the permutation-group and metric-dimension side, Kivva (*J. Comb. Theory Ser. B* 149
(2021), 115–151, [`arXiv:1802.06959`](https://arxiv.org/abs/1802.06959); *J. Comb. Theory Ser. B*
164 (2024), 245–298, [`arXiv:2110.13861`](https://arxiv.org/abs/2110.13861), Theorem 1.4 &
Observation 1.11, p. 4) established a rank-4 PCC **minimal-degree (motion)** dichotomy
($\operatorname{motion}(\mathfrak{X}) \ge \gamma n$ for non-Cameron rank-4 PCCs, with linear motion
implied by linear 1-step distinguishing number $D_{\min}$ rather than vice versa), and Pyber and
Skresanov (*J. Comb. Theory Ser. B* 172 (2025), 94–114,
[`arXiv:2312.00383`](https://arxiv.org/abs/2312.00383), **Theorem 1.4**, p. 2) proved
$\operatorname{motion}(G) \ge C n / d^6$ for distance-regular graphs of diameter $d \ge 3$
(including imprimitive ones) other than Johnson, Hamming, and crown graphs. However, linear motion
does not by itself bound base size or `1-WL` individualizations (cf. Dbouk et al.
`arXiv:2612.24914`, Proposition 9.1, p. 56, where symplectic graphs have linear motion and base size
$\log_2(n + 1)$), Pyber–Skresanov **Theorem 1.6 (p. 3)** obtains $O((\log n)^9)$ permutation-group
base size only for **primitive** distance-regular graphs $G$ of diameter $d \ge 3$ (not
Johnson/Hamming) when $\operatorname{Aut}(G)$ acts edge-transitively on both $G$ and $G_2$, and on
bilinear-forms graphs $H_q(d, e)$ ($2 \le d \le e$) the classical metric-dimension upper bounds of
Feng and Wang (*Discrete Math.* 312 (2012), 1266–1275,
[`arXiv:1104.4089`](https://arxiv.org/abs/1104.4089), Theorem 1.1: $\le q^{d + e}$ for
$e \in \{d, d + 1\}$ and $\le q^{d + e - 1}$ for $e \ge d + 2$) and Guo, Li, and Wang (*Adv. Geom.*
13 (2013), 201–207, `doi:10.1515/advgeom-2013-0021`: $\le q^{d + e - 1}$ for all $2 \le d \le e$)
give $p^6 = |V|^{1/2}$ one-round resolving pins on $H_p(3, 4)$—none of
which gives an $O(\log n)$ splitting bound for combinatorial naive `1-WL` (`cfgWlColor`)
individualization-refinement.

As a **partial step toward** Novotný's higher-rank question, this package formalizes an
**eigenvalue-free $O_{h, A_0}(\log |V|)$ naive 1-dimensional configuration-refinement
(`cfgWlColor`) splitting theorem** for multiscale higher-rank homogeneous coherent configurations
across unbounded correlation $r_k \to \infty$, together with a **kernel-checked non-SRG rank-4
association-scheme witness family $H_p(3, 4)$**:

1. **General-$h$ Multiscale Capped Neighbor-Averaging Splitting Across Unbounded Correlation
   $r_k \to \infty$ (`coherentConfig_multicolor_averaging_splitting` in `MultiColorAveraging.lean`,
   built on `DirectedProgress.lean` and `WalkAndPairCriterion.lean`)**:
   - Applies to **any** homogeneous coherent configuration with a symmetric dominant color
     ($2(1 + \rho) \le |V|$) and a **symmetric** nondominant color $k \in J$ ($k^* = k$) satisfying
     $\rho \le A_0 n_k$ (on the active color $k$ alone, **without** global valency balance across
     other colors $j \in J$), separation $2 \max_{\ell \ne \mathrm{diag}} p^\ell_{k, k} + 2 \le n_k$,
     $\frac{7}{8} \frac{n_k^2}{|V|} \le \mu_k$, $h$-intersection window
     $\frac{1}{A_0} \le |V| p_k^h$ and `hWinUB` $(|V| p_k^h)^4 \le A_0^2 + r_k / U^{37}$
     ($h \ge 2$, $U = (A_0 + 2) 2^h$; this upper-window shape covers both the standard bounded
     window $|V| p_k^h \le \sqrt{A_0}$ and slow window growth controlled by $r_k / U^{37}$ while
     keeping the single-edge error term in capped averaging subdominant), and multi-color
     $(h - 1)$-moment bounds $\Phi_h \le A_0 r_k$, $p_k r_k^2 \le A_0$, and
     $\mathcal{K}_h(z, w) \le A_0 p_k r_k$ ($z \ne w$).
   - Proves discrete `cfgWlColor` splitting within
     `averagingPinBound h A₀ |V| = (((A₀ + 2) * 2^h)^250) * (⌊log |V|⌋ + 1) = O_{h, A₀}(log |V|)`
     individualizations uniformly as $r_k = (\max_{\ell \in J} p^\ell_{k, k}) / \mu_k \to \infty$.
   - Its bounded-correlation branch ($r_k < U^{40}$, with $r_k \ge U^{40}$ routed to capped
     averaging) is discharged by a symmetry-free directed-overlap splitting engine
     (`coherentConfig_directed_overlap_splitting` in `DirectedProgress.lean`): for any homogeneous
     coherent configuration and any non-diagonal color $k$ satisfying
     $|V| \max(1, \max_{\ell \ne \mathrm{diag}} p^\ell_{k^*, k}) \le K_0 n_k^2$ and directed
     separation $2 \max_{\ell \ne \mathrm{diag}} p^\ell_{k^*, k} + 2 \le n_k$, naive `cfgWlColor`
     splits the configuration in `directedOverlapPinBound |V| K₀` ($0$ for $|V| \le 1$ and
     $O\bigl((\min(K_0, |V|))^4 \log |V|\bigr)$ for $|V| \ge 2$), without assuming primitivity, a
     dominant color, or $k^* = k$.
2. **Kernel-Checked Non-SRG Rank-4 Association-Scheme Witness: Bilinear Forms Scheme $H_p(3, 4)$
   (`bilinear3x4Rank4PCC`, `bilinear3x4Rank4PCC_fusion_not_srg`,
   `bilinear3x4Rank4PCC_logarithmic_splitting`, and `bilinear3x4Rank4PCC_enters_averaging_regime`
   in `BilinearThreeByFourWitness.lean`)**:
   - **Machine-checked scope vs. classical distance-regular interpretation**:
     `BilinearThreeByFourWitness.lean` machine-checks the rank-4 homogeneous association scheme and
     primitive coherent configuration $H_p(3, 4)$ (`bilinear3x4Rank4PCC`) on
     $V = M_{3 \times 4}(\mathbb{F}_p)$ ($|V| = p^{12}$, prime $p \ge 3$) colored by
     `matRank3x4 (Y - X) ∈ {0, 1, 2, 3}` (characterized by row-space cardinality
     `Fintype.card (rowSpace3x4 A) = p ^ r`), derives all $4^3 = 64$ intersection numbers
     $p^c_{i, j}$ in closed polynomial form (`bilinear3x4_p_eq`), and proves color-1 reachability
     and primitivity across all non-diagonal colors. Classically (Brouwer, Cohen & Neumaier,
     *Distance-Regular Graphs*, §9.5A, reflected in the tridiagonal $p^c_{1, j}$ entries of
     `bilinear3x4_p_eq`), the color-1 constituent graph of $H_p(3, 4)$ is the diameter-3
     bilinear-forms distance-regular graph; graph-distance identification with `matRank3x4 (Y - X)`
     and `SimpleGraph` distance-regularity are not separately formalized here.
   - **Strict non-reducibility to SRG results (`bilinear3x4Rank4PCC_fusion_not_srg`)**: proves that
     **no constituent graph and no proper non-empty symmetric color-fusion graph** ($S \subsetneq
     \{1, 2, 3\}$, $S \ne \emptyset$) of $H_p(3, 4)$ is strongly regular ($\neg \operatorname{IsSRGWith}$
     for all parameters). Consequently, neither Novotný (`arXiv:2612.29404v1`, Theorem 1.3) nor
     Dbouk et al. (`arXiv:2612.24914`, Theorems 1.1 & 2.1 / Corollary 1.1) applies to any
     constituent or fusion of $H_p(3, 4)$.
   - **Role of the witness vs. coordinate-specific algebra, and asymptotic constant caveat**:
     algebraically, Hua's fundamental theorem of rectangular matrix geometry over $\mathbb{F}_p$
     classifies rank-1-preserving bijections as $X \mapsto T X S + R$
     ($|\operatorname{Aut}(H_p(3, 4))| = O(p^{37}) = |V|^{O(1)}$), and a direct coordinate-specific
     matrix-basis pinning argument tailored to $M_{3 \times 4}(\mathbb{F}_p)$ could exploit that
     linear-algebraic structure directly. Here, however, `bilinear3x4Rank4PCC_logarithmic_splitting`
     uses **no** coordinate-specific splitting argument: it instantiates
     `coherentConfig_multicolor_averaging_splitting` purely through the abstract
     `HomogeneousCoherentConfig` intersection parameters at $(h = 6, A_0 = 256)$, certifying that
     the general combinatorial theorem is non-vacuous in a non-SRG multiscale regime
     ($n_2 / n_1 \sim p^4 \to \infty$, $\lambda_2^2 = \Theta(p^{16}) \ll \rho \mu_2 =
     \Theta(p^{18})$, $r_2 = p^1_{2, 2} / p^3_{2, 2} \ge p - 1 \to \infty$) where Babai's (1981,
     Theorem 2.4) general bounded-rank `1-WL` upper bound $O((|V| / \rho) \log |V|)$ evaluates to
     $O(|V|^{1/6} \log |V|)$ and Sun–Wilmes Lemma 3.1 gives $O(|V|^{1/3} (\log |V|)^{4/3})$.
     **Caveat**: because `averagingPinBound 6 256` carries the unoptimized leading factor
     `16512^250 ≈ 10^1054.45`, `averagingPinBound 6 256 (p ^ 12)` drops below the **trivial
     $|V| = p^{12}$ pin budget** only for $p \gtrsim 10^{88}$ (and enters the large-correlation
     branch $r_2 > U^{40} = 16512^{40}$ in `bilinear3x4Rank4PCC_enters_averaging_regime` once
     $p \gtrsim 10^{169}$), improving on Babai's $O(|V|^{1/6} \log |V|)$ and Sun–Wilmes's
     $O(|V|^{1/3} (\log |V|)^{4/3})$ bounds **purely asymptotically as $p \to \infty$** (at still
     larger $p$, whose numerical crossover depends on the unspecified big-$O$ constants in those
     theorems).
   - **Heuristic (unformalized) parameter scaling on $H_q(d, e)$ ($3 \le d \le e$)**:
     only $H_p(3, 4)$ (prime $p \ge 3$) is formalized and proved in Lean in this package. As an
     unformalized heuristic check of parameter reach on the active color $k = d - 1$ against
     dominant color $d$ ($|V| = q^{d e}$, $p_{d - 1} = \Theta(q^{-(e - d + 1)})$), square schemes
     $H_q(d, d)$ ($d \ge 3$, rank $d + 1$) exhibit bounded correlation $r_{d - 1} = \Theta(1)$,
     near-square schemes $H_q(d, d + 1)$ ($d \ge 3$, rank $d + 1 \ge 4$) match the heuristic
     $h$-window and moment scaling at $h = d(d + 1) / 2$ with $r_{d - 1} = \Theta(q) \to \infty$
     and $p_{d - 1} r_{d - 1}^2 = \Theta(1)$, and wider rectangular schemes $H_q(d, e)$ ($e \ge d + 2$)
     have $p_{d - 1} r_{d - 1}^2 = \Theta(q^{e - d - 1}) \to \infty$, falling outside hypothesis `hPR2`.

## Direct Technical Comparison with Novotný (`arXiv:2612.29404v1`, Section 3, Proposition 5.2, and Section 7)

While the Rayleigh inequality $v^{\mathsf{T}} A_k v \ge \lambda_{\min}(A_k) \|v\|^2$ holds for every
real symmetric constituent matrix $A_k$ and some higher-rank PCCs do contain an SRG constituent (for
instance, the rank-4 split-lattice configuration in
`TruthMines/Results/CliqueGeometrySplitting/CoherentCliqueEmergence.lean`), a non-SRG constituent $A_k$ in
rank $r \ge 4$ splits non-edges into $r - 2 \ge 2$ distinct colors with unequal common-neighbor
overlaps $p^\ell_{k, k}$. In particular, the 3-term SRG quadratic equation
$A_k^2 = d_k I + \lambda A_k + \mu(J - I - A_k)$, the rank-3 spectral formula
$d_k = \mu + m(\lambda - \mu + m)$, Neumaier's $\mu$-bound $\mu \le m^3(2m - 3)$ for integral least
eigenvalue $-m$ (Novotný, Theorem 2.6, p. 7), and the SRG clique/claw bounds (Novotný, Section 4)
are unavailable for non-SRG constituents, and on $H_p(3, 4)$ every constituent and proper nonempty
symmetric fusion fails `IsSRGWith` (`bilinear3x4Rank4PCC_fusion_not_srg`). Our multicolor averaging
proof adapts and generalizes the rank-3 machinery as follows:

| Component | Rank-3 SRG Proof (Novotný, `arXiv:2612.29404v1`) | Higher-Rank Coherent Configuration Proof (This Package) |
| :--- | :--- | :--- |
| **Witness-List Transfer** | **Section 3 (`Definition 3.2` & `Lemma 3.3`, p. 9; instantiated with closed neighborhoods $N[u]$ in `Proposition 5.2`, p. 15)**: arbitrary **symmetric** relation $\Gamma$ satisfying the list rules under single-graph colour refinement on $G$. | **`exists_discrete_pins_of_col_progress` (`ListProgress.lean`) & `coherentConfig_directed_overlap_splitting` (`DirectedProgress.lean`)**: drops symmetry of $\Gamma$ (requiring only recipient self-membership $u \in \Gamma(u)$) and generalizes to arbitrary refining colorings `col`, applied to directed fibers $\Gamma(u) = \{u\} \cup \mathfrak{X}_{k^*}(u)$ under `cfgWlColor`. |
| **Random-Density Pair Criterion** | **Proposition 5.2**: uniform complement codegree $\mu$ across all non-edges; symmetric graph `1-WL`. | **`config_pair_criterion` (`WalkAndPairCriterion.lean`)**: uses dominant-color overlap $\mu_k = p^{\mathrm{domColor}}_{k, k} \ge \frac{7}{8} \frac{n_k^2}{|V|}$, bounds total nondominant mass $(1 + \rho)\kappa \le |V|/16$, and drives full multi-color `cfgWlColor`. |
| **One-Mark Seed & Capped Neighbor Averaging** | **Section 7 (`Lemmas 7.1–7.3`)**: single overlap ratio $r = \lambda / \mu$ and single-edge walk term $r^{h - 1}(P A P)_{x, y}$ evaluated via $A^2 = d I + \lambda A + \mu(J - I - A)$. | **`one_mark_seed_h` & `coherentConfig_multicolor_averaging_splitting` (`MultiColorAveraging.lean`)**: introduces valency-weighted $(h - 1)$-correlation $\Phi_h = \sum_{b \in J} \frac{n_b}{n_k} (p^b_{k, k} / \mu_k)^{h - 1}$ and $(h - 1)$-weighted walk kernel $\mathcal{K}_h(z, w)$, contracting via an $h$-pin seed plus three $(h - 1)$-pin capped averaging steps ($h + 3(h - 1) = 4h - 3$ pins per progress trial) across multiscale valencies ($n_2 / n_1 \sim p^4$ on $H_p(3, 4)$). |

## Comparison Against Closest Prior Art

| Result | Structure Class & Rank | Exact Hypotheses / Parameter Regime | Bound Established | Proof Mechanism |
| :--- | :--- | :--- | :--- | :--- |
| Babai (*Ann. of Math.* 113 (1981), Thm. 2.4 & Lem. 5.4; cf. Sun–Wilmes §3, p. 14) | Arbitrary-rank / bounded-rank PCC ($r \ge 3$) | Non-complete PCC on $n$ vertices; or bounded rank $r$ with nondominant valency $\rho$ | $O(\sqrt{n} \log n)$ general; $O((n / \rho) \log n)$ bounded-rank `1-WL` ($O(n^{1/6} \log n)$ on $H_p(3, 4)$) | 1-step distinguishing number $D_{\min}$ |
| Sun & Wilmes (*STOC 2015*, `arXiv:1510.02195v2`, Thm. 1.8, Lem. 3.1 & Lem. 3.4(a)) | Arbitrary-rank non-exceptional PCC ($r \ge 3$, incl. oriented) | Lem. 3.1: $\rho \ge n^{2/3} (\log n)^{-1/3}$; Lem. 3.4(a): $\rho = o(n^{2/3})$ and $\exists k \in J,\, \lambda_k < \varepsilon \sqrt{n}$ | $O(n^{1/3} (\log n)^{4/3})$ (Lem. 3.1); $O(n^{1/4} (\log n)^{1/2})$ (Lem. 3.4(a)) `1-WL` | Distinguishing spheres (Lem. 3.1) & two-step good triples (§9, Def. 9.1; Lem. 3.4(a)) |
| Kivva (`arXiv:1802.06959`, `arXiv:2110.13861`, Thm. 1.4) & Pyber–Skresanov (`arXiv:2312.00383`, Thms. 1.4 & 1.6) | Non-Cameron rank-4 PCCs & diameter-$d \ge 3$ DRGs | Kivva: non-Cameron rank-4 PCCs; Pyber–Skresanov Thm. 1.4: $d \ge 3$ DRGs not Johnson/Hamming/crown; Thm. 1.6: primitive $d \ge 3$ DRGs not Johnson/Hamming with $\operatorname{Aut}(G)$ edge-transitive on $G$ and $G_2$ | $\operatorname{motion} \ge \gamma n$ (Kivva) or $C n / d^6$ (Thm. 1.4); group base $O((\log n)^9)$ under Thm. 1.6 (**no `1-WL` bound**) | Metric/geodesic dichotomy & motion-to-base lemma |
| Feng & Wang (*Discrete Math.* 312 (2012), `arXiv:1104.4089`, Thm. 1.1) & Guo–Li–Wang (*Adv. Geom.* 13 (2013), 201–207) | Bilinear-forms distance-regular graphs $H_q(d, e)$ ($2 \le d \le e$) | Prime power $q$, integers $2 \le d \le e$ | Metric dimension $\le q^{d + e}$ for $e \in \{d, d + 1\}$ and $\le q^{d + e - 1}$ for $e \ge d + 2$ (Feng–Wang); $\le q^{d + e - 1}$ for all $2 \le d \le e$ (Guo–Li–Wang; $p^6 = |V|^{1/2}$ resolving pins on $H_p(3, 4)$) | Explicit linear-algebraic resolving sets |
| Dbouk et al. (`arXiv:2612.24914`, Thm. 1.1, Cor. 1.1 & Thm. 2.1, Dec. 2026) | **Rank-3 symmetric SRGs only** ($r = 3$) | Thm. 1.1: nontrivial SRGs ($G$ and $\overline{G}$ both connected, excluding $m K_c$, $\overline{m K_c}$, complete/edgeless) other than $T(m), L_2(m)$ and complements; Cor. 1.1: every SRG; Thm. 2.1: three specific SRG parameter sub-ranges | $b(G) = O(\log n)$ (Thm. 1.1); $\dim_{\mathrm{WL}}(G) = O(\log n)$ via counting predicates (Cor. 1.1); ordinary `1-WL` in three sub-ranges (Thm. 2.1) | Restricted-walk counting predicates + SRG spectrum |
| Novotný (`arXiv:2612.29404v1`, Thm. 1.3 & Thm. 5.1, Dec. 2026) | **Rank-3 symmetric SRGs only** ($r = 3$; excludes all constituents and proper fusions of $H_p(3, 4)$) | Thm. 1.3: all primitive SRGs except $T(m), L_2(m)$ and complements (Thm. 5.1 subcase: $d \le (n - 1)/2,\, \lambda \le 3 m \mu$) | $O(\log n)$ ordinary `1-WL` pins | SRG quadratic identity + integral-eigenvalue Neumaier $\mu$-bound (Thm. 2.6) & §4 clique/claw bounds + witness lists |
| `TruthMines.Results.CliqueGeometrySplitting` (#947, `pcc_high_lambda_dichotomy`) | Arbitrary-rank PCC ($r \ge 3$) | **High-$\lambda$ geometric**: $\lambda_{\min} \ge 32$, $\forall i \in J,\, \lambda_{\min} \le \lambda_i$, $64 \rho \mu \le \lambda_{\min}^2$, $8 \rho^3 \le \lambda_{\min}^4$ | Either rank-3 $T(m)$ / $L_2(m)$ exception ($\Omega(\sqrt{n})$ pins), or $O\bigl((1 + n / \lambda_{\min}^2)^4 \log n\bigr)$ `cfgWlColor` pins | Emergent partial linear space + line-list transfer |
| **This package (`DirectedProgress.lean`)** | **Arbitrary-rank homogeneous CC ($r \ge 3$; no primitivity, dominant color, or $k^* = k$ required)** | $k \ne \mathrm{diag}$, $1 \le K_0$, $|V| \max(1, \max_{\ell \ne \mathrm{diag}} p^\ell_{k^*, k}) \le K_0 n_k^2$, and **directed separation** $2 \max_{\ell \ne \mathrm{diag}} p^\ell_{k^*, k} + 2 \le n_k$ | **$0$ ($|V| \le 1$); $O\bigl((\min(K_0, |V|))^4 \log |V|\bigr)$ ($|V| \ge 2$) `cfgWlColor` pins** | Symmetry-free directed fiber list transfer $\Gamma(u) = \{u\} \cup \mathfrak{X}_{k^*}(u)$ |
| **This package (`MultiColorAveraging.lean` & `BilinearThreeByFourWitness.lean`)** | **Multiscale homogeneous CC / PCC ($r \ge 3$, witnessed by kernel-checked non-SRG rank-4 PCC $H_p(3, 4)$ with $n_2 / n_1 \sim p^4$, $r_2 \ge p - 1 \to \infty$)** | Symmetric $\mathrm{domColor}$ ($2(1 + \rho) \le |V|$), **symmetric** $k \in J$ ($k^* = k$), $\rho \le A_0 n_k$, **separation** $2 \max_{\ell \ne \mathrm{diag}} p^\ell_{k, k} + 2 \le n_k$, $\frac{7}{8} \frac{n_k^2}{|V|} \le \mu_k$, $\frac{1}{A_0} \le |V| p_k^h$, $(|V| p_k^h)^4 \le A_0^2 + r_k / U^{37}$, $\Phi_h \le A_0 r_k$, $p_k r_k^2 \le A_0$, $\mathcal{K}_h(z, w) \le A_0 p_k r_k$ | **$O_{h, A_0}(\log |V|)$** (`averagingPinBound h A₀ |V|`) `cfgWlColor` pins (**purely asymptotic** on $H_p(3, 4)$: constant `16512^250 ≈ 10^1054.45`, beats trivial $|V| = p^{12}$ for $p \gtrsim 10^{88}$, enters $r_2 > U^{40}$ for $p \gtrsim 10^{169}$, beats $O(|V|^{1/6}\log|V|)$ at still larger $p$) | General-$h$ valency-weighted multi-color one-mark seed ($h$ pins) + 3-step capped neighbor averaging ($3(h - 1)$ pins) |

## Module Structure

- `DirectedProgress.lean`: `maxInOverlap`, `directedOverlapPinBound`, coherent double-counting
  identities, and `coherentConfig_directed_overlap_splitting`.
- `WalkAndPairCriterion.lean`: `cfgWalkAvg`, `IsRandomCfgDensity`, walk operator stability lemmas,
  and `config_pair_criterion`.
- `MultiColorAveraging.lean`: `averagingPinBound`, `nondomMaxOverlap`, `multiColorWeightedCorr`,
  `multiColorWeightedWalk`, and `coherentConfig_multicolor_averaging_splitting`.
- `BilinearThreeByFourWitness.lean`: `Bilinear3x4Vertex`, `matRank3x4`, `bilinear3x4ParamZ`,
  `bilinear3x4_p_eq`, `bilinear3x4Rank4PCC`, `bilinear3x4FusionGraph`,
  `bilinear3x4Rank4PCC_fusion_not_srg`, `bilinear3x4Rank4PCC_satisfies_averaging_hypotheses`,
  `bilinear3x4Rank4PCC_logarithmic_splitting`, and `bilinear3x4Rank4PCC_enters_averaging_regime`.
