# Weak Hedetniemi conjecture for Shannon OR-capacity

Status: parked

## Target

Resolve [Zeiss, Conjecture 2](https://arxiv.org/abs/2610.41977).
Must the Shannon OR-capacity of the categorical product of two finite
graphs tend to infinity whenever both factor capacities tend to infinity?
Theorem 3 there gives an upper bound exp((log m)^(1/2+o(1))) for the
infimum at factor threshold m. The goal is boundedness or a lower
bound tending to infinity. This is separate from the product question
for a single fractional Haemers bound.

## Strategy

**Argument to explore.** Try a Ramsey-type edge covering of a large
complete graph by graphs of bounded fitting rank over all but a small
fraction of a common family of fields. Then averaging the log ranks after
taking the categorical product with a complete graph caps the exceptional
contributions. Investigate combining the recursive triangle Ramsey
construction (see [Steiner](https://arxiv.org/abs/2608.02522),
Section 3) with field-dependent representations.

## Progress and change of direction

**Argument.** Taking one prime for each exceptional field in Zeiss's
distance construction encounters a larger-sieve barrier. If the
univariate tests assigning a set of r distinct distances in [1,L]
to a single color each use at most d roots mod each of k primes
at least P, there are at least (r²/d−r)/2 colliding pairs per
prime. The product of pair differences is at most L^(r(r−1)/2).
Thus for r≥2d one needs d log L ≥ k log(P)/2. This obstructs
getting bounded cost from simply subdividing distance residues.

**Argument.** Large odd girth with a bounded chromatic number
does not by itself give a uniform bound independent of the number
of colors, even as the girth tends to infinity. Steiner's lift in
Section 3 applied to a coloring of a complete graph on m^n words
by a differing position preserves m-colorability of the individual
color graphs. It raises the odd girth and preserves the per-position
rate up to arbitrarily small losses by taking n large. Repeat for
any prescribed odd girth.

## Exact threshold six

**Lean** in [PR #704](https://github.com/tomato414941/truth-mines/pull/704),
theorem `TruthMines.Switching.threshold_six`. A finite simple G
satisfies C(G)>6=C(K₆) and C(G×K₆)<6. This answers the case six in
[Zeiss, Section 6](https://arxiv.org/pdf/2610.41977#page=15).
All 14 modules passed the selected build and compiled audit.
This new argument uses a lift of the binary orthogonality graph U
on 32 odd vectors of length six. Pairing U with D, its complement
joined to one extra vertex, gives 38 messages in two positions.
The original U contains K₆ so that replacing U is essential.

Lift long sequences of the 38 messages by Steiner's palette idea.
Keep a large class in which distinct position sets for the same
letter differ in many positions on each side, at polynomial cost.
At the highest letter with distinct position sets, hat guessing
between the sides picks a difference where the lower letter is
predicted. Use this position in one of the two graph components.
Keep D unchanged.

The lifted U has vertices (i,x) with i a position in the word x.
For a chosen vertex z of label a, discard vertices of higher label.
Among lower labels every edge preserves the position set of a.
Within each block of constant position set, z sees only a single
label. A separate binary orthogonal change of coordinates per block
fixes the top vector at the first basis vector and puts the predicted
neighbor's next three entries equal. This permits an extra row and
column at z. Average the demands (2 at z, 0 above a, 1 elsewhere)
with weights (N+1)^a for N lift vertices. Each mean exceeds one by
at least the reciprocal of the total weight.

Combine the resulting tensor rank bound on the product with the
real orthogonality bound of cost 5 on D. The other factor provides
trivial cost 6 for the opposite sides in each bound. Their weighted
comparison bounds the squared code size at all lengths.

## Next

**Argument.** The strict improvement of this lift is far too small
for an immediate iteration. In the proof it is inverse polynomial
in the order of the lifted graph even for fixed alphabet, while the
loss in log rate from taking a color class is bounded by a constant
times (log n)/n for word length n. One needs simultaneous nontrivial
demand on many vertices, or a new construction. A top vertex gets
its own choice of coordinate change per lower block. Doing this for
several vertices would require accommodating multiple predictions
simultaneously. It would be useful to find a hat rule with structured
prediction sets, or a lift compatible with uniform rank reduction.

The exact smaller thresholds 3, 4, 5 and Conjecture 2 are left open.
**Computation (exploratory).** I tested the 27 single deletions of
the ternary list of Zeiss Appendix F (the graph B). The smallest
numerical complementary theta of the 26-vertex D side was around
5.1029 in an SDP solver. Simply deleting one vertex appears
insufficient to reuse this method for threshold five. No certified
lower bound on theta is claimed.

## Small integer thresholds (3, 4, 5) and multi-field bi-orthogonal diagnostics

- **Argument (general dimension-d bi-orthogonal Steiner demand-2 lift).** The extra-demand coordinate step from the threshold-six proof extends to every dimension $d \ge 3$ and every field $\mathbb{F}_q$: for any bi-orthogonal rank-$d$ fit $(r_v, c_v) \in \mathbb{F}_q^d \times \mathbb{F}_q^d$ ($r_v \cdot c_v = 1$, and $v \sim_U w \implies r_v \cdot c_w = r_w \cdot c_v = 0$) and any adjacent pair $a \sim_U p$, the pairing matrix of $\{r_a, r_p\}$ against $\{c_a, c_p\}$ is $I_2$, so $\dim(\{r_a, r_p\}^\perp) = \dim(\{c_a, c_p\}^\perp) = d - 2 \ge 1$ and $\{r_a, r_p\}^\perp$ cannot annihilate $\{c_a, c_p\}^\perp$ (otherwise any nonzero $r' \in \{c_a, c_p\}^\perp$ would be linearly independent of $\{r_a, r_p\}$, forcing $\dim(\{r_a, r_p, r'\}^\perp) = d - 3 < d - 2$). Hence an extra bi-orthogonal pair $(r_{\mathrm{extra}}, c_{\mathrm{extra}}) \in \{c_a, c_p\}^\perp \times \{r_a, r_p\}^\perp$ with $r_{\mathrm{extra}} \cdot c_{\mathrm{extra}} = 1$ always exists.
- **Argument (join-lifting of any base threshold $m_0$ to all $m \ge m_0$).** If $F = \bigsqcup_{r=1}^N L_r$ satisfies $C_{\mathrm{OR}}(F) > m_0$ and each component $L_r$ admits either a weighted/block demand-$(R + 1)$ bi-orthogonal fit over $\mathbb{F}_{q_r}$ in ambient dimension $m_0 R$ or $\overline{\vartheta}(L_r) < m_0$, then for every integer $m \ge m_0$ ($k = m - m_0$), setting $F_m = \bigsqcup_{r=1}^N (L_r \oplus K_k)$ gives $C_{\mathrm{OR}}(F_m) = C_{\mathrm{OR}}(F) + k > m$ and $C_{\mathrm{OR}}(F_m \times K_m) < m$ (allocating an orthogonal $k(R + 1)$-dimensional identity block to $K_k$ yields demand $R + 1$ in ambient dimension $m_0 R + k(R + 1) = m(R + 1) - m_0$). Thus settling $m_0 \in \{3, 4, 5\}$ settles every integer $m \ge m_0$.
- **Argument (elementary empirical-slice multi-field product bound).** If $G_1, \dots, G_N$ on $[n]$ cover $E(K_n)$ with $n > m^N$ and each $G_i$ has bi-orthogonal rank $\le m$ over some finite field $\mathbb{F}_{q_i}$, lifting all $N$ components simultaneously by Steiner's palette and hat-guessing lift produces $F = L_1 \sqcup \dots \sqcup L_N$ with $C_{\mathrm{OR}}(F) \ge n^{1/N} > m$ and $C_{\mathrm{OR}}(F \times K_m) \le m \bigl(\frac{R}{R + 1}\bigr)^{1/N} < m$ without asymptotic-spectrum duality: over $\mathbb{F}_{q_i}$, combining the $(R+1)$-demand fit on $L_i \times K_m$ with the $R$-demand $K_m$-projection fit on $L_j \times K_m$ ($j \neq i$) in ambient dimension $m R$ yields $\sum_{w \in C} (1 + 1/R)^{\ell_i(w)} \le m^\ell$ for any length-$\ell$ code $C$; partitioning $C$ into the $\le (\ell + 1)^N$ empirical-count slices $(\ell_1, \dots, \ell_N)$ and picking $i$ with $\ell_i \ge \ell/N$ bounds each slice by $m^\ell \bigl(\frac{R}{R + 1}\bigr)^{\ell/N}$. Also, by Zeiss Lemma C.2, disproving exact-minimum equality at integer $m$ is equivalent to finding any pair $(G, H)$ satisfying $C_{\mathrm{OR}}(G), C_{\mathrm{OR}}(H) \ge m$ and $C_{\mathrm{OR}}(G \times H) < m$.
- **Argument (disjoint-exception obstruction for fixed-family spectral projection bounds on Conjecture 2).** For general pairs $(G, H) = (\bigsqcup_\alpha A_\alpha, \bigsqcup_\beta B_\beta)$ (without requiring $H = K_m$) and any fixed finite family $\varphi_1, \dots, \varphi_K \in \Delta_{\mathrm{OR}}$, uniformly bounding every coordinate-projection minimum $\min\{\varphi_j(A_\alpha), \varphi_j(B_\beta)\} \le D$ forces $S_\alpha \cap T_\beta = \emptyset$ for $S_\alpha = \{j : \varphi_j(A_\alpha) > D\}$ and $T_\beta = \{j : \varphi_j(B_\beta) > D\}$; hence either some $\varphi_{j_0}$ bounds all $A_\alpha$ by $D$ ($C_{\mathrm{OR}}(G) \le D$) or every $\varphi_j$ bounds all $B_\beta$ by $D$ ($C_{\mathrm{OR}}(H) \le D$). Any spectral-projection refutation of Conjecture 2 must therefore let $K \to \infty$ while keeping the good-point rank $D$ bounded uniformly in $K$.
- **Argument (Ramsey impossibilities for unlifted two-component $(A_0, \overline{A_0} \oplus Q)$ at $m = 3, 4$ and fitting-rank rigidity of $\overline{\mathrm{Clebsch}_{16}}$ at $m = 5$).**
  - At $m = 3$, even before lifting ($\omega(A_0) \le 3$), $n_0 > 3(3 - q_0)$ and $\vartheta(A_0) < 3 - q_0$ is impossible for every $Q$: for $q_0 = 0$ ($n_0 \ge 10$), $R(4, 3) = 9$ forces $\vartheta(A_0) \ge \alpha(A_0) \ge 3$; for $q_0 \ge 1$, $\alpha(A_0) \le \vartheta(A_0) < 2$ forces $n_0 \le \omega(A_0) \le 3$ and $q_0 > 2$, contradicting $\vartheta(A_0) \ge 1 > 3 - q_0$.
  - At $m = 4$, any unlifted graph $A_0$ directly satisfying $C_{\mathrm{OR}}(A_0) < 4$ (including every block-$b$ fitting representation of ratio $R/b < 4$ over any field, such as $U^{(2)}(\mathbb{F}_2^7)$ with $h_2 \le 7/2$) has $\omega(A_0) \le 3$, so pairing $A_0$ with $\overline{A_0} \oplus Q$ ($\vartheta(A_0) + \overline{\vartheta}(Q) < 4$, requiring $\overline{\vartheta}(A_0) > 4$) is likewise impossible for every $Q$: for $Q = \emptyset$ ($n_0 \ge 17$, $\alpha(A_0) \le 3$), $R(4, 4) = 18$ uniquely forces $A_0 \cong P_{17}$, contradicting $\vartheta(P_{17}) = \sqrt{17} > 4$; for $q_0 \in [1, 2)$, $\alpha(A_0) \le \vartheta(A_0) < 3$ gives $\alpha(A_0) \le 2$ and $R(4, 3) = 9$ caps $n_0 \le 8$; for $q_0 \ge 2$, $\alpha(A_0) = 1$ forces $A_0 = K_{n_0}$ with $n_0 \le 3$, giving $\overline{\vartheta}(A_0) \le 3 < 4$.
  - At $m = 5$ with $Q = K_2$ ($n_0 \ge 16$, $|K| = n_0 + 2\omega(A_0) \ge 26 > 5^2$, requiring $\vartheta(A_0) < 3 \implies \alpha(A_0) \le 2$), the natural $(3, 6; 16)$ candidate $A_{16} = \overline{\mathrm{Clebsch}_{16}}$ ($\omega = 5$, $\vartheta(A_{16}) = 8/3 < 3$) has scalar minimum fitting rank $6$ over every field $\mathbb{F}$ (symmetric or asymmetric): every rank-$\le 3$ fitting matrix $N$ of $\overline{C_6}$ satisfies $\det N[\{0,2,4,1\},\{0,2,4,3\}] = -N_{1,2}N_{2,3} = 0$ and $\det N[\{0,2,4,1\},\{0,2,4,1\}] = 1 - N_{0,1}N_{1,0} - N_{1,2}N_{2,1} = 0$, restricting $\{e \in E(C_6) : N_{ij}N_{ji} \neq 0\}$ to a $3$-edge perfect matching of $C_6$; in $\overline{\mathrm{Petersen}_{10}}$, every vertex neighborhood induces $\overline{C_6}$ and each edge of $\mathrm{Petersen}_{10}$ lies in $4$ of the ten non-neighbor $6$-cycles, so rank $\le 4$ would force $4|S| = 30$, proving $\mathrm{minrank}_{\mathbb{F}}(\overline{\mathrm{Petersen}_{10}}) = 5$ and $\mathrm{minrank}_{\mathbb{F}}(\overline{\mathrm{Clebsch}_{16}}) = 6$.
- **Argument (universal dual tensor lower bound on co-normal induced subgraphs).** By Lovász's dual sandwich characterization, tensoring optimal dual vectors and handles of vertex-transitive graphs $G_1, \dots, G_K$ proves $\vartheta\bigl((\bigvee_{r=1}^K G_r)[S]\bigr) \ge |S| \prod_{r=1}^K \frac{\vartheta(G_r)}{|V(G_r)|}$ for every subset $S \subseteq \prod_{r=1}^K V(G_r)$.
- **Computation (Euclidean, Lorentzian, asymmetric bi-orthogonal, and block-$2$ spectral surplus benchmarks for $d = 3, 4, 5$).**
  - $d = 3$: surplus $N/\vartheta > 3$ begins at $p \ge 5$ in symmetric spaces ($\mathbb{F}_5$ non-zero-coord rays: $N = 25, \vartheta \approx 7.8250, N/\vartheta \approx 3.1949$; $\mathbb{F}_7$: $N = 49, \vartheta \approx 14.1833, N/\vartheta \approx 3.4548$), at asymmetric binary $B(\mathbb{F}_2, 3)$ ($N = 28, \deg = 6, \vartheta \approx 8.9706, N/\vartheta \approx 3.1213$), and fails for unlifted block-2 $U^{(2)}_{\mathrm{Type\text{-}I}}(\mathbb{F}_2^5)$ ($N = 60, \mathrm{Hoff} = 24, N/\mathrm{Hoff} = 2.5 \le 3$) and $U^{(2)}(\mathbb{F}_3^5)$ ($N = 1{,}620, N/\mathrm{Hoff} \approx 2.5667 < 3$).
  - $d = 4$: while Euclidean $\mathbb{F}_3^4$ ($N = 24, \vartheta = 6.0$) and $\mathrm{Herm}(\mathbb{F}_4^4)$ ($N = 40, \vartheta = 10.0$) tie at $N/\vartheta = 4.0$, Lorentzian $\mathrm{diag}(1,1,1,2)$ over $\mathbb{F}_3^4$ gives $N = 30, \deg = 9, \vartheta = 6.000, N/\vartheta = 5.000 > 4$ (best tested $17$-vertex subgraph $\vartheta \approx 4.5257$; best $13$-vertex $+K_1$ $\vartheta \approx 4.0057$), asymmetric binary $B(\mathbb{F}_2, 4)$ gives $N = 120, \deg = 28, \vartheta = 80/3, N/\vartheta = 4.500 > 4$ (best $17$-vertex $\vartheta = 5.000$), and unlifted block-2 $U^{(2)}_{\mathrm{Type\text{-}I}}(\mathbb{F}_2^7)$ ($h_2 \le 7/2 < 4$) gives $N = 1{,}008, \deg = 60, \mathrm{Hoff} \approx 236.7899, N/\mathrm{Hoff} \approx 4.2569 > 4$ (blocked from two-component completion by the unlifted $m = 4$ Ramsey obstruction above).
  - $d = 5$: norm-$2$ rays in $\mathbb{F}_3^5$ form $\mathrm{SRG}(36, 15, 6, 6)$ ($N = 36, \vartheta = 6.000, N/\vartheta = 6.000 > 5$); asymmetric binary $B(\mathbb{F}_2, 5)$ gives $N = 496, \deg = 120, \mathrm{Hoff} \approx 78.6889, N/\mathrm{Hoff} \approx 6.3033 > 5$ (best tested $26$-vertex $\vartheta \approx 5.5862$); block-2 $U^{(2)}_{\mathrm{Type\text{-}I}}(\mathbb{F}_2^9)$ ($h_2 \le 9/2 < 5$, $N = 16{,}320$) reaches $\vartheta \approx 6.0023$ on $26$-deletions of $16$-regular Heisenberg-$27$ orbits; and across all $9{,}801$ asymmetric ternary bi-orthogonal pairs in $B(\mathbb{F}_3, 5)$, Zeiss's $26$-vertex deletion of $B_{27}$ ($\vartheta \approx 5.1029\text{--}5.1066 > 5$) remains a strict local minimum under eigenvector-guided descent. Two-form algebraic and random overlays ($N = 3$ components, $n = 28, 65, 126$) over $\mathbb{F}_4, \mathbb{F}_5, \mathbb{F}_7, \mathbb{F}_{11}$ remain above target $\vartheta < m$ ($\vartheta \approx 8.0\text{--}12.86$) due to $(1 - 1/q)^2$ non-edge density.
