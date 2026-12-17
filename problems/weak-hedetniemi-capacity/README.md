# Weak Hedetniemi conjecture for Shannon OR-capacity

Status: open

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
- **Argument (elementary empirical-slice multi-field product bound).** If $G_1, \dots, G_N$ on $[n]$ cover $E(K_n)$ with $n > m^N$ and each $G_i$ has bi-orthogonal rank $\le m$ over some finite field $\mathbb{F}_{q_i}$, lifting all $N$ components simultaneously by Steiner's palette and hat-guessing lift produces $F = L_1 \sqcup \dots \sqcup L_N$ with $C_{\mathrm{OR}}(F) \ge n^{1/N} > m$ and $C_{\mathrm{OR}}(F \times K_m) \le m \bigl(\frac{R}{R + 1}\bigr)^{1/N} < m$ without asymptotic-spectrum duality: over $\mathbb{F}_{q_i}$, combining the $(R+1)$-demand fit on $L_i \times K_m$ with the $R$-demand $K_m$-projection fit on $L_j \times K_m$ ($j \neq i$) in ambient dimension $m R$ yields $\sum_{w \in C} (1 + 1/R)^{\ell_i(w)} \le m^\ell$ for any length-$\ell$ code $C$; partitioning $C$ into the $\le (\ell + 1)^N$ empirical-count slices $(\ell_1, \dots, \ell_N)$ and picking $i$ with $\ell_i \ge \ell/N$ bounds each slice by $m^\ell \bigl(\frac{R}{R + 1}\bigr)^{\ell/N}$. Also, by Zeiss Lemma C.2, disproving exact-minimum equality at integer $m$ is equivalent to finding any pair $(G, H)$ (not necessarily with $H = K_m$) satisfying $C_{\mathrm{OR}}(G), C_{\mathrm{OR}}(H) \ge m$ and $C_{\mathrm{OR}}(G \times H) < m$, though multiplicativity of $\overline{\vartheta}$ on categorical products still requires every component of $G$ to admit some spectral bound strictly below $m$.
- **Argument (Ramsey impossibility of two-component $(A_0, \overline{A_0} \oplus Q)$ with $(\mathcal{H}^{\mathbb{F}_q}, \overline{\vartheta})$ at $m = 3$).** Joining an auxiliary graph $Q$ of capacity $q_0 = C_{\mathrm{OR}}(Q)$ to $\overline{A_0}$ requires $n_0 = |V(A_0)| > m(m - q_0)$ and $\vartheta(A_0) + \overline{\vartheta}(Q) < m$ while $\omega(A_0) \le \mathcal{H}^{\mathbb{F}_q}(A_0) \le m$. At $m = 3$, this is impossible for every $Q$: for $q_0 = 0$ ($n_0 \ge 10 > 9$), $R(4, 3) = 9$ forces $\vartheta(A_0) \ge \alpha(A_0) \ge 3$; for $q_0 \ge 1$, $\alpha(A_0) \le \vartheta(A_0) < 3 - q_0 \le 2$ forces $\alpha(A_0) = 1$ and $n_0 \le \omega(A_0) \le 3$, requiring $q_0 > 2$, which contradicts $\vartheta(A_0) \ge 1 > 3 - q_0$; and no graph has $C_{\mathrm{OR}}(Q) \in (0, 1)$.
- **Computation (two-component barriers at $m = 3, 4, 5$).**
  - At $m = 5$, the $15$-vertex odd-weight orthogonality graph $U(\mathbb{F}_2^5) \cong L(K_6)$ ($\vartheta = 3$) hits an exact double tie with $Q = K_2$ ($15 = 5(5 - 2)$ and $3 + 2 = 5$), and LP duality gives $\omega_f(U(\mathbb{F}_2^5)) = 5.0$ (versus $\omega_f(\mathrm{sym}(\mathbb{F}_3^5)) = 9.75$), capping $\omega(U(\mathbb{F}_2^5) \vee G_2) \le 5\,\omega(G_2) = 25$. In $\mathrm{sym}(\mathbb{F}_3^5)$ ($81$ vertices), the optimal $26$-vertex deletion of Zeiss's $B_{27}$ ($\vartheta \approx 5.1091 > 5$) is a strict local minimum across all $26 \times 55 = 1{,}430$ single-vertex swaps. In $\mathrm{Herm}(\mathbb{F}_4^5)$ ($176$ vertices, $\vartheta = 16$), the eigenvalue $-4$ has multiplicity $110$, keeping $\vartheta(A_0) > 5$ on tested $26$-vertex subgraphs.
  - Enlarging to the universal $GL_d(\mathbb{F}_p)$-transitive bi-orthogonal graph $B(\mathbb{F}_p, d) = \{([r], c) : r \cdot c = 1\}$ gives exact MILP independence numbers $\alpha(B(\mathbb{F}_2, 3)) = 8$ ($\omega_f = 28/8 = 3.5 > 3$) and $\alpha(B(\mathbb{F}_3, 3)) = 29$ ($\omega_f = 117/29 \approx 4.0345 > 3$), yet exhaustive Tomita Bron-Kerbosch search proves $\omega(B(\mathbb{F}_2, 3) \vee \mathrm{sym}(\mathbb{F}_5^3)) = 9 = 3^2$ and $\omega(\mathrm{sym}(\mathbb{F}_5^3) \vee \mathrm{sym}(\mathbb{F}_7^3)) = 9 = 3^2$, while tested cross-characteristic two-factor products at $d = 4, 5$ likewise stall at $16 = 4^2$ and $25 = 5^2$. Settling $m \in \{3, 4, 5\}$ via finite-field lifts therefore requires either higher co-normal powers ($N \ge 3$ components across distinct characteristics) or block-demand representations directly below $m$.
