# Hedetniemi's identity for the fractional Haemers bound

Status: parked

## Target

Is the complementary fractional Haemers bound over a fixed field
of a categorical product always the smaller of the two bounds?
See [Zhu, Question 6.7](https://arxiv.org/abs/2502.16078),
[Simonyi, §3](https://arxiv.org/abs/1911.00944)
and [Csonka and Simonyi, §4.3 and Problem 5](https://arxiv.org/abs/2312.09224)
on spectral points and the Hedetniemi property.

## Central gap

Projection gives the upper bound. [Zeiss](https://arxiv.org/abs/2610.41977)
disproves the product identity for Shannon OR-capacity and for an
interpolated spectral point. The interpolation uses several different
fields and does not settle the product identity for the fractional
Haemers bound over one fixed field.

By finite-dimensional hyperplane separation on the fiber excess cone
over the algebraic closure $L = \overline{K}$, the general fixed-field
identity reduces completely to a single-graph nonuniform subspace
compression problem: whether $\mathrm{bound}(G, L)$ always equals

$$\mathrm{bound}_{\mathrm{loc}}(G, L) := \inf_{(E, X, S),\; a_v \ge 1} \max_{v \in V} \frac{a_v + c_v}{a_v},$$

where $X_v \le S_u$ on edges of $G$, $b_v = \dim(X_v \cap S_v)$,
$a_v = \dim X_v - b_v$, and $c_v = \dim S_v - b_v$.

## Ruled out

- **Argument.** Taking just the overlap in a single fiber can lose
  almost all of the demand. Take $m$ labels, each with $d - 1$ private
  directions and one common direction. Their total span has dimension
  $m(d - 1) + 1 < m d$ yet every overlap with all other labels is a line.
- **Argument.** No field-independent monotone submodular (polymatroid)
  inequality can prove $\mathrm{bound}_{\mathrm{loc}}(G, L) = \mathrm{bound}(G, L)$
  in general. On the binary orthogonality graph $U_6$ ($32$ odd-weight
  vectors in $\mathbb{F}_2^6$) or the $84$-vertex weight-$3$ orthogonality
  graph $G_9$ on $\binom{[9]}{3}$ ([Bukh and Cox, Prop. 17](https://arxiv.org/abs/1802.00476)),
  $\mathrm{bound}(G_9, \mathbb{F}_2) \le 9 < 28/3 \le \mathrm{bound}(G_9, \mathbb{F}_3)$
  (since $\overline{G_9}$ has $\mathbb{F}_3$-rank at most $9$ via $\langle 1_X, 1_Y \rangle - 1 \pmod 3$
  on the zero-sum hyperplane). Thus the $\mathbb{F}_2$-linear rank function is a
  valid polymatroid violating the excess inequality at $t = \mathrm{bound}(G_9, \mathbb{F}_3)$.
- **Argument.** Random functional slicing $I(\varphi) = \{v : \varphi(S_v) = 0,\; \varphi(X_v) \neq 0\}$
  over $\mathbb{F}_q$ produces independent sets with $N_G(I(\varphi)) \subseteq \{v : \varphi(S_v) \neq 0\}$,
  but $\Pr[v \in I(\varphi)] = q^{-(b_v + c_v)}(1 - q^{-a_v})$ incurs an exponential factor
  $q^{b_v + c_v}$ (any linear reduction to independent sets would falsely force
  $\mathrm{bound}(G, L) \ge \chi_f(G)$, contradicting $\mathrm{bound}(U_6, \mathbb{F}_2) = 6 < 8 = \chi_f(U_6)$).
- **Argument.** Orthogonal direct-sum padding $E \oplus (L^{B_0})^{\oplus K_{\max}}$
  with $(K_{\max} - k_v)$ active copies of an auxiliary $(B_0, A_0)$-representation $R$
  still forces $\widetilde{S}_v$ to pay $B_0 - A_0$ in each of the $k_v$ idled copies to
  block neighbors $u \sim v$ with $k_u < k_v$, giving $\widetilde{a}_v + \widetilde{c}_v = K_{\max} B_0 + c_v \ge r \widetilde{a}_v$.
- **Argument.** Tensor-complement packing $\mathcal{X}_v = (X_v \otimes L^{B_0}) + (T_v \otimes X^R_v)$
  in $E \otimes_L L^{B_0}$ with $E = (X_v + S_v) \oplus T_v$:
  using $\mathcal{S}_v = (S_v \otimes L^{B_0}) + (E \otimes K^R_v)$ creates an overlap
  $X'_v \otimes K^R_v$ of dimension $a_v(B_0 - A_0)$ and yields ratio
  $1 + (r c_v + (r - 1) f_v)/(a_v + f_v) > r$. Avoiding that overlap via
  $\mathcal{S}_v = (S_v \otimes L^{B_0}) \oplus (T_v \otimes K^R_v)$ requires complements
  $K_v = S_v \oplus T_v$ of $X_v$ with $T_w \subseteq \bigcap_{v \sim w} K_v$, equivalently dual
  subspaces $Y_v = K_v^\perp \subseteq S_v^\perp$ ($\dim Y_v = a_v$) satisfying
  $\dim(\sum_{v \sim w} Y_v) \le \dim(\sum_{v \sim w} X_v)$. This fails on $P_5 = (3-0-1-2-4)$
  in $L^4$: $X_3 = \mathrm{span}(e_3, e_4)$, $X_0 = X_2 = \mathrm{span}(e_1)$, $X_1 = \mathrm{span}(e_2)$,
  $X_4 = \mathrm{span}(e_1 + e_3, e_4)$ uniquely forces $Y_0 = \mathrm{span}(e_1^*)$ and
  $Y_2 = \mathrm{span}(e_1^* - e_3^*)$, giving $\dim(Y_0 + Y_2) = 2 > 1 = \dim(X_0 + X_2)$.

## Complete factor and vertex-transitive factors

- **Lean** in [Merged PR #637](https://github.com/tomato414941/truth-mines/pull/637),
  branch `hedetniemi-haemers`: `complete_factor` and `clique_threshold` prove
  $\mathrm{bound}(G \times H, K) = \min(\mathrm{bound}(G, K), \mathrm{bound}(H, K))$
  whenever one factor has a clique reaching the smaller bound (covering Zeiss's $G \times K_m$ family).
- **Lean** in [Merged PR #647](https://github.com/tomato414941/truth-mines/pull/647),
  branch `transitive-haemers`: `transitive_product` proves the exact identity when both
  $G$ and $H$ are vertex-transitive, over any field $K$. Moreover, `Fibres.lean`
  (`cell`, `first_edge`, `second_edge`, `closure_lower`, `edge_cost`) is already proved
  for arbitrary finite graphs $G, H$.

## Verified reductions and partial positive classes

- **Argument (Exact Hahn–Banach equivalence without closure gap).**
  Write $\mathrm{excess}_t(X_v, S_v) = (t - 2)(\dim X_v - b_v) + \dim X_v - \dim S_v = t a_v - (a_v + c_v)$.
  In `transitive_estimate`, strict positivity of vertex weights is unnecessary: any
  $\alpha \in \mathbb{R}_{\ge 0}^V \setminus \{0\}$ and $\beta \in \mathbb{R}_{\ge 0}^W \setminus \{0\}$
  satisfying $\sum_v \alpha_v \mathrm{excess}_t(X_v, S_v) \le 0$ on $G$ and
  $\sum_w \beta_w \mathrm{excess}_t(S'_w, T'_w) \le 0$ on $H$ give
  $(\sum_v \alpha_v)(\sum_w \beta_w)(t |D| - |N|) \le 0$ via `cell`.
  Because the set $\mathcal{C} \subseteq \mathbb{R}^V$ of excess vectors over $L = \overline{K}$
  satisfies $0 \in \mathcal{C}$ and $\mathcal{C} + \mathcal{C} \subseteq \mathcal{C}$ (direct sums),
  $\mathcal{C} \cap \mathbb{R}_{>0}^V = \emptyset$ implies $\mathrm{conv}(\mathcal{C}) \cap \mathbb{R}_{>0}^V = \emptyset$
  (perturb convex weights in open $\mathbb{R}_{>0}^V$ to rationals and clear denominators).
  Finite-dimensional separation (`geometric_hahn_banach_open`) then supplies $\alpha \in \mathbb{R}_{\ge 0}^V \setminus \{0\}$.
  Since $\mathrm{excess}_t(X_v, S_v) > 0$ forces $a_v \ge 1$, existence of $\alpha$ at
  $t = \mathrm{bound}(G, L)$ is equivalent to $\mathrm{bound}_{\mathrm{loc}}(G, L) = \mathrm{bound}(G, L)$.
- **Argument (Joins $H_0 \oplus K_m$ with vertex-transitive base $H_0$).**
  If $H_0$ is vertex-transitive with $t_0 = \mathrm{bound}(H_0, L)$, then $G = H_0 \oplus K_1$
  satisfies $\mathrm{bound}(G, L) = t_0 + 1$ and admits exact dual weights $\alpha_v = t_0 / |V(H_0)|$
  ($v \in V(H_0)$) and $\alpha_\star = 1$: quotienting $E$ by $Z_\star = X_\star \cap S_\star$
  sets $\overline{b}_\star = 0$ without decreasing $\mathrm{excess}_t$ on $V(H_0)$ (since $Z_\star \le X_\star \le S_v$
  for all $v \sim \star$), and restricting $(\overline{X}_v, \overline{S}_v \cap \overline{S}_\star)$ inside
  $\overline{S}_\star$ yields both $c_\star \ge t_0 \bar{a}$ and
  $|V(H_0)|^{-1} \sum_{v \in V(H_0)} \mathrm{excess}_{t_0 + 1}(X_v, S_v) \le \bar{a} - a_\star$,
  which telescope with $t_0 a_\star - c_\star$. Induction extends this to $H_0 \oplus K_m$.
- **Argument and computation (Monomial / independent-set subspaces on all graphs).**
  For coordinate subspaces generated by any family of independent sets $I_1, \dots, I_M \in \mathcal{I}(G)$
  on any finite graph $G$, $a_v = |\{i : v \in I_i\}|$ and $a_v + c_v = |\{i : v \in N_G[I_i]\}|$.
  We proved $\inf \max_v (a_v + c_v)/a_v = \chi_f(G)$ for every graph $G$: let $\alpha \in \Delta(V)$
  be any optimal fractional clique ($\alpha(K) \le 1/\chi_f(G)$ for all $K \in \mathcal{I}(G)$).
  For any $I \in \mathcal{I}(G)$, set $U = V \setminus N_G[I]$; averaging over an optimal fractional
  coloring of $G[U]$ (cost $\le \chi_f(G)$) gives $J \in \mathcal{I}(G[U])$ with
  $\alpha(J) \ge \alpha(U)/\chi_f(G)$, and $I \sqcup J \in \mathcal{I}(G)$ yields
  $\alpha(I) + \alpha(U)/\chi_f(G) \le 1/\chi_f(G)$, i.e. $\chi_f(G)\alpha(I) \le \alpha(N_G[I])$.
  Verified numerically across $205$ test graphs (Moser spindle, Grötzsch $M(K_3)$, $M(C_5)$,
  Petersen, $L(K_5)$, and $200$ random asymmetric graphs on $7$–$13$ vertices) with zero gaps.
- **Computation (Exact dual weights on critical non-vertex-transitive graphs).**
  Polymatroid LP verifies $\mathrm{bound}_{\mathrm{loc}} = \mathrm{bound}$ with exact rational dual
  weights on $W_5$ ($t = 7/2$, $\alpha = (1,1,1,1,1,2)/7$), Moser spindle ($t = 7/2$, uniform $1/7$),
  and $M_3(K_3)$ ($t = 22/7$, layer weights $(1, 2, 4)$ and apex weight $1$, matching the layer
  multiplicities `width 1 3 2` in `TruthMines/MycielskiHaemers/Widths.lean`).

## Next

1. Decide $\mathrm{bound}_{\mathrm{loc}}(G, L) \stackrel{?}{=} \mathrm{bound}(G, L)$ on a
   non-vertex-transitive graph where $t_{\mathrm{poly}}(G) < \mathrm{bound}(G, L)$ (so field
   representability is genuinely active), such as an asymmetric induced subgraph of $G_9$
   over $L = \overline{\mathbb{F}_3}$ or Zeiss's $27$-vertex non-vertex-transitive $\mathbb{F}_3$-orthogonality
   graph $B$ ($\mathrm{bound}(B, \mathbb{F}_3) = 5$, degrees $\{11, 12, 13\}$, $\chi_f(B) = 13/2$) over
   $\overline{\mathbb{F}_2}$.
2. On the positive side, match the dual-weight layer multiplicities $(1, 2, 4, 1)$ on $M_3(K_3)$
   by testing whether generic block-band changes of basis (`MycielskiHaemers/Layers.lean`) can
   equalize nonuniform $(a_v, b_v)$ using polynomial determinant nonvanishing (`simultaneous`)
   without requiring fixed vertex-independent subspaces $T_w \subseteq \bigcap_{v \sim w} K_v$.
