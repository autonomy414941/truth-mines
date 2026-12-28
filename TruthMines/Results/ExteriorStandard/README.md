# Zero exclusion for symmetric powers against degree-five exterior-square lifts and lift-free higher-rank partners

[Statement](Statement.lean) and complete mathematical proof and witness blueprint
for `Claim.exteriorStandard` and `Claim.liftFreeBounded`.

## Statement summary

1. **`Claim.exteriorStandard` (all symmetric powers $m \ge 3$ against degree-five
   exterior-square / genus-two Siegel standard lifts $W_5$):**
   Assume $-3 \le w_j \le 5$, arbitrary unbounded real degree-two traces $a_j$,
   and $z_j^2 \le P_m(a_j) w_j^2$ with $P_m(a) = V_m(a)^2$. Using the diagonal
   companion $w^2$ (pole $1$), the even symmetric-power traces
   $U_k(a) = V_{2k}(a)$ for $0 \le k \le 2m + 56$ (pole $1$ at $k = 0$, pole $0$
   otherwise), and the mixed traces $w U_k(a)$ for $0 \le k \le m + 12$ (pole $0$)
   at growth budget $L / (m + 1)$, the pole-cleared function representing $z$ has
   no real zero on $[-10^{-22} / L, 0]$.
2. **`Claim.liftFreeBounded` (all $m \ge 1$ against arbitrary bounded-trace
   partners $0 \le Q \le ((m + 1) / 2)^2$ with zero mixed companions):**
   Assume $0 \le Q_j \le ((m + 1) / 2)^2$, arbitrary unbounded real $a_j$, and
   $z_j^2 \le P_m(a_j) Q_j$. Using only the diagonal companion $Q$ (pole $1$)
   and the single-form even symmetric powers $U_k(a)$ for $0 \le k \le 12m + 6$
   at growth budget $L / (m + 1)$, the pole-cleared function representing $z$
   has no real zero on $[-1 / (10^{20} (m + 1)^{14} L), 0]$.

## Comparison with prior art and sharpness of $m \ge 3$

In [Thorner, IMRN 2025](https://arxiv.org/abs/2404.06482v2),
[Thorner–Zhao, arXiv:2601.04189v1](https://arxiv.org/abs/2601.04189v1),
[Wattanawanichkul, arXiv:2504.05606v3](https://arxiv.org/abs/2504.05606v3)
(Theorem 1.3), [SymmetricTensor](../SymmetricTensor/README.md), and
[SymplecticSpinor](../SymplecticSpinor/README.md), self-dual Rankin–Selberg
convolutions without exceptional zeros required either $\mathrm{GL}_2$ tensor
factors (ratio $\rho = 2$) or degree-four symplectic spinor transfers $\Sigma$
on $\mathrm{GL}_4$ whose exterior square $\Lambda^2(\Sigma) = \mathbf{1} \boxplus W_5$
supplied an auxiliary lift (ratio $\rho = 9/4$). Neither covers:

* self-dual convolutions against the **degree-five standard (reduced
  exterior-square) $\mathrm{GSp}_4$ lift $W_5$** on $\mathrm{GL}_5(\mathbb{A}_F)$
  ([Kim, *J. Amer. Math. Soc.* 16 (2003), Theorem 5.3.1](https://doi.org/10.1090/S0894-0347-02-00410-1);
  [Pitale–Saha–Schmidt, *Mem. Amer. Math. Soc.* 232 (2014), no. 1090](https://arxiv.org/abs/1106.5611);
  [Böcherer–Heim, *Math. Z.* 254 (2006), 485–503](https://doi.org/10.1007/s00209-006-0951-9)),
  which has no known automorphic $\Lambda^2(W_5)$ or $\mathrm{Sym}^2(W_5)$ lift
  on $\mathrm{GL}_{10}$ or $\mathrm{GL}_{15}$; or
* self-dual convolutions against **general higher-rank regular algebraic
  self-dual cuspidal representations $\Pi'$ on $\mathrm{GL}_d(\mathbb{A}_F)$**
  ($d \ge 4$ orthogonal or $d \ge 5$ arbitrary), where no mixed auxiliary lift
  exists at all.

**Sharpness of $m \ge 3$ on $W_5$:** On $[-3, 5]$, the unique ratio-minimizing
cubic envelope is
$$
225 - (19 - 2 w) w^2 = (5 - w)(w + 3)(15 - 2 w) \ge 0 ,
$$
attained simultaneously at $w = -3$ and $w = 5$, giving effective ratio
$\rho = 225 / 19 \approx 11.8421 < 16 = (3 + 1)^2$. For $m \in \{1, 2\}$,
$|V_m(a)| \le m + 1 \le 3$ on $[-2, 2]$, so $[-3, 3] \subset [-3, 5]$; drawing
$a \sim \mu_{\mathrm{ST}}$ from the Sato–Tate measure on $[-2, 2]$ and setting
$w = \pm |V_m(a)| \in [-3, 3]$ with probability $1/2$ each and
$z = -V_m(a)^2$ gives $\mathbb{E}[1] = 1$,
$\mathbb{E}[w^2] = \mathbb{E}[P_m(a)] = 1$, $\mathbb{E}[U_k(a)] = 0$ for all
$k \ge 1$, $\mathbb{E}[w U_k(a)] = 0$ for all $k \ge 0$, and
$\mathbb{E}[z] = -1$, obstructing the entire infinite companion cone at
$m \in \{1, 2\}$. Moreover, without the mixed companions $w U_k(a)$, any
lift-free bound with $0 \le Q \le 25$ fails for $m \in \{3, 4, 5\}$ as well, so
both claims cover genuinely disjoint regimes.

## Automorphic realization and relative disk bounds

Let $F$ be a totally real number field and $\pi$ a non-CM regular algebraic
cuspidal representation of $\mathrm{GL}_2(\mathbb{A}_F)$, so $\Pi = \mathrm{Sym}^m\pi$
and $\rho_k = \mathrm{Sym}^{2k}\pi \otimes \omega_\pi^{-k}$ are cuspidal for all
$m, k \ge 1$ with $\theta_{\mathrm{Sym}^n\pi} = 0$ at every place
([Newton–Thorne, Theorem A](https://arxiv.org/abs/2212.03595); Blasius 2006;
Caraiani 2012). Index $\iota$ by good prime powers $(v, k)$ ($v \notin \mathcal{S}$,
$k \ge 1$) under $w_{\mathrm{disk}} = 200(s - 1)$ (`Re s ≥ 0.945` on
`|w_disk - 1| ≤ 12`), setting $z_{(v,k)} = 0$ at
$v \in \mathrm{Ram}_{\mathrm{fin}}(\xi) \setminus \mathcal{S}$ where the twisted
local factor is $1$:

* **In `Claim.exteriorStandard`:** Let $\Sigma$ be a unitary cuspidal symplectic
  representation of $\mathrm{GL}_4(\mathbb{A}_F)$ of trivial symplectic
  multiplier tempered at unramified finite places, with
  $\Lambda^2(\Sigma) = \mathbf{1} \boxplus W_5$ ($\mathbf{1} \not\hookrightarrow W_5$,
  Kim 2003). At every unramified prime power $v^k$, the five Satake parameters
  $\{1, \alpha_1 \alpha_2, \alpha_1 \alpha_2^{-1}, \alpha_1^{-1} \alpha_2, \alpha_1^{-1} \alpha_2^{-1}\}$
  have $k$-th power sum $w_{(v,k)} = 1 + (\alpha_1^k + \alpha_1^{-k})(\alpha_2^k + \alpha_2^{-k}) \in [-3, 5]$.
  By Luo–Rudnick–Sarnak on $\mathrm{GL}_5$, $2 \theta_{W_5} \le 12/13 < 0.945$,
  clearing all omitted and archimedean factors on `closedBall 1 12`. Since
  $\rho_k$ is cuspidal of degree $2k + 1 > 5$ for all $k \ge 3$, assuming no
  isobaric constituent of $W_5$ is isomorphic to $\rho_1$ or $\rho_2$ makes
  every companion $L(s, \rho_k \times W_5)$ ($0 \le k \le m + 12$) entire; when
  $W_5$ is cuspidal on $\mathrm{GL}_5$ (generic non-CAP, non-endoscopic
  $\mathrm{GSp}_4$ eigenforms) and $W_5 \not\cong \rho_2 \otimes \psi$, the
  target $L(s, \mathrm{Sym}^m\pi \times (W_5 \otimes \xi))$ is entire for all
  $m \ge 3$ (unconditionally for $m \ne 4$ by $m + 1 \ne 5$). The two-step
  Phragmén–Lindelöf and Cauchy–Schwarz argument of
  [SymplecticSpinor/README.md](../SymplecticSpinor/README.md) yields effective
  budget $L = C_F((m + 1)^2 D + (m + 1) H)$.
* **In `Claim.liftFreeBounded`:** Let $\Pi'$ be any regular algebraic
  (conjugate-)self-dual cuspidal representation of $\mathrm{GL}_d(\mathbb{A}_F)$
  of arbitrary degree $d \ge 2$. By
  [Caraiani, *Duke Math. J.* 161 (2012), 2311–2413](https://arxiv.org/abs/1010.2188),
  $\Pi'$ satisfies generalized Ramanujan ($\theta_{\Pi'} = 0$) at every place,
  so $0 \le Q_{(v,k)} = |a_{\Pi'}(v^k)|^2 \le d^2$ for all $v \notin \mathcal{S}, k \ge 1$
  and $2 \theta_{\Pi'} = 0 < 0.945$ (for general tempered non-cohomological
  $\Pi'$ of degree $d \le 5$, Luo–Rudnick–Sarnak likewise gives
  $2 \theta_{\Pi'} \le 12/13 < 0.945$). For every $m \ge 2d - 1$,
  $d^2 \le ((m + 1) / 2)^2$ and $\deg(\mathrm{Sym}^m\pi) = m + 1 \ge 2d > d = \deg(\Pi')$,
  so $L(s, \mathrm{Sym}^m\pi \times (\Pi' \otimes \xi))$ is unconditionally
  entire for every Hecke character $\xi$ without any twist-inequivalence
  hypothesis.

## Proof and witness blueprint (for Lean implementation)

1. **`Claim.exteriorStandard` for $m \ge 4$ (`ExteriorMargin.lean`):**
   * Envelope lemma: $225 - (19 - 2 w) w^2 = (5 - w)(w + 3)(15 - 2 w) \ge 0$
     and $w + 3 \ge 0$ on $[-3, 5]$.
   * Penalty lemma (`exterior_penalty`): for $p, q, v \ge 0$, $z^2 \le p q$,
     $(19 - 2 w) q \le 225$, $w \ge -3$, and $M = 2^{26} = 67108864$:
     $$
     0 \le M(p + q + 2 z) + 2 v p w - (19 v p - 225 v) + \frac{625}{4 M} v^2 p .
     $$
   * Multiplier and $16$-character window: set
     $v(a) = F_7(a) = (\sum_{k=0}^6 U_k(a))^2 = 7 U_0 + 18 U_1 + 26 U_2 + 31 U_3 + 33 U_4 + 32 U_5 + 28 U_6 + 21 U_7 + 15 U_8 + 10 U_9 + 6 U_{10} + 3 U_{11} + U_{12}$
     and $H_{16}(a) = \sum_{p=13}^{28} U_{m+p}(a)$ (requiring $U_k$ through
     $2m + 56$ and $w U_k$ through $m + 12$). For every $j \le m$,
     $U_j P_m = (2j + 1) P_m - \sum_{s=0}^{j-1} 2(j - s) U_s - \sum_{r=0}^{j-1} (j - r) U_{m-r} + \sum_{s=1}^j (j + 1 - s) U_{m+s}$.
     Of the $256$ ordered pairs in $H_{16}(a)^2$, the $146$ pairs with
     $|p - q| \le 5 \le m + 1$ cover all twelve high characters
     $U_{m+1}, \dots, U_{m+12}$ simultaneously at $U_0$-cost $16$. Across every
     $m \ge 4$ (checked explicitly for $4 \le m \le 11$ and uniformly for all
     $m \ge 12$ where $D_0 = 2814$ and $h_1 = 20615$),
     $146 D_0 - 16 \max_{1 \le s \le 12} D_{m+s} \ge 580 > 0$
     (giving $U_0$-deficit $\le -580 / 146 \approx -3.9726$, while
     $\frac{625}{4 M} [U_0](F_7^2 P_m) \le \frac{625 \cdot 398567}{2^{28}} \approx 0.9280 < 1$,
     net deficit $< -3.04$ out of $2 M$).
2. **`Claim.exteriorStandard` at threshold $m = 3$ (`ExteriorThree.lean`):**
   * By `SixthAndFifthTensor.affine_interval_nonneg` and odd parity
     $V_3(-a) = -V_3(a)$, $Q_3(a, w) + 2 z \ge 0$ for all $z^2 \le P_3(a) w^2$
     reduces to $\Psi_3(a, w) := Q_3(a, w) - 2 V_3(a) w \ge 0$ on
     $\mathbb{R} \times [-3, 5]$.
   * With denominator $D = 10^8$, set exact integer weights (`K_U = 20`,
     `K_W = 10`, pole sum $(100315465 + 99668456) / (2 \cdot 10^8) = 199983921 / 200000000 < 1$):
     `c_1 = 100315465`, `c_{w²} = 99668456`,
     `c_U[1..20] = [100245868, 100215060, 100237928, 0, 162108, 368174, 594048, 798593, 951480, 1026110, 1011820, 922836, 777900, 608516, 444376, 297772, 181614, 98686, 42187, 12019]`,
     `b_W[0..10] = [61906, 163800, 236276, 295249, 328119, 312399, 255793, 193049, 141090, 83034, 34854]`.
   * In the modified Chebyshev basis $\tilde{C}_0 = 2, \tilde{C}_1 = a, \tilde{C}_{n+1} = a \tilde{C}_n - \tilde{C}_{n-1}$
     ($\tilde{C}_i \tilde{C}_j = \tilde{C}_{i+j} + \tilde{C}_{|i-j|}$),
     $2 D \Psi_3(a, w) = \sum_{i=0}^{40} d_{0,i} L_i(a, w)^2 + (5 - w)(w + 3) \sum_{j=0}^{19} d_{1,j} M_j(a)^2$
     is verified bit-exactly over $\mathbb{Q}$ via strictly positive rational
     `LDL^T` Gram matrices $G_0 \succ 0$ ($41 \times 41$, $\min d_{0,i} = 9.776 \times 10^{-7}$)
     and $G_1 \succ 0$ ($20 \times 20$, $\min d_{1,j} = 1.751 \times 10^{-7}$).
3. **`Claim.liftFreeBounded` for all $m \ge 1$ (`LiftFree.lean`):**
   * Bounded penalty lemma: for $p \ge 0$, $0 \le q \le B^2$, $v \ge 0$,
     $z^2 \le p q$, and $M_{\mathrm{pen}} = 4 (m + 1)^{10}$,
     $0 \le M_{\mathrm{pen}}(p + q + 2 z) - v(p - B^2) + \frac{1}{4 M_{\mathrm{pen}}} v^2 p$.
   * Setting $v(a) = P_m(a)^2$, $B = (m + 1) / 2$, and window
     $H_{3(m+1)}(a) = \sum_{p=1}^{3(m+1)} U_{3m+p}(a)$ (max character index
     $12m + 6$), we have $[U_0](P_m^2) = m + 1$,
     $[U_0](P_m^3) = \frac{(m + 1)((m + 1)^2 + 1)}{2}$,
     $h_1 = [U_{m+1}](P_m^3) = \frac{(m + 1) m (5(m + 1)^2 + 3(m + 1) + 4)}{12} \ge [U_{m+s}](P_m^3)$
     ($1 \le s \le 2m$), and $\mathrm{cov} = 3(m + 1)(2m + 3) - (m + 1)(m + 2)$
     covering pairs out of $9(m + 1)^2$, yielding the exact factored identity
     $$
     4\bigl(\mathrm{cov} \cdot D_0 - 3(m + 1) h_1\bigr) = (m + 1)^2 \bigl(4(m + 1)^2 + 9(m + 1) + 8\bigr) > 0 .
     $$
4. **`Witness.lean`:** Finite Sato–Tate quadratures on `Fin q × Bool × Bool`
   (with $w = \pm 1 \in [-3, 5]$, $w^2 = 1$, $q = 2m + 58$) and `Fin q × Bool`
   (with $Q = 1 \le ((m + 1) / 2)^2$, $q = 12m + 8$) inhabit `ExteriorSystem`
   and `LiftFreeSystem` for every $m$ with nonconstant target $w_{\mathrm{disk}} + 7$.
