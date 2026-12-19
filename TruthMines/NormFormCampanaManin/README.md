# Exact Log-Manin Asymptotics for Weak Campana Points and Powerful Values of Galois Norm Forms

Let $E / K$ be a Galois extension of number fields of degree $d = [E : K] \ge 2$ with Galois group
$G = \operatorname{Gal}(E/K)$, let $\omega = (\omega_i)_{i \in \iota}$ be a $K$-basis of $E$ with
associated norm form

$$
N_\omega(x) = N_{E/K}\!\left(\sum_{i \in \iota} x_i \omega_i\right),
$$

and let $m \ge 2$ be an integer Campana weight. Write
$\Delta_m^\omega = \left(1 - \frac{1}{m}\right) Z(N_\omega)$ for the Campana boundary
$\mathbb Q$-divisor on $\mathbb P_K^{d-1}$ and $H_\omega$ ([`projToricHeight`](NormTorusHeight.lean))
for Batyrev and Tschinkel's adelically metrized anticanonical toric height on
$\mathbb P^{d-1}(K) \cong T(K) = E^\times / K^\times$. For any finite set of places $S$ of $K$
containing the archimedean places and the finite bad basis places
([`badBasisPlaces`](NormTorusHeight.lean) $\omega \subseteq S$), let
$N((\mathbb P_K^{d-1}, \Delta_m^\omega), H_\omega, B, S)$ ([`weakCampanaCount`](NormTorusHeight.lean))
count weak Campana $\mathcal O_{K, S}$-points of height at most $B$.

Define the Galois-orbit log-Manin exponent ([`orbitExponent`](OrbitExponent.lean))

$$
b(G, m) = \#\Bigl(\Bigl\{w : G \to \mathbb N \;\Big|\; \min_{g \in G} w(g) = 0,\; \sum_{g \in G} w(g) = m\Bigr\} \Big/ G\Bigr),
$$

where $G$ acts on the left by $(y \cdot w)(g) = w(g y)$.

* [`weak_campana_log_manin_power_saving`](Main.lean) and
  [`weak_campana_log_manin_asymptotic`](Main.lean) prove unconditionally for **every** Galois
  extension $E / K$ of degree $d \ge 2$ and **every** weight $m \ge 2$ that there exist a real
  polynomial $P \in \mathbb R[X]$ of exact degree $b(G, m) - 1$ with strictly positive leading
  coefficient $c = \operatorname{lc}(P) > 0$, and constants $\delta > 0$, $C > 0$, such that for
  all $B \ge 2$,

  $$
  \Bigl|N\bigl((\mathbb P_K^{d-1}, \Delta_m^\omega), H_\omega, B, S\bigr) - B^{1/m} P(\log B)\Bigr|
  \le C B^{1/m - \delta},
  $$

  and in particular

  $$
  N\bigl((\mathbb P_K^{d-1}, \Delta_m^\omega), H_\omega, B, S\bigr)
  \sim c\, B^{1/m} (\log B)^{b(\operatorname{Gal}(E/K), m) - 1} \qquad (B \to \infty)
  $$

  with **empty excluded thin set** ($Z = \emptyset$).
* When $K = \mathbb Q$ and $\omega_{\mathbb Z}$ is a $\mathbb Z$-basis of the ring of integers
  $\mathcal O_E$, [`badBasisPlaces_ratBasisOfIntBasis`](NormTorusHeight.lean) shows that
  `badBasisPlaces` equals the single archimedean place $S_\infty = \{\infty\}$, and
  [`isWeakCampanaPoint_primToProj_iff`](NormTorusHeight.lean) together with
  [`primPowerfulNormCount_eq_two_mul_weakCampanaCount`](NormTorusHeight.lean) identifies weak
  Campana $\mathbb Z$-points $2$-to-$1$ with primitive integer vectors $x \in \mathbb Z^d_{\mathrm{prim}}$
  whose norm $|N_{\omega_{\mathbb Z}}(x)|$ is $m$-full ([`Campana.Full`](../Core/NumberTheory/Campana/Powerful.lean)).
  Consequently, [`powerful_values_norm_form_power_saving`](Main.lean) and
  [`powerful_values_norm_form_asymptotic`](Main.lean) establish

  $$
  \#\bigl\{x \in \mathbb Z^d_{\mathrm{prim}} : H(x) \le B,\; |N_{\omega_{\mathbb Z}}(x)| \text{ is } m\text{-full}\bigr\}
  = B^{1/m} Q(\log B) + O\!\left(B^{1/m - \delta}\right)
  \sim 2 c\, B^{1/m} (\log B)^{b(\operatorname{Gal}(E/\mathbb Q), m) - 1}
  $$

  unconditionally across all Galois extensions $E / \mathbb Q$ of degree $d \ge 2$ and all
  $m \ge 2$.

## Comparison with existing results

* **Streeter (2022) — open composite non-coprime regime $\gcd(d, m) > 1$:**
  [Sam Streeter, *Math. Z.* **301** (2022), 627–664, Theorem 1.1, Corollary 1.3, and Note 5.16](https://doi.org/10.1007/s00209-021-02922-4)
  proved the weak Campana asymptotic and $m$-full norm-form corollary **only when $d = [E : K]$ is
  prime or $\gcd(d, m) = 1$**, where every boundary weight vector $w \in \Gamma_{M^\circ}(G, m)$
  has trivial stabilizer $H_w = \{1\}$ in $G$, collapsing the log-Manin exponent to the cyclic
  value $\frac{1}{d}\bigl(\binom{d+m-1}{d-1} - \binom{m-1}{d-1}\bigr)$ and allowing every orbit
  contribution to be regularized directly by a single power of a Hecke $L$-function over $E$.
  Streeter explicitly observed in Note 5.16 that the composite non-coprime case $\gcd(d, m) > 1$
  remained open because intermediate stabilizer subgroups $1 \ne H_o \subsetneq G$ arise: already
  for quartic Galois fields over $\mathbb Q$ with squareful norms ($d = 4, m = 2$), the exponent
  bifurcates by Galois group structure between $b(C_4, 2) = 3$ ($\asymp B^{1/2} (\log B)^2$) and
  $b(V_4, 2) = 4$ ($\asymp B^{1/2} (\log B)^3$).
* **Moerman (2026) — conjectural prediction for $\mathcal M$-points on norm-form varieties:**
  [Boaz Moerman, `arXiv:2512.07654v3` (Feb 2026), Conjecture 1.4 and §9.5 Theorem 9.1](https://arxiv.org/abs/2512.07654)
  formulated the general Manin conjecture for $\mathcal M$-points and computed in §9.5 Theorem 9.1
  the asymptotic formula **predicted by Conjecture 1.4** for weak Campana points on Galois
  norm-form varieties for general $(G, m)$—identifying the predicted exponent
  $b(G, m) = \#(\{w \in \mathbb N^d : \min(w) = 0, \sum_i w_i = m\} / G)$ and verifying its
  agreement with Streeter (2022) when $d$ is prime or $\gcd(d, m) = 1$—without proving Conjecture
  1.4 in the open $\gcd(d, m) > 1$ regime. In the companion paper
  [Boaz Moerman, `arXiv:2512.16746v2` (Feb 2026), Theorem 1.1 & Remark 1.4](https://arxiv.org/abs/2512.16746),
  asymptotics for $\mathcal M$-points are proved only for **split** toric varieties, noting in
  Remark 1.4 that norm-form orbifolds are non-split Galois twists of $(\mathbb P^{d-1}, D_m)$.
* **Geometric Campana and Darmon points on toric varieties:**
  [Alec Shute and Sam Streeter, `arXiv:2410.02039` (2024)](https://arxiv.org/abs/2410.02039)
  established Manin-type asymptotics for **geometric** (ordinary) Campana and Darmon points on
  smooth toric varieties (where the log power on $(\mathbb P_K^{d-1}, \Delta_m^\omega)$ is $0$, as
  in Streeter Theorem 1.4), rather than weak Campana points or $m$-full values of norm forms.

## Proof architecture

1. **Galois-orbit Mackey double-coset identity ([`OrbitExponent.lean`](OrbitExponent.lean)):**
   At each unramified finite place $v \notin S'(\omega)$ of $K$ with decomposition subgroup
   $D_v \le G$, the $q_v^{-m s}$ coefficient of the local Campana Fourier transform sums over
   $D_v$-fixed boundary weight vectors $w \in \Gamma_{M^\circ}(G, m)^{D_v}$.
   [`mackey_fixed_orbit_sum`](OrbitExponent.lean) decomposes this fixed-point sum across $G$-orbits
   $o \in \Gamma_{M^\circ}(G, m) / G$ and $D_v$-fixed cosets $q \in (G / H_o)^{D_v}$.
2. **Adelic norm-torus heights, clopen level invariance, and $2$-to-$1$ arithmetic bridge
   ([`NormTorusHeight.lean`](NormTorusHeight.lean)):**
   Constructs the Batyrev–Tschinkel global toric height, the Galois-cocycle Northcott finiteness
   bound [`summable_toricHeight_inv_pow`](NormTorusHeight.lean), the local Weil height $H'_v$ and
   its compact open level subgroup [`campanaLevelSubgroup`](NormTorusHeight.lean), and the exact
   $2$-to-$1$ correspondence over $\mathbb Q$ between weak Campana $\mathbb Z$-points and primitive
   integer vectors with $m$-full norm.
3. **Stabilizer-subfield Mackey transfer and uniform vertical-strip convexity for spherical
   Größencharaktere ([`SphericalGrossenchar.lean`](SphericalGrossenchar.lean)):**
   For each orbit $o$ with stabilizer fixed field $F_o = E^{H_o}$, constructs the continuous idèle
   transfer $\Phi_o : \mathbb I_{F_o} \to \mathbb I_E$ ([`ideleTransfer`](SphericalGrossenchar.lean)),
   proves the exact degree-$1$ prime bijection [`fixedCosetEquivDegreeOnePlace`](SphericalGrossenchar.lean)
   and local valuation formula [`ideleTransfer_single_degreeOnePlace`](SphericalGrossenchar.lean),
   and builds Tate's completed meromorphic continuation, functional equation, residue positivity
   [`SphericalGrossenchar.residueL1_pos`](SphericalGrossenchar.lean), and uniform vertical-strip
   Phragmén–Lindelöf convexity bound
   [`SphericalGrossenchar.uniform_L_vertical_strip_convexity`](SphericalGrossenchar.lean) for
   arbitrary (ramified and archimedean-frequency-carrying) spherical Größencharaktere
   $\chi \circ \Phi_o$ over every intermediate field $F_o$.
4. **Toric Poisson summation, Weyl-chamber archimedean decay, and Perron contour shift
   ([`MackeyRegularization.lean`](MackeyRegularization.lean), [`Main.lean`](Main.lean)):**
   Combines the global Mackey factorization
   $\widehat H(s, \chi) = G(s, \chi) \prod_{o \in \Gamma_{M^\circ}(G, m)/G} L(m s, \chi \circ \Phi_o)$
   with the closed-form fiberwise Weyl-chamber transform on the archimedean toric hyperplanes
   $V_{T, v}$ ($v \mid \infty_K$) and ball-packing lattice convolution on $\Lambda_\infty \subset \widehat V_T$
   to establish $L^1$ convergence on the shifted contour $\operatorname{Re}(s) = (1 - \eta)/m$,
   extracting the pole of order $b(G, m)$ at $s = 1/m$ with strictly positive leading constant and
   power-saving error $O(B^{1/m - \delta})$.
