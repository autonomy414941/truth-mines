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
for the Batyrev–Tschinkel anticanonical toric height on
$\mathbb P^{d-1}(K) \cong T(K) = E^\times / K^\times$ (Batyrev and Tschinkel, *IMRN* (1995),
Theorem 2.1.6; Moerman, `arXiv:2512.07654v3`, §9.5; distinct at archimedean and ramified places
from the literal local height formula in Streeter, *Math. Z.* **301** (2022), Definitions 2.13 and
4.5 — see height normalization note below). For any finite set of
places $S$ of $K$ containing the archimedean places and the finite bad basis places
([`badBasisPlaces`](NormTorusHeight.lean) $\omega \subseteq S$), let
$N((\mathbb P_K^{d-1}, \Delta_m^\omega), H_\omega, B, S)$ ([`weakCampanaCount`](NormTorusHeight.lean))
count weak Campana $\mathcal O_{K, S}$-points of height at most $B$.

Define the Galois-orbit log-Manin exponent ([`orbitExponent`](OrbitExponent.lean))

$$
b(G, m) = \#\Bigl(\Bigl\{w : G \to \mathbb N \;\Big|\; \min_{g \in G} w(g) = 0,\; \sum_{g \in G} w(g) = m\Bigr\} \Big/ G\Bigr),
$$

where $G$ acts on the left by $(y \cdot w)(g) = w(g y)$.

* [`weak_campana_log_manin_power_saving`](Main.lean) (together with its leading-term asymptotic
  corollary [`weak_campana_log_manin_asymptotic`](Main.lean)) proves unconditionally for **every**
  Galois extension $E / K$ of degree $d \ge 2$ and **every** weight $m \ge 2$ that:
  1. $H_\omega$ ([`projToricHeight`](NormTorusHeight.lean)) stays within positive constant factors
     $0 < C_1, C_2$ of the projective Weil anticanonical height
     [`projWeilAnticanonicalHeight`](NormTorusHeight.lean)
     ($\prod_v (\max_{i \in \iota} |x_i|_v)^{d \cdot \deg v}$, defined via `Height.mulHeight`, where
     $\deg v$ is the absolute local degree) across all $P \in \mathbb P^{d-1}(K)$
     ([`exists_projToricHeight_asymp_projWeilAnticanonicalHeight`](NormTorusHeight.lean)); and
  2. there exist a real polynomial $P \in \mathbb R[X]$ of exact degree $b(G, m) - 1$ with strictly
     positive leading coefficient $c = \operatorname{lc}(P) > 0$, and constants $\delta > 0$,
     $C > 0$, such that for all $B \ge 2$,

     $$
     \Bigl|N\bigl((\mathbb P_K^{d-1}, \Delta_m^\omega), H_\omega, B, S\bigr) - B^{1/m} P(\log B)\Bigr|
     \le C B^{1/m - \delta},
     $$

     and in particular (corollary [`weak_campana_log_manin_asymptotic`](Main.lean))

     $$
     N\bigl((\mathbb P_K^{d-1}, \Delta_m^\omega), H_\omega, B, S\bigr)
     \sim c\, B^{1/m} (\log B)^{b(\operatorname{Gal}(E/K), m) - 1} \qquad (B \to \infty)
     $$

     with **empty excluded thin set** ($Z = \emptyset$). The Galois-orbit exponent $b(G, m)$ is
     independent of the choice of metrized anticanonical height on $\mathbb P_K^{d-1}$, whereas the
     strictly positive leading constant $c > 0$ depends on the specific Batyrev–Tschinkel
     metrization; both $c > 0$ and the power-saving exponent $\delta > 0$ are quantified
     existentially (neither an explicit numerical value for $\delta$ nor an identification of $c$
     with Peyre and Moerman's conjectural Tamagawa-measure constant is asserted).
* When $K = \mathbb Q$ and $\omega_{\mathbb Z}$ is a $\mathbb Z$-basis of the ring of integers
  $\mathcal O_E$, [`badBasisPlaces_ratBasisOfIntBasis`](NormTorusHeight.lean) shows that
  `badBasisPlaces` equals the single archimedean place $S_\infty = \{\infty\}$, and
  [`isWeakCampanaPoint_primToProj_iff`](NormTorusHeight.lean) together with
  [`primPowerfulNormCount_eq_two_mul_weakCampanaCount`](NormTorusHeight.lean) identifies weak
  Campana $\mathbb Z$-points $2$-to-$1$ with primitive integer vectors
  $x \in \mathbb Z^d_{\mathrm{prim}}$ (`hx : IsPrimIntVec x`) whose norm
  $|N_{\omega_{\mathbb Z}}(x)|$ is $m$-full
  ([`Campana.Full`](../../Core/NumberTheory/Campana/Powerful.lean)). Consequently,
  [`powerful_values_norm_form_power_saving`](Main.lean) (and its leading-term asymptotic corollary
  [`powerful_values_norm_form_asymptotic`](Main.lean)) proves that
  $H(x) = \text{projToricHeight}(\text{ratBasisOfIntBasis}\,\omega_{\mathbb Z}, \text{primToProj}\,hx)$
  stays within positive constant factors $0 < C_1, C_2$ of $(\max_{i \in \iota} |x_i|)^d$ across
  all primitive $x \in \mathbb Z^d_{\mathrm{prim}}$
  ([`exists_projToricHeight_primToProj_asymp_sup_pow`](NormTorusHeight.lean)), and establishes the
  existence of a degree-$(b(\operatorname{Gal}(E/\mathbb Q), m) - 1)$ polynomial
  $Q = 2 P \in \mathbb R[X]$ with existential leading coefficient $c' = 2 c > 0$ and existential
  constants $\delta > 0$, $C' > 0$ such that for all $B \ge 2$,

  $$
  \Bigl|\#\bigl\{x \in \mathbb Z^d_{\mathrm{prim}} : H(x) \le B,\; |N_{\omega_{\mathbb Z}}(x)| \text{ is } m\text{-full}\bigr\}
  - B^{1/m} Q(\log B)\Bigr| \le C' B^{1/m - \delta},
  $$

  and hence $\sim c'\, B^{1/m} (\log B)^{b(\operatorname{Gal}(E/\mathbb Q), m) - 1}$ as $B \to \infty$,
  across all Galois extensions $E / \mathbb Q$ of degree $d \ge 2$ and all $m \ge 2$.

## Comparison with existing results

* **Streeter (2022) — open composite non-coprime regime $\gcd(d, m) > 1$ and height normalization
  comparison:**
  [Sam Streeter, *Math. Z.* **301** (2022), 627–664, Theorem 1.1, Corollary 1.3, and Note 5.16](https://doi.org/10.1007/s00209-021-02922-4)
  proved a leading-term asymptotic ($\sim$, without a full log-polynomial or power-saving error
  term) for weak Campana points and $m$-full values of norm forms **only when $d = [E : K]$ is
  prime or $\gcd(d, m) = 1$**, where every boundary weight vector $w \in \Gamma_{M^\circ}(G, m)$
  has trivial stabilizer $H_w = \{1\}$ in $G$, collapsing the log-Manin exponent to the cyclic
  value $\frac{1}{d}\bigl(\binom{d+m-1}{d-1} - \binom{m-1}{d-1}\bigr)$ and allowing every orbit
  contribution to be regularized directly by a single power of a Hecke $L$-function over $E$.
  Streeter observed in Note 5.16 (p. 24) that dropping the prime-degree or coprimality restriction
  would require a new approach because local Fourier transforms at places of more than one
  splitting type would have to be approximated simultaneously. In this module we resolve that
  simultaneous multi-splitting-type regime for the Batyrev–Tschinkel anticanonical toric height via
  nontrivial intermediate stabilizer subgroups $1 \ne H_o \subsetneq G$ of boundary weight vectors
  and Mackey idèle transfer from the stabilizer fixed fields $F_o = E^{H_o}$—strengthening the
  asymptotic to a full log-polynomial main term with power saving $O(B^{1/m - \delta})$: already
  for quartic Galois fields over $\mathbb Q$ with squareful norms ($d = 4, m = 2$), the exponent
  bifurcates by Galois group structure between $b(C_4, 2) = 3$ ($\asymp B^{1/2} (\log B)^2$) and
  $b(V_4, 2) = 4$ ($\asymp B^{1/2} (\log B)^3$).

  *Height normalization note:* We formalize the Batyrev–Tschinkel anticanonical toric height
  (Batyrev–Tschinkel, *IMRN* 1995, Theorem 2.1.6; Moerman `arXiv:2512.07654v3`, §9.5), defined
  locally by $H_v(t_v) = (\max_{w \mid v} \|t_w\|)^{d \cdot \deg v} / \prod_{w \mid v} \|t_w\|^{\deg w}$
  (where $\deg v$ is the absolute local degree), and certify in Lean
  ([`exists_projToricHeight_asymp_projWeilAnticanonicalHeight`](NormTorusHeight.lean)) that it stays
  within positive constant factors of the projective Weil anticanonical height on all of
  $\mathbb P^{d-1}(K)$. By contrast, the literal local height formula printed in Streeter's
  Definitions 2.13 and 4.5 (used in Streeter's Theorem 1.1 and Corollary 1.3) both writes
  $+\log |\chi_v(t_v)|_v$ and multiplies $\deg_{T, v}$ by the relative local degree $[E_w : K_v]$
  ($\deg_{T, E, v} = [E_w : K_v] \deg_{T, v}$) at archimedean places—yielding
  $H_v(t_v^{-1})^{[E_w : K_v]}$ in our normalization (for example, for a totally imaginary quartic
  Galois extension of $\mathbb Q$ with $[E_w : K_v] = [\mathbb C : \mathbb R] = 2$ and archimedean
  component moduli $(2, 1)$, $H_v(t_v^{-1}) = 4$ whereas Streeter's printed factor is $4^2 = 16$;
  moreover, the $+\log |\cdot|$ orientation can have unbounded ratio against $-K_{\mathbb P^{d-1}}$
  on units when $\#\{w \mid v\} \ge 3$)—and includes an extra relative ramification factor $e(w/v)$
  in $\deg_{T, E, v} = e_v \deg_{T, v}$ at ramified finite places (yielding $H_v(t_v)^{e(w/v)}$
  when $e(w/v) \ge 2$ and $g_v \ge 2$). Because of this local normalization difference, our
  theorems establish the general $(G, m)$ asymptotic for the Batyrev–Tschinkel anticanonical toric
  height rather than literally extending the counting function defined by Streeter's printed
  formula; whenever $d = [E : K]$ is prime or $\gcd(d, m) = 1$, our Galois-orbit exponent
  `orbitExponent Gal(E/K) m` agrees with Streeter's cyclic exponent
  $b(d, m) = \frac{1}{d}\bigl(\binom{d+m-1}{d-1} - \binom{m-1}{d-1}\bigr)$
  (Streeter Remark 5.12; Moerman `arXiv:2512.07654v3`, §9.5 Theorem 9.1).
* **Moerman (2026) — conjectural prediction for $\mathcal M$-points on norm-form varieties:**
  [Boaz Moerman, `arXiv:2512.07654v3` (Feb 2026), Conjecture 1.4 and §9.5 Theorem 9.1](https://arxiv.org/abs/2512.07654)
  formulated the general Manin conjecture for $\mathcal M$-points and computed in §9.5 Theorem 9.1
  the asymptotic formula **predicted by Conjecture 1.4** for weak Campana points on Galois
  norm-form varieties for general $(G, m)$—identifying the predicted exponent
  $b(G, m) = \#(\{w \in \mathbb N^d : \min(w) = 0, \sum_i w_i = m\} / G)$ and verifying its
  agreement with Streeter (2022) when $d$ is prime or $\gcd(d, m) = 1$—without proving the
  asymptotic formula in the open $\gcd(d, m) > 1$ regime. (Moerman's Conjecture 1.4 also includes
  a Tamagawa-measure interpretation of the leading constant $c$; our theorems prove $c > 0$
  existentially along with the full log-polynomial expansion and existential power saving
  $O(B^{1/m - \delta})$.) In the companion paper
  [Boaz Moerman, `arXiv:2512.16746v2` (Feb 2026), Theorem 1.1 & Remark 1.4](https://arxiv.org/abs/2512.16746),
  asymptotics for $\mathcal M$-points are proved only for **split** toric varieties, noting in
  Remark 1.4 that norm-form orbifolds are non-split Galois twists.
* **Geometric Campana and Darmon points on toric varieties, and low-dimensional Campana modules in
  `TruthMines`:**
  [Alec Shute and Sam Streeter, `arXiv:2410.02039` (2024), Definitions 2.9 & 2.12, Corollary 2.15, Theorems 1.1–1.2, and Example 3.6](https://arxiv.org/abs/2410.02039)
  established Manin-type asymptotics for **geometric** Campana and geometric Darmon points on
  toric orbifolds (deducing asymptotics for ordinary Campana and Darmon points via Corollary 2.15
  when the irreducible boundary components over $K$ are smooth—whereas for norm-form orbifolds
  $(\mathbb P_K^{d-1}, \Delta_m^\omega)$ the boundary $Z(N_\omega)$ is geometrically singular in
  degree $d \ge 3$—and with log power $0$ on $(\mathbb P_K^{d-1}, \Delta_m^\omega)$, cf. Streeter
  Theorem 1.4), rather than weak Campana points or $m$-full values of norm forms. Within
  `TruthMines`, [`BinaryCubicCampana`](../BinaryCubicCampana/README.md) treats squareful ($m = 2$)
  values of two-variable separable binary cubic forms on $\mathbb P_{\mathbb Q}^1$, and
  [`PlaneCubicCampana`](../PlaneCubicCampana/README.md) proves upper log-Manin exponent bounds on
  smooth plane cubics, whereas the present module establishes power-saving asymptotics for
  $d$-variable Galois norm forms on $\mathbb P_K^{d-1}$ across all $d \ge 2$ and all $m \ge 2$.

## Proof architecture

1. **Galois-orbit Mackey double-coset identity ([`OrbitExponent.lean`](OrbitExponent.lean)):**
   At each unramified good finite place $v$ of $K$ with decomposition subgroup $D_v \le G$, the
   $q_v^{-m s}$ coefficient of the local Campana Fourier transform sums over $D_v$-fixed boundary
   weight vectors $w \in \Gamma_{M^\circ}(G, m)^{D_v}$. [`mackey_fixed_orbit_sum`](OrbitExponent.lean)
   decomposes this fixed-point sum across $G$-orbits $o \in \Gamma_{M^\circ}(G, m) / G$ and
   $D_v$-fixed cosets $q \in (G / H_o)^{D_v}$.
2. **Adelic norm-torus heights, Weil anticanonical comparability, and $2$-to-$1$ arithmetic bridge
   ([`NormTorusHeight.lean`](NormTorusHeight.lean)):**
   Constructs the Batyrev–Tschinkel local and global anticanonical toric heights
   ([`localToricHeightLocal`](NormTorusHeight.lean)) using absolute local degrees $\deg v$
   ($[K_v : \mathbb Q_p]$ at $v \mid p$ with $q_v = p^{f(v/p)}$, $\deg w = \deg v \cdot e(w/v) f(w/v)$,
   and $\|t_w\| = q_v^{-\operatorname{ord}_w(t_w)/(e(w/v) \deg v)}$; $[K_v : \mathbb R]$ at
   $v \mid \infty$): at every finite place $v \nmid \infty$ with relative residue degree $f_{w/v}$,
   $H_v(t_v) = q_v^{f_{w/v} \sum_{w \mid v} (n_w - \min_{u \mid v} n_u)}$ in valuation coordinates
   $n_w = \operatorname{ord}_w(t_w)$, and at every archimedean place $v \mid \infty$,
   $H_v(t_v) = (\max_{w \mid v} |t_w|_{\mathbb R})^{d [K_v : \mathbb R]} / \prod_{w \mid v} |t_w|_{\mathbb R}^{[E_w : \mathbb R]}$.
   Proves the Galois-cocycle Northcott finiteness bound
   [`summable_toricHeight_inv_pow`](NormTorusHeight.lean), **cofinite** agreement $H'_v = H_v$ with
   the local Weil coordinate height [`localWeilHeightLocal`](NormTorusHeight.lean) outside the
   finite set of places where $\omega$ or its trace-dual basis $\omega^\vee$ fails to be
   $w$-integral ([`eventually_localWeilHeightLocal_eq_toric`](NormTorusHeight.lean); note that an
   unramified place outside `badBasisPlaces` can still divide $\operatorname{disc}(\omega)$, e.g.
   $E = \mathbb Q(i)$, $\omega = (1, 3 i)$, $v = 3$, so all places where $H'_v \ne H_v$ are adjoined
   explicitly to `badEulerPlaces` in [`ChamberAndEuler.lean`](ChamberAndEuler.lean)), two-sided
   bounded-ratio equivalence with [`projWeilAnticanonicalHeight`](NormTorusHeight.lean), and the
   exact $2$-to-$1$ correspondence over $\mathbb Q$ between weak Campana $\mathbb Z$-points and
   primitive integer vectors with $m$-full norm.
3. **Stabilizer-subfield Mackey transfer and uniform vertical-strip convexity for spherical
   Größencharaktere ([orbit transfer](OrbitGrossencharTransfer.lean) and [shared Tate theory](../../Core/NumberTheory/Arith/Thesis/SphericalGrossenchar/README.md)):**
   For each orbit $o$ with stabilizer fixed field $F_o = E^{H_o}$, constructs the continuous idèle
   transfer $\Phi_o : \mathbb I_{F_o} \to \mathbb I_E$ ([`ideleTransfer`](OrbitGrossencharTransfer.lean)),
   proves the exact degree-$1$ prime bijection [`fixedCosetEquivDegreeOnePlace`](OrbitGrossencharTransfer.lean)
   and local valuation formula [`ideleTransfer_single_degreeOnePlace`](OrbitGrossencharTransfer.lean),
   and builds Tate's completed meromorphic continuation, functional equation, residue positivity
   [`SphericalGrossenchar.residueL1_pos`](../../Core/NumberTheory/Arith/Thesis/SphericalGrossenchar/Continuation.lean), and uniform vertical-strip
   Phragmén–Lindelöf convexity bounds
   ([`SphericalGrossenchar.uniform_vertical_strip_convexity`](../../Core/NumberTheory/Arith/Thesis/SphericalGrossenchar/Convexity.lean) and
   [`SphericalGrossenchar.poleRemovedL1_vertical_strip_convexity`](../../Core/NumberTheory/Arith/Thesis/SphericalGrossenchar/Convexity.lean)) for
   spherical Größencharaktere $\chi \circ \Phi_o$ over every intermediate field $F_o$.
4. **Spherical toric quotient and Poisson summation ([`ToricPoisson.lean`](ToricPoisson.lean)):**
   Projects $\mathbb I_E$ onto the locally compact abelian group
   `ToricGroup = ArchToricSpace × DiscToricSpace` ([`ideleToToric`](ToricPoisson.lean)), factoring
   out **both** the base-field idèles $\mathbb I_K$ and the full archimedean maximal compact
   unit-norm subgroup (`‖z_w‖ = 1` for all $w \mid \infty_E$) together with the finite-place
   compact open Campana level subgroups [`localCompactLevel`](ToricPoisson.lean)
   ([`isOpen_localCompactLevel`](ToricPoisson.lean)), so every character
   $\chi \in \widehat{G / \Lambda}$ lifts to a genuinely spherical Größencharakter
   ([`toSphericalGrossenchar`](ToricPoisson.lean)). Proves compactness of $G / \Lambda$
   ([`compactSpace_toricQuotient`](ToricPoisson.lean)), finiteness of the root-of-unity projection
   kernel on $T(K) = E^\times / K^\times$ ([`finite_ker_torusToToricHom`](ToricPoisson.lean)), and
   the exact Poisson summation identity on $T(K)$ ([`toric_poisson_zeta`](ToricPoisson.lean)).
5. **Weyl-chamber archimedean transform, all-place Mackey Euler regularization, and leading-constant
   positivity ([`ChamberAndEuler.lean`](ChamberAndEuler.lean)):**
   Evaluates the archimedean toric height Fourier transform in closed form via Weyl-chamber
   decomposition with denominators $s + i \kappa_w$
   ([`archFiber_weylChamber_integral`](ChamberAndEuler.lean),
   [`archHaar_fourier_transform`](ChamberAndEuler.lean)), proves weighted lattice summability
   absorbing the accumulated Phragmén–Lindelöf convexity exponent across all $b(G, m)$ orbit fields
   ([`summable_weighted_archTransformFormula`](ChamberAndEuler.lean)), factors the discrete Fourier
   transform across **all** finite places (unramified places where $H'_v = H_v$ and the finite
   exceptional set `badEulerPlaces` containing ramified places, $S$-places, `badBasisFinPlaces`,
   and places where $H'_v \ne H_v$) into `globalRegEuler` times
   $\prod_o L(m s, \chi \circ \Phi_o)$ ([`discFourier_eq_globalRegEuler_mul_L`](ChamberAndEuler.lean))—where
   `globalRegEuler` is holomorphic on the open half-plane
   $\operatorname{Re}(s) > \bigl(1 - \frac{1}{2(m+1)}\bigr)/m$ and converges as an Euler product
   with a character-independent uniform upper bound $M_{\mathrm{reg}}(\sigma_{\mathrm{lo}})$ on
   every strictly smaller closed sub-half-plane $\operatorname{Re}(s) \ge \sigma_{\mathrm{lo}}$ for
   $\sigma_{\mathrm{lo}} > \bigl(1 - \frac{1}{2(m+1)}\bigr)/m$
   ([`differentiableOn_and_bounded_globalRegEuler`](ChamberAndEuler.lean))—and proves unconditional
   strict positivity of the normalized critical value at $s = 1/m$ by character orthogonality over
   the finite $m$-torsion maximal-pole subgroup `maxPoleSubgroup` and minorization by the
   restricted good-place weight-$m$ Euler product
   ([`campanaRegZeta_real_pos_at_inv_m`](ChamberAndEuler.lean),
   [`campana_zeta_meromorphic_regularization`](ChamberAndEuler.lean)).
6. **Two-fold smoothed Perron contour shift and quadratic second-difference unsmoothing
   ([`MackeyRegularization.lean`](MackeyRegularization.lean), [`Main.lean`](Main.lean)):**
   Applies two-fold logarithmic Perron smoothing, shifts the vertical contour past $s = 1/m$ to
   $\operatorname{Re}(s) = (1 - \eta)/m$ using iterated `dslope` Taylor–Laurent extraction and the
   $(1 + |\operatorname{Im}(s)|)^{1/4}$ bound on $F_{\mathrm{reg}}(s) / (m s - 1)^{b(G, m)}$ across
   the pole-punctured vertical strip $(1 - \eta)/m \le \operatorname{Re}(s) \le \sigma_1$,
   $\|m s - 1\| \ge \eta$, and unsmooths via quadratic second differences at step
   $\tau = \frac{1}{8} B^{-\eta/(3m)}$ to establish
   [`mackey_campana_tauberian_power_saving`](MackeyRegularization.lean) with residual power saving
   $\delta = \eta / (6 m) > 0$.
