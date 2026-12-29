# Power-Saving Log-Manin Asymptotics and Exponents for Quasi-Campana $\mathcal{M}$-Points on Anisotropic Toric Varieties

Let $E / K$ be a Galois extension of number fields with Galois group $G = \operatorname{Gal}(E/K)$,
and let $T$ be a positive-dimensional $K$-anisotropic algebraic torus split by $E$, specified by
its character lattice $M = X^*(T_E)$ together with a continuous left $G$-action
$\rho : G \to \operatorname{Aut}_{\mathbb{Z}}(M)$ satisfying $M^G = \{0\}$
([`IsAnisotropicTorus`](Defs.lean)). Let $\Sigma$ be a smooth complete $G$-equivariant fan on
$N_{\mathbb{R}} = \operatorname{Hom}_{\mathbb{Z}}(M, \mathbb{R})$ with nonempty finite ray set
$R = \Sigma(1)$ ([`SmoothCompleteToricFan`](Defs.lean); nonemptiness of $R$ together with
regularity and $M^G = \{0\}$ forces $M \cong \mathbb{Z}^d$ with $d = \dim T \ge 1$ and
$[E : K] \ge 2$). Over $E$, $\Sigma$ defines a smooth complete toric variety $X_{\Sigma, E}$ with
geometric prime boundary divisors $(D_i)_{i \in R}$, toric boundary
$D_{\Sigma, E} = X_{\Sigma, E} \setminus T_E$, and a $G$-semilinear action. By Huruguen's Galois
descent criterion ([Mathieu Huruguen, *J. Algebra* **340** (2011), 245–270 (`arXiv:0912.0676`), Theorem 1.22](https://arxiv.org/abs/0912.0676)),
$X_{\Sigma, E}$ descends effectively to a smooth complete equivariant toric $K$-variety (scheme)
$X_\Sigma$ with toric boundary $D_\Sigma = X_\Sigma \setminus T$ (and canonical smooth toric
$\mathcal{O}_{K, S}$-scheme model $\mathcal{X}_\Sigma$ outside ramified places) if and only if every
cone-orbit subfan $G \cdot \sigma$ ($\sigma \in \Sigma$) is quasi-projective—a condition satisfied
automatically whenever $X_{\Sigma, E}$ is **projective** (including every log-Fano pair with ample
$-K_{X_{\Sigma, E}} - D_{\Sigma, \mathbf{m}}$, such as our blown-up $\mathbb{P}^3$ witness below),
whereas non-projective smooth complete fans in dimension $\ge 3$ with merely nef support function
need not admit effective scheme descent. Our formal Lean statements (`Main.lean`) establish the
counting theorems directly on the combinatorial torus-fan model (`TorusPoint`,
`SmoothCompleteToricFan`, `logAnticanonicalHeight`, `IsToricMPoint`), while the bridge to
scheme-theoretic $\mathcal{M}$-points on $(X_\Sigma \setminus D_\Sigma)(K) = T(K)$ and its canonical
$\mathcal{O}_{K, S}$-model $(\mathcal{X}_\Sigma, \mathcal{M})$ (via Huruguen's effective descent
criterion and Shute–Streeter Proposition 4.8, in particular for **all** smooth projective log-nef
equivariant compactifications $X_\Sigma$ of $T$ over $K$) is the geometric interpretation documented
in prose.

Given $G$-invariant orbifold weights $\mathbf{m} : R \to \mathbb{N}_{\ge 1}$, let

$$
D_{\Sigma, \mathbf{m}} = \sum_{i \in R} \left(1 - \frac{1}{m_i}\right) D_i
$$

be the Campana boundary $\mathbb{Q}$-divisor on $X_{\Sigma, E}$, assume that the log-anticanonical
class $-K_{X_{\Sigma, E}} - D_{\Sigma, \mathbf{m}} = \sum_{i \in R} \frac{1}{m_i} D_i$ is nef
([`IsLogAnticanonicalNef`](Defs.lean), i.e., its piecewise-linear support function
$\phi_{\Sigma, \mathbf{m}}$ ([`fanLogAnticanonical`](Defs.lean)) is subadditive on $N_{\mathbb{R}}$;
because $1 / m_i > 0$ for every $i \in R$ on the complete fan $\Sigma$, nefness automatically
implies that $-K_{X_{\Sigma, E}} - D_{\Sigma, \mathbf{m}}$ is big and nef), and let
$H_{\Sigma, \mathbf{m}}$ ([`logAnticanonicalHeight`](Defs.lean)) denote the canonical
Batyrev–Tschinkel log-anticanonical toric height on $T(K)$ ([`TorusPoint`](Defs.lean)):

$$
H_{\Sigma, \mathbf{m}}(t) = \exp\!\left(\frac{1}{[E : K]} \sum_{w \in \Omega_E} \phi_{\Sigma, \mathbf{m}}\bigl(X_w(t)\bigr)\right),
$$

where $X_w(t) \in N_{\mathbb{R}}$ ([`torusPlaceLog`](Defs.lean)) sends $\mu \in M$ to
$-(\deg w) \log |t(\mu)|_w$ with absolute local degree $\deg w$ (matching Batyrev–Tschinkel, *IMRN*
1995, Theorem 2.1.6 and [`NormTorusHeight`](../NormFormCampanaManin/NormTorusHeight.lean): note that
this uses the Weil $-\log |\cdot|$ orientation with base-field degree weighting
$(\deg w) / [E : K] = (\deg v) / \#\{w \mid v\}$ at $v \mid \infty$ and divides splitting-field
valuations by the ramification index $e(w / v)$ at ramified finite places, explicitly differing from
the literal formula printed in Shute–Streeter, `arXiv:2410.02039v1`, Definitions 3.18, 4.6, & 4.12,
which writes $+\log |\cdot|$ with relative local degree $[E_w : K_v]$ at $v \mid \infty$ and retains
an extra factor $e(w / v)$ at ramified places). By the global product formula
$\sum_{w \in \Omega_E} X_w(t) = 0$ and subadditivity of $\phi_{\Sigma, \mathbf{m}}$, every
$t \in T(K)$ satisfies $H_{\Sigma, \mathbf{m}}(t) \ge 1$ (with equality if and only if every
$t(\mu)$ is a root of unity in $E^\times$); on the Picard-rank-$1$ norm-form compactification
$X_\Sigma = \mathbb{P}_K^{d-1}$ with uniform weight $m$, $H_{\Sigma, m}$ equals the $m$-th root
$H_\omega^{1/m}$ of the Batyrev–Tschinkel anticanonical height [`projToricHeight`](../NormFormCampanaManin/NormTorusHeight.lean),
matching Fujita invariant $a = 1$ with respect to $-K_{X_\Sigma} - D_{\Sigma, \mathbf{m}}$.

Let $M_{\mathrm{mult}} \subseteq \mathbb{N}^R$ be any $G$-invariant **quasi-Campana** multiplicity
set for $(X_{\Sigma, E}, D_{\Sigma, \mathbf{m}})$ ([`QuasiCampanaMultiplicitySet`](Defs.lean),
following Moerman, `arXiv:2512.07654v3`, Definition 6.1, without requiring $M_{\mathrm{mult}}$ to be
a monoid): $0 \in M_{\mathrm{mult}}$, $m_i e_i \in M_{\mathrm{mult}}$ for every $i \in R$
([`singleRayVec`](Defs.lean)), and $\sum_{i \in R} n_i / m_i \ge 1$ for every nonzero
$n \in M_{\mathrm{mult}}$. For any finite set of places $S \subseteq \Omega_K$ containing all
archimedean places of $K$ and all finite places of $K$ that ramify in $E / K$
([`toricBadPlaces`](Defs.lean) $K\ E \subseteq S$), an element $t \in T(K)$ satisfies
[`IsToricMPoint`](Defs.lean) (corresponding to an $\mathcal{O}_{K, S}$-integral $\mathcal{M}$-point
on the canonical smooth toric model $(\mathcal{X}_\Sigma, \mathcal{M})$ whenever $\Sigma$ descends
effectively to $X_\Sigma$) when its geometric boundary valuation multiplicity vector
$\operatorname{mult}_w(t) \in \mathbb{N}^R$ ([`rayMult`](Defs.lean)) lies in $M_{\mathrm{mult}}$ at
every finite place $w$ of $E$ above $v \notin S$. Write

$$
N_{\Sigma, \mathbf{m}, \mathcal{M}, S}(B)
= \#\bigl\{t \in T(K) : \operatorname{IsToricMPoint}(\Sigma, M_{\mathrm{mult}}, S, t) \;\wedge\; H_{\Sigma, \mathbf{m}}(t) \le B\bigr\}
$$

([`toricMPointCount`](Defs.lean), equal to
$N\bigl((\mathcal{X}_\Sigma, \mathcal{M})(\mathcal{O}_{K, S}) \cap T(K), H_{\Sigma, \mathbf{m}}, B\bigr)$
under effective descent) and define Moerman's predicted log-Manin exponent
([`moermanLogExponent`](Defs.lean), matching `arXiv:2512.07654v3`, Conjecture 1.4 and Proposition
6.10, since every nonempty toric boundary stratum $\bigcap_{n_i > 0} D_i$ over $E$ is irreducible
and corresponds to a cone-supported multiplicity vector [`IsFanSupported`](Defs.lean)):

$$
b\bigl(K, (X_\Sigma, \mathcal{M}), -K_{X_\Sigma} - D_{\Sigma, \mathbf{m}}\bigr)
= \#(R / G) + \#(\mathcal{I}_{\mathcal{M}} / G),
$$

where $\mathcal{I}_{\mathcal{M}}$ ([`IsCriticalMultiRayVec`](Defs.lean), orbit count
[`criticalMultiRayOrbitCount`](Defs.lean)) consists of all fan-supported multi-ray vectors
$n \in M_{\mathrm{mult}}$ ($n \ne m_i e_i$ for all $i \in R$) with critical weighted sum
$\sum_{i \in R} n_i / m_i = 1$.

## Main Theorems

* [`anisotropic_toric_quasi_campana_manin_power_saving`](Main.lean) (together with its leading-term
  asymptotic corollary [`anisotropic_toric_quasi_campana_manin_asymptotic`](Main.lean)) holds across
  **all** smooth complete $G$-equivariant fans $\Sigma$ with nef log-anticanonical support function
  $\phi_{\Sigma, \mathbf{m}}$ and **all** quasi-Campana multiplicity sets $M_{\mathrm{mult}}$ (not
  required to be monoids), thereby proving—on every smooth complete log-nef toric $K$-variety
  $X_\Sigma$ descending effectively from $X_{\Sigma, E}$ under Huruguen's criterion (in particular
  on **all** smooth projective log-nef compactifications $X_\Sigma$ of positive-dimensional
  $K$-anisotropic algebraic tori $T$ over arbitrary number fields $K$)—the **asymptotic and
  $(a, b)$-exponent portion of Moerman's Conjecture 1.4 (`arXiv:2512.07654v3`) for the
  log-anticanonical class $L = -K_{X_\Sigma} - D_{\Sigma, \mathbf{m}}$ equipped with the canonical
  Batyrev–Tschinkel toric height $H_{\Sigma, \mathbf{m}}$, with a full log-polynomial and
  power-saving refinement** (leaving other big and nef divisor classes $L$, arbitrary non-canonical
  smooth adelic metrics, and Moerman's §8 Tamagawa-measure formula for the leading constant outside
  scope):
  1. *(Auxiliary invariants and finiteness)* Because $T$ is $K$-anisotropic ($M^G = \{0\}$), there
     are no nontrivial $G$-invariant principal toric divisors (`gInvariantPrincipalToricDiv`), so
     the $G$-invariant toric Picard rank ([`toricPicardRank`](Defs.lean)) satisfies
     $\operatorname{rank}\operatorname{Pic}(X_{\Sigma, E})^G = \#(R / G)$
     ([`rayOrbitCount`](Defs.lean), equal to $\operatorname{rank}\operatorname{Pic}(X_\Sigma)$
     under effective descent), and $H_{\Sigma, \mathbf{m}}$ satisfies Northcott finiteness on $T(K)$.
  2. *(Main power-saving asymptotic)* There exist a real polynomial $P \in \mathbb{R}[X]$ of exact
     degree `moermanLogExponent fan m M_mult - 1` with strictly positive leading coefficient
     $c = \operatorname{lc}(P) > 0$, and constants $\delta > 0$, $C > 0$, such that for all
     $B \ge 2$,

     $$
     \bigl|N_{\Sigma, \mathbf{m}, \mathcal{M}, S}(B) - B\, P(\log B)\bigr|
     \le C B^{1 - \delta},
     $$

     and in particular (corollary [`anisotropic_toric_quasi_campana_manin_asymptotic`](Main.lean))

     $$
     N_{\Sigma, \mathbf{m}, \mathcal{M}, S}(B)
     \sim c\, B (\log B)^{b(K, (X_\Sigma, \mathcal{M}), -K_{X_\Sigma} - D_{\Sigma, \mathbf{m}}) - 1}
     \qquad (B \to \infty)
     $$

     on $T(K)$ (which equals $(X_\Sigma \setminus D_\Sigma)(K)$, corresponding to the standard
     boundary thin set $Z = D_\Sigma(K)$ in Conjecture 1.4, under effective descent). Both the
     strictly positive leading constant $c > 0$ and the power-saving exponent $\delta > 0$ are
     quantified existentially (neither an explicit numerical value for $\delta$ nor an
     identification of $c$ with Moerman's conjectural Tamagawa-measure constant in
     `arXiv:2512.07654v3`, §8 is asserted).
* Specializing $M_{\mathrm{mult}}$ in [`anisotropic_toric_quasi_campana_manin_power_saving`](Main.lean)
  yields three corollaries giving power-saving Manin asymptotics (with existential $c > 0$ and
  $\delta > 0$) and exact exponent evaluations matching Moerman's Theorem 1.7 (`arXiv:2512.07654v3`)
  across all three classical semi-integral regimes on non-split anisotropic toric orbifolds:
  * **Ordinary Campana points** ([`campanaMultiplicitySet`](Defs.lean)):
    [`anisotropic_toric_campana_manin_power_saving`](Main.lean) proves
    `moermanLogExponent = toricPicardRank + singleOrbitCriticalOrbitCount`
    ($\operatorname{rank}\operatorname{Pic}(X_\Sigma) + \#(\mathcal{B}' / G)$, where
    [`IsSingleOrbitCriticalVec`](Defs.lean) / [`singleOrbitCriticalOrbitCount`](Defs.lean) counts
    fan-supported multi-ray vectors of weighted sum $1$ whose support lies within a single
    $G$-orbit of rays, corresponding to self-intersection branches of singular $K$-irreducible
    boundary components $D_\theta$) together with the $B P(\log B) + O(B^{1 - \delta})$ asymptotic.
  * **Ordinary Darmon points / integral points on non-split toric root stacks
    $(X_\Sigma, \sqrt[\mathbf{m}]{D_\Sigma})$** ([`darmonMultiplicitySet`](Defs.lean)):
    [`anisotropic_toric_darmon_manin_power_saving`](Main.lean) proves the same jumped exponent
    $\operatorname{rank}\operatorname{Pic}(X_\Sigma) + \#(\mathcal{B}' / G)$ and
    $B P(\log B) + O(B^{1 - \delta})$ asymptotic without requiring the $K$-irreducible boundary
    divisors $D_\theta$ to be smooth.
  * **Weak Campana points** ([`weakCampanaMultiplicitySet`](Defs.lean)):
    [`anisotropic_toric_weak_campana_manin_power_saving`](Main.lean) proves
    `moermanLogExponent = toricPicardRank + allCriticalOrbitCount`
    ($\operatorname{rank}\operatorname{Pic}(X_\Sigma) + \#(\mathcal{B} / G)$, where
    [`IsAllCriticalVec`](Defs.lean) / [`allCriticalOrbitCount`](Defs.lean) includes cross-orbit
    fan-supported critical vectors as well) together with the $B P(\log B) + O(B^{1 - \delta})$
    asymptotic. Here [`weakCampanaMultiplicitySet`](Defs.lean) follows Shute–Streeter
    (`arXiv:2410.02039`, Definition 2.9(i)), leaving intersections supported solely on weight-$1$
    ($1 - 1 / m_i = 0$) boundary components unconstrained—reconciled with Moerman's literal
    Definition 3.24 (`arXiv:2512.07654v3`, which requires $n = 0$ when $\sum_{m_i > 1} n_i / m_i < 1$
    on the retained divisor tuple and is therefore not itself quasi-Campana under Definition 6.1(2)
    when $m_j = 1$ divisors are retained, since $e_j$ is excluded) by omitting zero-coefficient
    boundary divisors from the pair, and coinciding verbatim whenever $m_i \ge 2$ for all $i \in R$;
    moreover, retaining $m_i = 1$ rays leaves `allCriticalOrbitCount` unchanged because any vector
    of weighted sum $1$ supported on $m_j = 1$ rays equals a single-ray vector $e_j = m_j e_j$,
    which is excluded from multi-ray critical vectors.
* **Satisfiability / non-vacuity witness** ([`blownUpP3_cyclotomic5_logFano_jump_witness`](Main.lean)):
  constructs an explicit projective log-Fano $G$-equivariant toric variety $X_\Sigma$ of Picard rank
  $2$ ($8$ rays in two $C_4$-orbits and $12$ maximal $3$-dimensional cones, obtained by
  equivariantly blowing up the four $\mathbb{Q}(\zeta_5)$-conjugate torus-fixed points of
  $\mathbb{P}_{\mathbb{Q}}^3$ for the $3$-dimensional projective norm-form torus
  $\operatorname{Res}_{E/\mathbb{Q}}\mathbb{G}_m / \mathbb{G}_m$ of the cyclic degree-$4$ extension
  $E / K = \mathbb{Q}(\zeta_5) / \mathbb{Q}$, which is isomorphic to the norm-one torus
  $R^{(1)}_{E/\mathbb{Q}}\mathbb{G}_m$ since $\operatorname{Gal}(E/\mathbb{Q}) \cong C_4$ is cyclic,
  with ample log-anticanonical class $-K_{X_\Sigma} - D_{\Sigma, (4, 2)} = H - \frac{1}{4} E$ so
  effective scheme descent over $\mathbb{Q}$ holds automatically)
  equipped with orbifold weights $(4, 2)$ on the strict-transform and exceptional orbits (both
  $\ge 2$), and formally verifies that $(X_\Sigma, D_{\Sigma, (4, 2)})$ simultaneously satisfies
  all hypotheses of the main theorem (`IsAnisotropicTorus`, `IsLogAnticanonicalNef`,
  `toricPicardRank = 2`, `0 < singleOrbitCriticalOrbitCount`) in the higher-Picard-rank regime with
  the **strict** three-way exponent separation:

  $$
  2 = \operatorname{rank}\operatorname{Pic}(X_\Sigma)
  < b_{\mathrm{Campana}} = b_{\mathrm{Darmon}}
  < b_{\mathrm{weak}},
  $$

  witnessed by both same-orbit strict-transform critical pairs of multiplicities $(2, 2)$ and
  cross-orbit cone-supported critical pairs of multiplicities $(2, 1)$ ($2 / 4 + 1 / 2 = 1$).

## Comparison with Existing Results

* **Moerman (2026) — Conjecture 1.4 for $\mathcal{M}$-points and split vs. non-split anisotropic
  toric varieties:**
  [Boaz Moerman, `arXiv:2512.07654v3` (Feb 2026), Conjecture 1.4, Theorem 1.7, Definition 6.1, and Proposition 6.10](https://arxiv.org/abs/2512.07654)
  formulated the general Manin conjecture for $\mathcal{M}$-points on smooth proper rationally
  connected pairs $(X, \mathcal{M})$ (including a conjectural Tamagawa-measure constant in §8 under
  adjoint-rigidity and abelian-$\pi_1$ hypotheses), introduced quasi-Campana pairs (Definition 6.1),
  and computed the predicted Fujita and $b$-invariants for geometric/ordinary Campana,
  geometric/ordinary Darmon, and weak Campana points (Theorem 1.7 and Proposition 6.10). In the
  companion article
  [Boaz Moerman, `arXiv:2512.16746v2` (Feb 2026), Theorem 1.1](https://arxiv.org/abs/2512.16746),
  the asymptotic formula is proved **only for split toric varieties over $\mathbb{Q}$** ($E = K = \mathbb{Q}$,
  $G = \{1\}$) for multiplicity subsets containing $0$ and a positive multiple of each basis vector.
  Here we establish the asymptotic and $(a, b)$-exponent portion of Conjecture 1.4 for the
  log-anticanonical height $H_{\Sigma, \mathbf{m}}$—strengthened to a full log-polynomial main term
  with existential $c > 0$ and existential power saving $O(B^{1 - \delta})$—across **all** smooth
  complete log-nef toric $K$-varieties $X_\Sigma$ (satisfying Huruguen's effective descent
  criterion, in particular **all** smooth projective log-nef compactifications) of
  positive-dimensional **$K$-anisotropic** algebraic tori ($M^G = \{0\}$) over **arbitrary number
  fields $K$** and **all** quasi-Campana multiplicity sets (monoid or non-monoid); general isotropic
  non-split tori ($M^G \ne \{0\}$, neither split nor anisotropic) and the explicit §8
  Tamagawa-constant identification remain open.
* **Shute and Streeter (2024), Darda and Yasuda (2023), and Santens (2026) — geometric vs. ordinary
  Campana and Darmon points when $K$-irreducible boundary components are singular:**
  [Alec Shute and Sam Streeter, `arXiv:2410.02039v1` (Oct 2024), Theorems 1.1–1.2 and Corollary 2.15](https://arxiv.org/abs/2410.02039)
  proved Manin asymptotics for **geometric** Campana and **geometric** Darmon points on smooth
  toric orbifolds (with exponent $\operatorname{rank}\operatorname{Pic}(X_\Sigma) - 1$), deducing
  asymptotics for **ordinary** Campana and **ordinary** Darmon points in Theorem 1.2 via Corollary
  2.15 **only under the hypothesis that every $K$-irreducible boundary component $D_\theta$ is
  smooth** (meaning distinct rays in the same $G$-orbit never share a cone of $\Sigma$, so
  $\mathcal{B}' = \emptyset$ and no logarithmic exponent jump occurs). Similarly, stack-theoretic
  height-zeta results for root stacks in [Ratko Darda and Takehiko Yasuda, `arXiv:2311.02012`](https://arxiv.org/abs/2311.02012)
  treat **split** toric stacks, while [Tim Santens, *Proc. London Math. Soc.* (2026)](https://doi.org/10.1112/plms.70203)
  treats classical $\mathcal{O}_{K, S}$-integral points ($m_i = \infty$) rather than quasi-Campana
  $\mathcal{M}$-points with finite orbifold weights $1 \le m_i < \infty$. By contrast,
  [`anisotropic_toric_campana_manin_power_saving`](Main.lean) and
  [`anisotropic_toric_darmon_manin_power_saving`](Main.lean) cover non-split anisotropic toric
  orbifolds and toric root stacks whose $K$-irreducible boundary divisors $D_\theta$ have
  geometrically self-intersecting branches ($\mathcal{B}' \ne \emptyset$), establishing the jumped
  exponent $\operatorname{rank}\operatorname{Pic}(X_\Sigma) + \#(\mathcal{B}' / G)$ predicted by
  Moerman's Theorem 1.7 (witnessed concretely in higher Picard rank by
  [`blownUpP3_cyclotomic5_logFano_jump_witness`](Main.lean)).
* **Streeter (2022), Batyrev and Tschinkel (1995), and `TruthMines.Results.NormFormCampanaManin` — beyond
  rational points ($m_i = 1$) and Picard-rank-$1$ norm-form projective space $\mathbb{P}_K^{d-1}$:**
  [Victor Batyrev and Yuri Tschinkel, *IMRN* (1995), 591–635 (`alg-geom/9411009`)](https://arxiv.org/abs/alg-geom/9411009)
  treated rational points ($m_i = 1$) on smooth compactifications of anisotropic tori, while
  [Sam Streeter, *Math. Z.* **301** (2022), 627–664, Theorem 1.1 & §3 eq. (3.2) (`arXiv:2009.01106`)](https://doi.org/10.1007/s00209-021-02922-4)
  (when the defining field extension $E / K$ of the norm form is Galois of prime degree or degree
  coprime to $m$) and [`NormFormCampanaManin`](../NormFormCampanaManin/README.md) (for general
  Galois extensions $E / K$ and weights $m \ge 2$) treated only the Picard-rank-$1$
  projective-space compactification $X_\Sigma = \mathbb{P}_K^{d-1}$ of the projective norm-form
  torus $\operatorname{Res}_{E/K}\mathbb{G}_m / \mathbb{G}_m$ with its single $K$-irreducible
  boundary hypersurface $Z(N_\omega)$ (where ordinary Campana and weak Campana points coincide and
  Darmon points / arbitrary quasi-Campana multiplicity sets are not treated; note that
  $\operatorname{Res}_{E/K}\mathbb{G}_m / \mathbb{G}_m$ is isomorphic to the norm-one torus
  $R^{(1)}_{E/K}\mathbb{G}_m$ when $E / K$ is cyclic, as in our $\mathbb{Q}(\zeta_5) / \mathbb{Q}$
  witness above, whereas for non-cyclic Galois extensions such as biquadratic extensions these tori
  need not be isomorphic, having character-lattice Galois coinvariants $C_2 \times C_2$ and $C_4$,
  respectively). The present module generalizes the harmonic-analytic and Mackey idèle-transfer
  method from $\mathbb{P}_K^{d-1}$ to **arbitrary** $K$-anisotropic algebraic tori $T$ (including
  both projective norm-form tori $\operatorname{Res}_{E/K}\mathbb{G}_m / \mathbb{G}_m$ and norm-one
  tori $R^{(1)}_{E/K}\mathbb{G}_m$), **arbitrary** smooth complete $G$-equivariant fans $\Sigma$ of
  any Picard rank $\#(R / G) \ge 1$ with orbit-varying weights $\mathbf{m}$, and **arbitrary**
  quasi-Campana multiplicity sets $\mathcal{M}$ (unifying ordinary Campana, ordinary Darmon, and
  weak Campana points in a single theorem).

## Proof Architecture

1. **Enlarged Spherical Group, Finite-Index Compactness, and Northcott/Poisson (`AnisotropicTorusAdeles.lean`):**
   Rather than forming $T(\mathbb{A}_K) / K_{\mathbb{A}}^{\max}$ directly—whose local image at a
   ramified place $v$ can be a proper finite-index sublattice of $N^{D_v}$ (e.g., splitting-field
   valuations lying in $e_v \mathbb{Z} \subset \mathbb{Z}$)—we define the enlarged locally compact
   abelian group `SphericalToricGroup` $= V_\infty \times D_{\mathrm{fin}}$, where
   $V_\infty = \prod_{v \mid \infty} (N_{\mathbb{R}})^{H_v}$ (`ArchToricSpace`) and
   $D_{\mathrm{fin}} = \bigoplus_{v \nmid \infty} N^{D_v}$ (`DiscToricSpace`) uses the full
   $D_v$-invariant cocharacter lattice $N^{D_v}$ (`DiscToricFiber`) at every finite place.
   Compactness of the quotient `SphericalToricGroup ⧸ sphericalLattice` (`compactSpace_sphericalQuotient`)
   is proved by combining compactness of `AdelicTorusNormOne ⧸ principalAdelicTorus` (from
   $K$-anisotropy $M^G = \{0\}$) with finite index of `image(adelicToSpherical)` inside
   `SphericalToricGroup` (bounded modulo $e_v$ across the finitely many ramified places), after
   which abstract LCA Poisson summation (`anisotropic_toric_poisson_zeta`) expands the height zeta
   series over the discrete Pontryagin dual `SphericalToricChar` of
   `SphericalToricGroup ⧸ sphericalLattice` (restricted to the admissible image via
   `sphericalMIndicator`).
2. **Archimedean Fan Laplace Transform and Frequency-Shifted Cross-Cone Cancellation Bound (`ArchimedeanFanTransform.lean`):**
   At each archimedean place $v \mid \infty$ with decomposition group $H_v \le G$ ($|H_v| \in \{1, 2\}$),
   the fixed subspace $(N_{\mathbb{R}})^{H_v} \cong \mathbb{R}^{d_v}$ (`ArchToricFiber`) decomposes
   across the $d_v$-dimensional fixed-subspace cones `openArchFaceCone` cut out by $H_v$-invariant
   faces $F \in \text{`maxArchFaces`}$ of $\Sigma$ having **exactly $d_v$ $H_v$-orbits of rays**
   (`faceOrbits`, whose orbit-sum vectors $e_O = \text{`archOrbitVec`}$ form an $\mathbb{R}$-basis
   `faceBasis` of $(N_{\mathbb{R}})^{H_v}$; note that an ambient invariant face $F$ may contain
   $> d_v$ rays when $|H_v| = 2$ pairs conjugate rays). While individual cone products
   $\prod_{O \in \text{faceOrbits}(F)} (s c_O + 2\pi i\, \ell_v(e_O))^{-1}$ are not individually
   $L^1$-summable over the dual lattice for $d_v \ge 2$, global continuity of $e^{-s \psi_v(x)}$
   across interior facets allows coordinatewise 1D integration by parts (`archFiberTransform_hoffmann`),
   cancelling all first-order facet jumps. Because Batyrev–Tschinkel (`alg-geom/9411009`,
   Proposition 2.3.3) restricts $s$ to a compact set, on unbounded vertical strips
   $0 < \sigma_{\mathrm{lo}} \le \operatorname{Re}(s) \le \sigma_{\mathrm{hi}}$ we retain the
   imaginary-part frequency shifts $c_O \operatorname{Im}(s)$ (`norm_archFiberTransform_le`),
   proving

   $$
   \bigl|\widehat{H}_v(s, \ell_v)\bigr|
   \le C_v \bigl(1 + |\operatorname{Im}(s)|\bigr)
   \sum_{F \in \mathrm{maxArchFaces}(v)} \prod_{O \in \mathrm{faceOrbits}(v, F)}
   \bigl(1 + \bigl|c_O \operatorname{Im}(s) + 2\pi \ell_v(e_O)\bigr|\bigr)^{-(1 + 2\theta_0)}
   $$

   with $\theta_0 = \bigl(2 (1 + \max_{v \mid \infty} d_v)\bigr)^{-1}$ (`archDecayTheta`, where
   $d_v = \dim_{\mathbb{R}} (N_{\mathbb{R}})^{H_v}$, so $2\theta_0 \le 1 / d_v$ whenever $d_v \ge 1$
   and $\theta_0 > 0$ unconditionally). For $0 \le \theta \le \theta_0$ and $s = \sigma + i t$,
   bounding
   $(2 + |t| + \|\ell(\chi)\|)^{\theta} \ll_{\Sigma, \mathbf{m}} (1 + |t|) \prod_{v \mid \infty} \prod_{O \in \mathrm{faceOrbits}(v, F_v)} (1 + |c_O t + 2\pi \ell_v(e_O)|)^{\theta}$
   via the triangle inequality reduces each shifted factor's exponent to
   $-(1 + 2\theta_0 - \theta) \le -(1 + \theta_0) < -1$. Since $\{e_O : O \in \mathrm{faceOrbits}(v, F_v)\}$
   is a basis of $(N_{\mathbb{R}})^{H_v}$ on each maximal face tuple, the invertible linear
   frequency map `faceTupleFreqEquiv` reduces summation over $\mathbb{Z}^{r_\infty}$ (modulo the
   finite torsion kernel of `sphericalCharCoord`) to shifted convergent 1D lattice $p$-series
   (`abstract_lattice_freq_summable`) whose upper bounds are uniform in the real shifts $c_O t$,
   yielding the vertical-strip weighted summability bound (`summable_weighted_archGlobalTransform`)
   $\sum_\chi |\widehat{H}_\infty(\sigma + i t, \chi)| (2 + |t| + \|\ell(\chi)\|)^{\theta} \le C_{\mathrm{arch}} (1 + |t|)^{|\Omega_K^\infty| + 1}$.
3. **Unramified Cocharacter Decomposition, Mackey $L$-Regularization, and Character-Orthogonality
   Positivity (`UnramifiedMPointEuler.lean`):**
   At unramified finite places $v \notin S$, $T(K_v) / K_v^{\max} \cong N^{D_w}$; isolating the
   finite critical weight-$1$ set $W_1 = \{m_i e_i : i \in R\} \sqcup \mathcal{I}_{\mathcal{M}}$
   (with uniform gap $\phi_{\Sigma, \mathbf{m}}(\nu_n) \ge 1 + (\prod_{i \in R} m_i)^{-1}$ outside
   $\{0\} \cup W_1$) and pulling back each $G$-orbit $\mathcal{O} = G \cdot n_0 \in W_1 / G$ along
   the Mackey cocharacter transfer $\tilde{\Phi}_{n_0} : \mathbb{I}_{E^{\operatorname{Stab}_G(n_0)}} \to T(\mathbb{A}_K)$
   regularizes the Euler product by $\prod_{\mathcal{O} \in W_1 / G} L(s, \chi \circ \tilde{\Phi}_{\mathcal{O}})$
   via [shared spherical Größencharakter theory](../../Core/NumberTheory/Arith/Thesis/SphericalGrossenchar/README.md).
   Because $M^G = \{0\}$, the diagonal norm ray $\mathbb{R}_{>0} \hookrightarrow \mathbb{I}_{F_{\mathcal{O}}}$
   lies in $\ker(\tilde{\Phi}_{\mathcal{O}})$ (preventing shifted poles on $\operatorname{Re}(s) = 1$).
   Moreover, the maximal-pole characters $V_{T, \mathcal{M}} = \{\chi : \forall \mathcal{O} \in W_1 / G,\; \chi \circ \tilde{\Phi}_{\mathcal{O}} \equiv 1\}$
   form a finite subgroup of the Pontryagin dual (since $\{m_i u_i : i \in R\} \subseteq W_1$ spans
   $N_{\mathbb{R}}$), and evaluating $\chi \circ \tilde{\Phi}_{n_0} \equiv 1$ at degree-$1$
   uniformizers shows that every $\chi \in V_{T, \mathcal{M}}$ is identically $1$ on
   $\Omega_1 = \prod_{v \in S} K_v^{\max} \times \prod_{v \notin S} (K_v^{\max} \sqcup \bigsqcup_{n \in W_1^{D_w}} (\nu_n + K_v^{\max}))$
   while $\sum_{\chi \in V_{T, \mathcal{M}}} \chi \ge 0$ everywhere on the admissible local
   $\mathcal{M}$-point space by finite-group character orthogonality, proving strict positivity
   $c > 0$ of the combined maximal-order residue (hence exact polynomial degree $b - 1$).
4. **Higher-Order Perron Smoothing and Iterated Difference Unsmoothing (`ToricPerronTauberian.lean`):**
   Applying $(|\Omega_K^\infty| + 2)$-fold logarithmic Perron smoothing, shifting the contour across
   the order-$b$ pole at $s = 1$ to $\operatorname{Re}(s) = 1 - \eta$, and unsmoothing through
   $|\Omega_K^\infty| + 2$ adaptive-step first-difference stages
   ([`toric_m_point_tauberian_power_saving`](ToricPerronTauberian.lean), adapting
   [`NormFormCampanaManin.MackeyRegularization`](../NormFormCampanaManin/MackeyRegularization.lean))
   establishes $B P(\log B) + O(B^{1 - \delta})$.
