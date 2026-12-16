# Sharp Scaling, Multi-Valley Anisotropy, and Hawking-Compactness Dichotomy for 4D Vacuum Anisotropic Trapped Surfaces

In the four-dimensional vacuum Einstein equations $R_{\mu\nu} = 0$, the formation of closed
trapped 2-surfaces and apparent horizons (marginally outer trapped surfaces, MOTS) from anisotropic
incoming gravitational radiation is governed—via the incoming-null-cone graph-cut reduction
$S_R = \{\underline{u} = \delta,\, 1 - u = R(\omega)\}$ ($R(\omega) = r_{\mathrm{cone}} e^{-\varphi(\omega)}$)
of [Klainerman, Luk, and Rodnianski (*Invent. Math.* **198** (2014), 1–26, Proposition 2, Proposition 4, and Theorem 5)](https://arxiv.org/abs/1302.5951)—by
the deformed null-expansion operator and prescribed spherical Liouville equation on the unit round
2-sphere $(\mathbb{S}^2, \gamma_0)$:

$$
\mathrm{klrRadiusOp}\,R(\omega) := -\Delta_{\mathbb{S}^2} R(\omega) + \frac{|\nabla_{\mathbb{S}^2} R(\omega)|^2}{R(\omega)} + R(\omega) < \frac{1}{2} M_0(\omega)
\iff
\Delta_{\mathbb{S}^2}\varphi(\omega) + 1 < \frac{1}{2} \frac{M_0(\omega)}{r_{\mathrm{cone}}} e^{\varphi(\omega)},
$$

and for prescribed marginally outer trapped surfaces ($\mathrm{tr}\,\chi = 0$ on $S_R$),

$$
\mathrm{klrRadiusOp}\,R(\omega) = \frac{1}{2} r_{\mathrm{cone}} M_0(\omega)
\iff
\Delta_{\mathbb{S}^2}\varphi(\omega) + 1 = \frac{1}{2} M_0(\omega) e^{\varphi(\omega)},
$$

where $M_0(\omega) \ge 0$ is the integrated incoming shear energy flux across $\underline{u} \in [0, \delta]$.

This package establishes the **exact optimal scaling constants, multi-valley horizon anisotropy law,
and supercritical Hawking-compactness finite-slab dichotomy** for this 4D vacuum horizon-formation
elliptic system on $(\mathbb{S}^2, \gamma_0)$, advancing the published and preprint bounds of
Klainerman–Luk–Rodnianski (2014), [An–Han (`arXiv:2010.12524`, 2021)](https://arxiv.org/abs/2010.12524),
and [An (*Ann. of Math.* **201**(3) (2025), 775–908)](https://arxiv.org/abs/2401.02003), as well as
the incoming-cone KLR graph-cut regime of the supercritical mass-to-radius compactness question
([ProofAtlas 4D Vacuum Weak Cosmic Censorship Conjecture, Featured Task 01](https://www.proofatlas.ai/collaboration/weak-cosmic-censorship-conjecture/)).

## Main Results and Comparison with Prior Literature

### 1. Sharp Single-Cap $\epsilon^4$ Scaling and Exact Leading Constant $3$

* **Prior literature:** For shear flux $M_0 \ge M_{\mathrm{star}} > 0$ concentrated on a single
  geodesic cap $B_p(\epsilon) \subset \mathbb{S}^2$, Klainerman–Luk–Rodnianski (*Invent. Math.*
  **198** (2014), Proposition 4 & Theorem 5) constructed a smooth strict supersolution with
  $\max_{\mathbb{S}^2} e^\varphi \le C / (M_{\mathrm{star}} \epsilon^5)$. An–Han
  (`arXiv:2010.12524`, Lemma 3.7) improved this to $\epsilon^{-(4.2 + \delta)}$, and An
  (*Ann. of Math.* **201**(3) (2025), §9 eq. (9.12)) obtained $\epsilon^{-(4 + \delta)}$ for
  $\delta > 0$ (with constant diverging as $\delta \downarrow 0$), leaving open both whether the
  $+\delta$ exponent loss can be eliminated for smooth $C^2(\mathbb{S}^2)$ barriers and whether
  $\epsilon^4$ is the true sharp threshold across general non-axisymmetric trapped surfaces.
* **Advance in this package:**
  * [**`sharp_single_cap_barrier_upper_bound`**](SharpSingleCapBarrier.lean) (and radius form
    [**`sharp_single_cap_trapped_radius_existence`**](SharpSingleCapBarrier.lean)): for every pole
    $p \in \mathbb{S}^2$, cap radius $\epsilon \in (0, \pi/2]$, amplitude $M_{\mathrm{star}} > 0$,
    precision $\eta > 0$, and $M_0 : \mathbb{S}^2 \to \mathbb{R}$ with $M_0 \ge 0$ on $\mathbb{S}^2$
    and $M_0 \ge M_{\mathrm{star}}$ on $B_p(\epsilon)$, there exists a globally smooth
    $\varphi \in C^2(\mathbb{S}^2)$ solving $\Delta_{\mathbb{S}^2}\varphi + 1 < \frac{1}{2} M_0 e^\varphi$
    everywhere on $\mathbb{S}^2$ such that
    $$\max_{\omega \in \mathbb{S}^2} e^{\varphi(\omega)} = e^{\varphi(-p)} \le \frac{3 + \eta}{M_{\mathrm{star}} \sin^4(\epsilon/2) \cos^2(\epsilon/2)}.$$
  * [**`universal_single_cap_radius_upper_bound`**](CylindricalSymmetrizationAndPohozaev.lean) and
    [**`universal_single_cap_phi_lower_bound`**](CylindricalSymmetrizationAndPohozaev.lean):
    conversely, for **every** (not necessarily axisymmetric) $\varphi \in C^2(\mathbb{S}^2)$ solving
    $\Delta_{\mathbb{S}^2}\varphi + 1 < \frac{1}{2} M_0 e^\varphi$ (equivalently every positive
    $R \in C^2(\mathbb{S}^2)$ solving $\mathrm{klrRadiusOp}\,R < \frac{1}{2} M_0$) with any
    (not necessarily continuous or measurable) $M_0 \le M_{\mathrm{star}}$ on $\mathbb{S}^2$ and
    $M_0 \le 0$ outside $\overline{B_p(\epsilon)}$,
    $$\frac{3 \cos^2(\epsilon/2)}{M_{\mathrm{star}} \sin^4(\epsilon/2)} < e^{\varphi(-p)} \qquad \left(\text{equivalently } R(-p) < \frac{M_{\mathrm{star}} \sin^4(\epsilon/2)}{3 \cos^2(\epsilon/2)}\right).$$
    As $\epsilon \downarrow 0$ and $\eta \downarrow 0$, both bounds coalesce to
    $\frac{48}{M_{\mathrm{star}} \epsilon^4} (1 + O(\epsilon^2))$, determining **both** the exact
    exponent $4$ and the exact universal constant $3$ (asymptotic constant $48$).

### 2. Exact Two-Sided $n$-Valley $\epsilon^{2/n}$ MOTS Anisotropy Law at Arbitrary Amplitude

* **Prior literature:** For $n \ge 1$ pairwise $d_0$-separated shear caps
  $B_{p_1}(\epsilon), \dots, B_{p_n}(\epsilon) \subset \mathbb{S}^2$, An–Han (`arXiv:2010.12524`,
  Lemma 7.3) constructed an $n$-cap supersolution scaling as $\epsilon^{-(2 + 2.2/n + \delta)}$.
  For solutions $\varphi \in C^2(\mathbb{S}^2)$ of the prescribed MOTS equation
  $\Delta_{\mathbb{S}^2}\varphi + 1 = \frac{1}{2} M_0 e^\varphi$, An–Han (Theorem 1.6,
  Proposition 7.2, and Theorem 7.4) required a **small-amplitude restriction**
  $0 \le M_0 \le \nu(n) \sim 2/n \to 0$ in their subsolution barrier and proved only the
  **one-sided** bound $\varphi(p_i) - \inf_{\mathbb{S}^2}\varphi \le \frac{1}{2n}\ln\epsilon + C$.
* **Advance in this package:**
  * [**`sharp_multi_cap_supersolution_bound`**](MultiValleyAnisotropy.lean): eliminates the
    $0.2/n + \delta$ exponent loss completely via dynamic parameter selection
    $\delta(\epsilon) = \bigl(2(1 + \ln(2/u_{\mathrm{out}}))\bigr)^{-1}$, constructing a smooth
    strict supersolution $\Phi_{\mathrm{sup}} \in C^2(\mathbb{S}^2)$ with
    $e^{\Phi_{\mathrm{sup}}(\omega)} \le C_{\mathrm{sup}}(n, d_0) / (m \epsilon^{2 + 2/n})$ globally
    and $e^{\Phi_{\mathrm{sup}}(p_i)} \le C_{\mathrm{val}}(n, d_0) / (m \epsilon^2)$ at every valley
    center $p_i$.
  * [**`sharp_multi_cap_subsolution_bound`**](MultiValleySubsolutionAndMOTS.lean): removes the
    small-amplitude restriction $M_{\mathrm{star}} \le \nu(n)$ completely by superposition of $n$
    cap-Liouville sub-barriers whose quadratic flux cores absorb arbitrarily large $M_{\mathrm{star}} > 0$,
    yielding $e^{\Phi_{\mathrm{sub}}(p_i)} \ge c_{\mathrm{val}}(n, d_0) / (M_{\mathrm{star}} \epsilon^2)$
    and $e^{\Phi_{\mathrm{sub}}(q)} \ge c_{\mathrm{ext}}(n, r_0) / (M_{\mathrm{star}} \epsilon^{2 + 2/n})$
    outside $\bigcup_{j=1}^n B_{p_j}(r_0)$.
  * [**`two_sided_multi_valley_mots_anisotropy`**](MultiValleySubsolutionAndMOTS.lean) and KLR
    horizon-radius form
    [**`two_sided_multi_valley_klr_radius_anisotropy`**](MultiValleySubsolutionAndMOTS.lean): for
    **arbitrary** amplitudes $0 < m \le M_{\mathrm{star}}$ and **every** smooth solution
    $\varphi \in C^2(\mathbb{S}^2)$ of $\Delta_{\mathbb{S}^2}\varphi + 1 = \frac{1}{2} M_0 e^\varphi$
    (respectively $R \in C^2(\mathbb{S}^2)$ of $\mathrm{klrRadiusOp}\,R = \frac{1}{2} r_{\mathrm{cone}} M_0$),
    every valley center $p_i$ and every exterior point $q \notin \bigcup_{j=1}^n B_{p_j}(r_0)$ obey
    the **exact two-sided $\frac{2}{n}\ln\epsilon$ anisotropy law**
    $$\left|(\varphi(p_i) - \varphi(q)) - \frac{2}{n}\ln\epsilon\right| = \left|\ln\frac{R(q)}{R(p_i)} - \frac{2}{n}\ln\epsilon\right| < \ln\frac{M_{\mathrm{star}}}{m} + C_{\mathrm{aniso}}(n, d_0, r_0),$$
    together with matching two-sided $\Theta(\epsilon^{-2})$ valley bounds and
    $\Theta(\epsilon^{-2 - 2/n})$ exterior bounds.
  * [**`multi_valley_profile_satisfiable`**](MultiValleySubsolutionAndMOTS.lean): constructs an
    explicit globally smooth $C^2(\mathbb{S}^2)$ quintic-Hermite multi-cap shear profile $M_0$
    certifying joint non-vacuity of all hypotheses for every $n \ge 1$, $d_0$-separated tuple $p$,
    and $0 < m \le M_{\mathrm{star}}$.

### 3. Supercritical Hawking-Compactness Finite-Slab Obstruction vs. Deep-Slab Dichotomy

* **Problem context:** Along an incoming vacuum null cone originating from a round 2-sphere of area
  $4\pi r_{\mathrm{cone}}^2$ ($r_{\mathrm{cone}} > 0$) with $\mathrm{tr}\,\underline{\chi} = -2/r_{\mathrm{cone}}$
  and $\mathrm{tr}\,\chi(\omega) = \frac{2}{r_{\mathrm{cone}}}\bigl(1 - \frac{M_0(\omega)}{2 r_{\mathrm{cone}}}\bigr)$,
  the scale-invariant physical Hawking compactness is
  $$\frac{2 m_H}{r_{\mathrm{cone}}} = 1 + \frac{1}{16\pi} \int_{\mathbb{S}^2} \mathrm{tr}\,\chi(\omega)\,\mathrm{tr}\,\underline{\chi}(\omega)\,r_{\mathrm{cone}}^2\,d\mu_{\mathbb{S}^2}(\omega) = \frac{1}{8\pi r_{\mathrm{cone}}} \int_{\mathbb{S}^2} M_0(\omega)\,d\mu_{\mathbb{S}^2}(\omega).$$
  In spherical symmetry, $2 m_H / r_{\mathrm{cone}} > 1$ makes the initial round sphere immediately
  trapped. Outside spherical symmetry, ProofAtlas Featured Task 01 asks whether supercritical
  compactness criteria ($2 m_H / r_{\mathrm{cone}} > 1$, without smallness or anisotropy bounds)
  force trapped-surface formation inside a fixed characteristic slab $\{R(\omega) \ge \lambda_{\mathrm{slab}} r_{\mathrm{cone}}\}$
  bounded away from the cone vertex.
* **Advance in this package:**
  [**`hawking_compactness_finite_slab_dichotomy`**](HawkingCompactnessFiniteSlabDichotomy.lean)
  proves that for **every** $p \in \mathbb{S}^2$, $r_{\mathrm{cone}} > 0$, supercritical excess
  $\Delta_H > 0$, and concentration radius $\epsilon \in (0, \pi/2]$, the explicit smooth profile
  $M_0 = \mathrm{smoothHawkingProfile}\,p\,r_{\mathrm{cone}}\,\Delta_H\,\epsilon \in C^2(\mathbb{S}^2)$
  has $M_0 \ge 0$ and exact supercritical Hawking compactness
  $\mathrm{hawkingCompactness}\,p\,r_{\mathrm{cone}}\,M_0 = 1 + \Delta_H > 1$, while obeying the
  sharp $\Theta\bigl((1 + \Delta_H)\epsilon^2 r_{\mathrm{cone}}\bigr)$ slab-depth dichotomy:
  1. **Universal finite-slab obstruction:** every (even non-axisymmetric) positive
     $R \in C^2(\mathbb{S}^2)$ solving $\mathrm{klrRadiusOp}\,R < \frac{1}{2} M_0$ satisfies
     $$R(-p) < \frac{8}{3} (1 + \Delta_H) \frac{\sin^2(\epsilon/2)}{\cos^2(\epsilon/2)}\,r_{\mathrm{cone}},$$
     ruling out all smooth KLR trapped graph cuts inside $\{R \ge \lambda_{\mathrm{slab}} r_{\mathrm{cone}}\}$
     whenever $\frac{8}{3}(1 + \Delta_H)\tan^2(\epsilon/2) \le \lambda_{\mathrm{slab}}$, no matter how
     large $1 + \Delta_H$ is;
  2. **Deep-slab trapped cut and nested outer untrapped barrier:** the exact same $M_0$ admits
     smooth $R_{\mathrm{in}}, R_{\mathrm{out}} \in C^2(\mathbb{S}^2)$ satisfying everywhere on
     $\mathbb{S}^2$
     $$0 < R_{\mathrm{in}}(\omega) < R_{\mathrm{out}}(\omega), \qquad \mathrm{klrRadiusOp}\,R_{\mathrm{in}}(\omega) < \frac{1}{2} M_0(\omega) < \mathrm{klrRadiusOp}\,R_{\mathrm{out}}(\omega),$$
     and $\frac{1}{16}(1 + \Delta_H)\sin^2(\epsilon/4)\,r_{\mathrm{cone}} \le R_{\mathrm{in}}(-p) \le R_{\mathrm{in}}(\omega)$.

## Module Architecture

* [`SphereLaplaceBeltramiAndNullDeformation.lean`](SphereLaplaceBeltramiAndNullDeformation.lean):
  Canonical unit round 2-sphere `UnitSphere2` ($\mathbb{S}^2 \subset \mathbb{R}^3$), compactness,
  intrinsic geodesic distance `sphereDist`, open/closed geodesic caps, degree-0 homogeneous
  extension `homogExt`, `IsC2OnSphere`, intrinsic gradient `sphereGradSq` and Laplace–Beltrami
  operator `sphereLaplacian`, maximum principle `sphereLaplacian_nonpos_at_max`, and global
  semilinear elliptic comparison principles `liouville_sub_lt_of_strict` and
  `liouville_lt_sup_of_strict` (valid even when $M_0 \equiv 0$ outside small caps).
* [`PolarReductionAndKLRDeformation.lean`](PolarReductionAndKLRDeformation.lean):
  Pole-height variable $u = 1 - \langle p, \omega\rangle \in [0, 2]$, globally pole-free polar
  Laplace–Beltrami identity `sphereLaplacian_polarProfile`, Klainerman–Luk–Rodnianski operator
  `klrRadiusOp`, and exact algebraic equivalence `klrRadiusOp_radiusOfPhi` under
  $R = r_0 e^{-\varphi}$.
* [`CapBarrierProfile.lean`](CapBarrierProfile.lean):
  Closed-form $C^2(\mathbb{S}^2)$ 3-zone cap-Liouville profile `capBarrierProfile σ u_in u_out`
  gluing the exact spherical Liouville core, quadratic-flux linear ramp antiderivative
  `capRampAntideriv`, and harmonic-shift logarithmic tail via the quadratic matching root
  `capRootW`.
* [`SharpSingleCapBarrier.lean`](SharpSingleCapBarrier.lean):
  Proof of `sharp_single_cap_barrier_upper_bound` and `sharp_single_cap_trapped_radius_existence`.
* [`MultiValleyAnisotropy.lean`](MultiValleyAnisotropy.lean):
  Multi-pole superposition with dynamic logarithmic cutoff $\delta(\epsilon)$ proving
  `sharp_multi_cap_supersolution_bound` ($\epsilon^{-(2 + 2/n)}$ globally and $\epsilon^{-2}$ at
  each valley center, with zero $+\delta$ loss).
* [`MultiValleySubsolutionAndMOTS.lean`](MultiValleySubsolutionAndMOTS.lean):
  Arbitrary-amplitude $n$-cap strict subsolution `sharp_multi_cap_subsolution_bound`, exact
  two-sided MOTS anisotropy law `two_sided_multi_valley_mots_anisotropy` (and KLR radius form
  `two_sided_multi_valley_klr_radius_anisotropy`), and smooth $C^2(\mathbb{S}^2)$ satisfiability
  witness `multi_valley_profile_satisfiable`.
* [`CylindricalSymmetrizationAndPohozaev.lean`](CylindricalSymmetrizationAndPohozaev.lean):
  Orthonormal-frame Archimedes cylindrical coordinates `cylMap`, azimuthal averaging `cylAvg`,
  Cauchy–Schwarz sub-differential inequality `cylAvg_klr_subdifferential` reducing general
  non-axisymmetric $C^2(\mathbb{S}^2)$ KLR solutions to a 1D spherical Liouville differential
  inequality, Pohozaev multiplier identity `pohozaev_1d_liouville_lower_bound`, and universal bounds
  `universal_single_cap_radius_upper_bound` and `universal_single_cap_phi_lower_bound`.
* [`HawkingCompactnessFiniteSlabDichotomy.lean`](HawkingCompactnessFiniteSlabDichotomy.lean):
  Archimedes surface integral `sphereIntegral`, physical null expansions and Hawking compactness
  `hawkingCompactness`, `hawkingCompactness_eq_shear_integral`, smooth $C^2(\mathbb{S}^2)$
  supercritical profile `smoothHawkingProfile`, and `hawking_compactness_finite_slab_dichotomy`.
