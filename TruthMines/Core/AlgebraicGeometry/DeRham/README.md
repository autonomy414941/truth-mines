# Algebraic de Rham Cohomology and Katz–Oda Gauss–Manin Connections

This directory provides reusable algebraic-geometry infrastructure for relative algebraic de Rham cohomology $H^1_{\mathrm{dR}}(S/K)$ and Katz–Oda Gauss–Manin connections on affine families of curves with free rank-1 Kähler differentials $\Omega^1_{S/K} \simeq_S S$, instantiated for odd-degree hyperelliptic curves and 4-branch cyclic covers of $\mathbb{P}^1 \setminus \{0, 1, \tau, \infty\}$.

All derivations use Mathlib's `Derivation ℤ R R` (with lifts typed via Mathlib's `DifferentialAlgebra`), all Kähler differentials use Mathlib's `KaehlerDifferential K S` (`Ω[S⁄K]`), relative algebraic de Rham cohomology reuses `Curves.HdR`, `Curves.classOf`, `Curves.classOf_D`, and `Curves.classOf_eq_zero` from [`TruthMines/Core/NumberTheory/Transcendence/Curves/Algebra.lean`](../../NumberTheory/Transcendence/Curves/Algebra.lean), and the punctured base line reuses `Curves.Line` from [`TruthMines/Core/NumberTheory/Transcendence/Curves/Cover/Defs.lean`](../../NumberTheory/Transcendence/Curves/Cover/Defs.lean).

## Modules

### [`KaehlerGaussManin.lean`](KaehlerGaussManin.lean)

General Katz–Oda Gauss–Manin connection framework for $K$-algebras $S$ over a differential base field $(K, d_K)$ (`dK : Derivation ℤ K K`) whose module of Kähler differentials is free of rank 1 (`e : Ω[S⁄K] ≃ₗ[S] S`), following Katz & Oda (1968):

- Reuses `Curves.HdR K S` ($H^1_{\mathrm{dR}}(S/K) := \Omega^1_{S/K} / d_{S/K}(S)$), `Curves.classOf K S`, `Curves.classOf_D`, and `Curves.classOf_eq_zero` from `Transcendence/Curves/Algebra.lean`.
- `IsDerivationLift`, `IsKaehlerLieDerivative`, `isKaehlerLieDerivative_unique` — lifts of a base derivation $d_K$ to $S$ (abbreviated via Mathlib's `DifferentialAlgebra`) and the unique Lie derivative $\mathcal{L}_{d_S}$ on $\Omega^1_{S/K}$ satisfying $\mathcal{L}_{d_S}(a \, db) = d_S(a)\,db + a\,d(d_S(b))$.
- `AlgebraicConnection`, `katzOdaConnectionOfLieDeriv`, `mkCurveLieDerivative` — given a free rank-1 trivialization `e : Ω[S⁄K] ≃ₗ[S] S`, builds the Lie derivative $\mathcal{L}_{d_S}$ and descends it to a $d_K$-connection $\nabla_{d_K}$ on `Curves.HdR K S`.
- `katzOdaConnection_independent_of_lift` — **lift independence (Cartan's formula)**: given `e : Ω[S⁄K] ≃ₗ[S] S` (so $\Omega^2_{S/K} = 0$ and `Curves.HdR K S` computes $H^1_{\mathrm{dR}}(S/K)$), any two lifts of $d_K$ to $S$ induce the same Katz–Oda connection on `Curves.HdR K S`.
- `FilteredConnectionModule`, `HorizontalMap`, `FilteredConnectionIso`, `matrixConnection`, `firstHalfSubmodule`, `horizontalMapOfMatrixGauge`, `gauge_eq_of_horizontalMap`, `filteredConnectionIsoOfMatrixGauge` — filtered connection modules, horizontal morphisms, and gauge-equivalence correspondence between matrix connections $\nabla(v) = d_K(v) + M v$ and gauge identities $d_K(G) + M_2 G = G M_1$.
- `polyCoeffDeriv`, `polyTotalDeriv`, `derivation_unit_zpow` — coefficientwise and total derivations on $K[X]$ (built on Mathlib's `Derivation.mapCoeffs` and `Polynomial.derivative'`), plus the logarithmic power rule for units.

### [`HyperellipticDeRham.lean`](HyperellipticDeRham.lean)

Algebraic de Rham cohomology and filtered Katz–Oda Gauss–Manin connection for an odd-degree affine hyperelliptic curve $Y^2 = h(u)$ ($\deg h = 2g + 1$, $\operatorname{char} K = 0$, $\gcd(h, h') = 1$ via Bézout relation $a h + b h' = 1$), following Kedlaya (2001, §§2–3):

- `HyperellipticRing K h` — coordinate ring $S = K[u, Y]/(Y^2 - h(u))$ of the affine curve $C \setminus \{\infty\}$ (retaining finite Weierstrass points, in contrast to Kedlaya §3's punctured model inverting $Y$), with free $K[u]$-module decomposition `hyperellipticDecompEquiv : HyperellipticRing K h ≃ₗ[K] K[X] × K[X]` built via Mathlib's `AdjoinRoot.powerBasisAux'`.
- `omegaZero`, `omegaZero_indep`, `hyperellipticDualDeriv`, `hyperellipticKaehlerEquiv` — trivialization $\Omega^1_{S/K} \simeq_S S$ by the nowhere-vanishing regular differential $\omega_0 = \frac{du}{Y} := a Y \, du + 2 b \, dY$ (anti-invariant under $Y \mapsto -Y$), proved independent of the Bézout witness $(a, b)$.
- `hyperellipticExactOp`, `hyperellipticExactOp_reduction`, `hyperellipticExactOp_unique` — Kedlaya reduction modulo exact forms $D_h(q) = h q' + \frac{1}{2} h' q$ on 1-forms odd under $Y \mapsto -Y$, written $f(u)\,\omega_0$ with even polynomial coefficient $f \in K[u]$.
- `hyperellipticDeRhamBasisEquiv`, `hyperellipticDeRham_even_vanishing`, `hyperellipticDeRham_even_reduction` — **dimension-$2g$ algebraic de Rham basis**:
  $$H^1_{\mathrm{dR}}(S/K) \simeq_K K^{2g}$$
  with basis $[u^k \, \omega_0]$ for $0 \le k < 2g$, together with even-part vanishing (`hyperellipticDeRham_even_vanishing`: $g(u) Y \omega_0 = g(u)\,du$ is exact) and basis coordinate extraction for odd 1-forms $p(u)\,\omega_0$ (`hyperellipticDeRham_even_reduction`).
- `hyperellipticHodgeFil`, `hyperellipticHodgeFil_indep` — affine Hodge subspace $\operatorname{span}_K \{[u^k \, \omega_0] : 0 \le k < g\} \subset H^1_{\mathrm{dR}}(S/K)$, proved independent of the Bézout witness $(a, b)$.
- `hyperellipticDerivLift`, `hyperellipticFilteredGMModule`, `hyperellipticFilteredGMModule_canonical`, `hyperellipticFilteredGMModule_conn_eq`, `hyperellipticFilteredGMIso` — explicit lift of $d_K$ to $S$, the resulting filtered Katz–Oda Gauss–Manin connection module on `Curves.HdR K S` (proved canonical, i.e., independent of the Bézout witness), and its filtered connection isomorphism to the $2g \times 2g$ matrix connection `(Fin (2 * g) → K, matrixConnection dK M, firstHalfSubmodule K g)` for arbitrary genus $g$.

### [`CyclicDeRham.lean`](CyclicDeRham.lean)

Algebraic de Rham cohomology, character direct-summand retracts, and rank-2 Gauss hypergeometric Gauss–Manin connections for the 4-branch cyclic cover family
$$y^N = x^{e_0} (x - 1)^{e_1} (x - \tau)^{e_\tau}$$
over $B = K[x, (x(x-1)(x-\tau))^{-1}]$ (for `K : Type` with `[Field K]`), following Deligne & Mostow (1986, §2) and Katz (1996):

- `localizationDeriv` — unique extension of a `Derivation ℤ R R` to any localization `IsLocalization M S` via the quotient rule (without requiring `M ≤ nonZeroDivisors R`).
- `branchLine`, `PuncturedBaseRing K τ`, `CyclicCurveRing K τ N e₀ e₁ eτ`, `cyclicDecompEquiv` — punctured base ring `PuncturedBaseRing K τ := (branchLine τ).R` (reusing `Curves.Line` from `Transcendence/Curves/Cover/Defs.lean`) and cyclic cover coordinate ring $S = B[y]/(y^N - x^{e_0}(x-1)^{e_1}(x-\tau)^{e_\tau})$ with free rank-$N$ decomposition $S \simeq_K (\operatorname{Fin} N \to B)$ built via Mathlib's `AdjoinRoot.powerBasisAux'`.
- `cyclicKaehlerEquiv`, `cyclicTauDerivLift`, `cyclicGMConnection` — trivialization $\Omega^1_{S/K} \simeq_S S$ by $dx$ and the Katz–Oda Gauss–Manin connection $\nabla_{d_K}$ on `Curves.HdR K S`.
- `TwistedDeRhamH1`, `twistedGMConnection`, `hypergeomGM2x2` — twisted algebraic de Rham cohomology `PuncturedBaseRing K τ ⧸ im(D_{α,β,γ})` and the explicit $2 \times 2$ Gauss hypergeometric Gauss–Manin connection matrix in basis $([1], [x])$ (for $\tau \ne 0, 1$, where `d₀ = γ + τ * c₀` and `d₁ = τ * c₁`):
  $$M(\alpha, \beta, \gamma; \tau, d\tau) = d\tau \begin{pmatrix} \frac{\alpha - 1 - \gamma(\tau - 1)}{\tau(\tau - 1)} & \frac{\alpha - 1}{\tau - 1} \\ \frac{2 - \alpha - \beta - \gamma}{\tau(\tau - 1)} & \frac{2 - \alpha - \beta - \gamma}{\tau - 1} \end{pmatrix}.$$
- `cyclicCharIncl`, `cyclicCharProj`, `cyclicCharProj_comp_incl`, `cyclicCharIncl_horizontal`, `cyclicCharProj_horizontal` — horizontal inclusion and projection (`proj ∘ incl = id`) between `TwistedDeRhamH1` and `Curves.HdR K S` for any index $0 < i < N$, selecting the normalized $y^{N-i}$ (inverse-character $y^{-i}$) component.
- `twistedDeRhamBasisEquiv`, `twistedDeRhamBasisEquiv_horizontal` — **rank-2 twisted de Rham basis and Gauss hypergeometric Gauss–Manin isomorphism**: for $\tau \ne 0, 1$, $\alpha, \beta, \gamma \notin \mathbb{Z}_{\le 0}$ (`∀ n : ℕ, α + n ≠ 0`, `β + n ≠ 0`, `γ + n ≠ 0`), and $\alpha + \beta + \gamma \notin \mathbb{Z}_{\ge 3}$ (`∀ n : ℕ, n + 3 - α - β - γ ≠ 0`), `TwistedDeRhamH1` has dimension 2 with basis $\{[1], [x]\}$; when in addition $d_K(\alpha) = d_K(\beta) = d_K(\gamma) = 0$, it is horizontally isomorphic to `(Fin 2 → K, matrixConnection dK (hypergeomGM2x2 α β γ τ (dK τ)))`.
- `cyclicCharDirectSummand_gaussManin` — combined theorem packaging the horizontal direct-summand retract (`proj ∘ incl = id`) from `(Fin 2 → K, matrixConnection dK (hypergeomGM2x2 ...))` into `(Curves.HdR K (CyclicCurveRing K τ N e₀ e₁ eτ), cyclicGMConnection ...)`.

## Standard-Literature References

- **N. M. Katz and T. Oda (1968)**, *On the differentiation of de Rham cohomology classes with respect to parameters*, J. Math. Kyoto Univ. 8(2), 199–213.
  - Affine Katz–Oda Gauss–Manin connection via Lie derivatives and lift independence for free rank-1 $\Omega^1_{S/K} \simeq_S S$ (`katzOdaConnectionOfLieDeriv`, `katzOdaConnection_independent_of_lift`, `mkCurveLieDerivative`).
- **K. S. Kedlaya (2001)**, *Counting points on hyperelliptic curves using Monsky–Washnitzer cohomology*, J. Ramanujan Math. Soc. 16(4), 323–338, §§2–3.
  - Odd-degree affine hyperelliptic algebraic de Rham basis of dimension $2g$ (`hyperellipticDeRhamBasisEquiv`), reduction modulo exact forms (`hyperellipticExactOp_reduction`, `hyperellipticExactOp_unique`), and affine Hodge subspace (`hyperellipticHodgeFil`).
- **P. Deligne and G. D. Mostow (1986)**, *Monodromy of hypergeometric functions and non-lattice integral monodromy*, Publ. Math. IHÉS 63, 5–89, §2; **N. M. Katz (1996)**, *Rigid Local Systems*, Ann. of Math. Stud. 139, Princeton Univ. Press.
  - Twisted de Rham cohomology of $\mathbb{P}^1 \setminus \{0, 1, \tau, \infty\}$, character direct summands of cyclic covers $y^N = x^{e_0}(x-1)^{e_1}(x-\tau)^{e_\tau}$, and the rank-2 Gauss hypergeometric Gauss–Manin connection (`cyclicCharProj_comp_incl`, `twistedDeRhamBasisEquiv_horizontal`, `cyclicCharDirectSummand_gaussManin`).

## Scope and Limitations

- **Affine hyperelliptic curves**: `HyperellipticDeRham.lean` formalizes the affine curve $C \setminus \{\infty\} = \operatorname{Spec} K[u, Y]/(Y^2 - h(u))$ ($\deg h = 2g + 1$, $\operatorname{char} K = 0$), retaining the finite Weierstrass points (unlike Kedlaya §3's punctured model inverting $Y$ and taking the $-1$-eigenspace). For odd degree there is a single Weierstrass point at $\infty$, so $H^1_{\mathrm{dR}}(C \setminus \{\infty\}/K) \cong H^1_{\mathrm{dR}}(C/K)$ has dimension $2g$ and `hyperellipticHodgeFil` is the span of $[u^k \, du/Y]$ ($0 \le k < g$). Smooth projective completion at $\infty$ and comparison with hypercohomology $\mathbb{H}^1(C, \Omega^\bullet_{C/K})$ are not formalized here.
- **Cyclic cover character summands**: `CyclicDeRham.lean` constructs the horizontal direct-summand retract (`proj ∘ incl = id`) from `TwistedDeRhamH1` (of dimension 2 under the non-degeneracy hypotheses $\tau \ne 0, 1$, $\alpha, \beta, \gamma \notin \mathbb{Z}_{\le 0}$, $\alpha + \beta + \gamma \notin \mathbb{Z}_{\ge 3}$) into `Curves.HdR K S` for each non-integral index $0 < i < N$, selecting the normalized $y^{N-i}$ (inverse-character $y^{-i}$) component. A separate $\mu_N$ deck-group action / eigenspace characterization over a root-of-unity extension, full direct-sum completeness over all $0 \le i < N$ (including the trivial $i = 0$ / integral-exponent summands), and the Hodge filtration on `CyclicCurveRing` are not claimed.
- **Free rank-1 Kähler differentials**: `katzOdaConnectionOfLieDeriv`, `mkCurveLieDerivative`, and `katzOdaConnection_independent_of_lift` explicitly assume a free rank-1 trivialization `e : Ω[S⁄K] ≃ₗ[S] S` (which forces $\Omega^2_{S/K} = 0$, so `Curves.HdR K S` computes $H^1_{\mathrm{dR}}(S/K)$ and Cartan's formula reduces to $d \circ \iota$). General smooth relative curves with non-trivial $\Omega^1_{S/K}$ and higher-relative-dimension spectral-sequence Katz–Oda connections are outside the scope of this directory.
