---
status: active
summary: Pure-kernel Lean 4 formalization of Ostrowski valuative Riemann-Roch on RatFunc AlgebraicNumbers, the proper-scheme valuative center theorem and unicursal Kaehler differential vanishing on SmoothCurve, and unconditional proof of Alpoge's EffectiveMordell.PlaneGenus across five infinite plane-curve families.
---

# Valuative Riemann–Roch, proper-curve Kähler vanishing, and `EffectiveMordell.PlaneGenus` across five infinite families

Checked on 2026-12-11. This note records the pure-kernel Lean 4 formalization in
`TruthMines.PlaneGenusValuativeAndSchemeComparison` advancing the `SmoothCurve.PlaneGenus`
comparison in Levent Alpöge's December 7, 2026 `EffectiveMordell.lean` (lines 1–123), directly
addressing the target recommended in PR #88.

## Context and comparison structure

In `EffectiveMordell.lean`, `EffectiveMordell.Statement` is defined as
`Arithmetic.CurveHeights.Plane ∧ Arithmetic.SmoothCurve.PlaneGenus`. Under `PlaneGenus`,
`CurveHeights.Plane` is equivalent to `EffectiveMordell.JointStatement`
(`effectiveMordell_plane_iff_jointStatement`). For each bivariate polynomial
$G \in \overline{\mathbb{Q}}[X_0, X_1]$, `PlaneGenus` (`PlaneGenusAt G`) asserts the equivalence

$$\operatorname{HasLargeHeight}(G) \iff \operatorname{HasModel}(G)$$

between two distinct formulations of having geometric genus at least $2$:

- **Valuative Riemann–Roch genus (`PlaneModel.HasLargeHeight G`)**: $G$ is irreducible and admits
  a function-field realization $K/\overline{\mathbb{Q}}$ ($x, y \in K$, $x$ transcendental over
  $\overline{\mathbb{Q}}$, $\overline{\mathbb{Q}}(x, y) = K$, $G(x, y) = 0$) together with
  $g \ge 2$ satisfying `PlaneModel.Genus K g` over normalized places
  $v : K \to \mathbb{Z}_{\mathrm{mult}} \cup \{0\}$.
- **`Scheme.{0}` Kähler-differential genus (`EffectiveMordell.HasModel G`)**: $G$ is irreducible
  and admits a smooth, proper, geometrically integral curve
  $C : \operatorname{SmoothCurve}(\overline{\mathbb{Q}})$ realizing $G(x, y) = 0$ in
  $C.\mathrm{field} = k(C.X)$ with $C.\mathrm{genus} = \dim_{\overline{\mathbb{Q}}}(C.\mathrm{forms}) \ge 2$,
  where $C.\mathrm{forms} = \bigcap_{p \in C.X} \operatorname{formsOn}_{\overline{\mathbb{Q}}}(\mathcal{O}_{C.X, p}) \subseteq \Omega^1_{C.\mathrm{field}/\overline{\mathbb{Q}}}$.

## Machine-verified theorems (`TruthMines/PlaneGenusValuativeAndSchemeComparison/`)

1. **Ostrowski place classification, valuative Riemann–Roch, and Gauss–Lüroth uniqueness (`ValuativeRiemannRochAndUnicursalPlaneGenus.lean`).**
   - `genus_unique_of_nonempty_place`: whenever $\operatorname{Place}(K)$ is nonempty,
     $\operatorname{Genus}(K, g_1)$ and $\operatorname{Genus}(K, g_2)$ imply $g_1 = g_2$ by
     evaluating equality at a single point divisor of degree $\max(2g_1 - 1, 2g_2 - 1)$.
   - `eq_of_isEquiv_of_surjective_zpow` and `ratFuncPlaceEquiv`: combining value-group rigidity on
     `WithZero (Multiplicative ℤ)` with `RatFunc.valuation_isEquiv_infty_or_adic`
     (`Mathlib.NumberTheory.RatFunc.Ostrowski`) over algebraically closed $\overline{\mathbb{Q}}$
     classifies every place of $\overline{\mathbb{Q}}(T)$ into either `infinitePlace` or a unique
     linear place `finitePlace a` ($a \in \overline{\mathbb{Q}}$), yielding the exact bijection
     $\overline{\mathbb{Q}} \sqcup \{*\} \simeq \operatorname{Place}(\overline{\mathbb{Q}}(T))$.
   - `genus_ratFunc_zero` and `genus_ratFunc_iff`: clearing poles via
     $\Phi_D(T) = \prod_{a \in \overline{\mathbb{Q}}} (T - a)^{D(v_a)}$ identifies $L(D)$
     $\overline{\mathbb{Q}}$-linearly with `Polynomial.degreeLT` of cutoff $\deg D + 1$ whenever
     $\deg D \ge -1$ (and $\{0\}$ when $\deg D < 0$), proving
     $\operatorname{Genus}(\overline{\mathbb{Q}}(T), g) \iff g = 0$ unconditionally.
   - `realization_algEquiv_ratFunc_of_nonconst_ratFunc_point` and
     `not_hasLargeHeight_of_exists_nonconst_ratFunc_point`: if $G$ is irreducible and admits any
     non-constant $(f_0, g_0) \in \overline{\mathbb{Q}}(T)^2$ with $G(f_0, g_0) = 0$, Gauss's
     lemma shows $G$ generates the evaluation kernel of every realization $(K, x, y)$ of $G$,
     embedding $K = \overline{\mathbb{Q}}(x, y)$ as a non-algebraic intermediate field of
     $\overline{\mathbb{Q}}(T)/\overline{\mathbb{Q}}$; Lüroth's theorem (`RatFunc.Luroth.algEquiv`)
     then yields $K \simeq_{\overline{\mathbb{Q}}} \overline{\mathbb{Q}}(T)$, forcing unique
     valuative genus $0$ and refuting $\operatorname{HasLargeHeight}(G)$.

2. **Proper-scheme valuative center theorem and unicursal Kähler vanishing (`ProperCurveValuativeCenterAndUnicursalForms.lean`).**
   - `smoothCurve_exists_center_localRing_le` and `smoothCurve_forms_le_iInf_valuationSubring`:
     for **every** field $F$, every proper curve $C : \operatorname{SmoothCurve}(F)$, and every
     $F$-valuation subring $\mathcal{O} \subseteq C.\mathrm{field}$, applying
     `AlgebraicGeometry.IsProper.eq_valuativeCriterion` to the generic-point stalk square and
     cancelling the monomorphism `C.X.fromSpecStalk p` constructs a scheme center $p \in C.X$ with
     $\operatorname{localRing}(p) \subseteq \mathcal{O}$, proving
     $$C.\mathrm{forms} \le \bigcap_{\substack{\mathcal{O} \subset C.\mathrm{field} \\ F \subseteq \mathcal{O}}} \operatorname{formsOn}_F(\mathcal{O}).$$
   - `smoothCurve_forms_eq_bot_of_algEquiv_ratFunc` and
     `smoothCurve_genus_eq_zero_of_algEquiv_ratFunc`: over **every** field $k$ (arbitrary
     characteristic), if $e : C.\mathrm{field} \simeq_k k(T)$, testing $\omega = r \, d(e^{-1} T) \in C.\mathrm{forms}$
     against all `HeightOneSpectrum k[X]` adic valuation subrings proves $e(r) = P(T) \in k[T]$;
     repeating along the involutive automorphism $T \mapsto T^{-1}$ (`invRatFuncEquiv k`) produces
     $Q(T) \in k[T]$ with $T^{d+2} Q(T) = -\sum_{i=0}^d c_i T^{d-i}$ ($d = \deg P$), forcing the
     constant term $-c_d = 0$, hence $P = 0$, $C.\mathrm{forms} = \perp$, and $C.\mathrm{genus} = 0$.
   - `planeGenusAt_of_exists_nonconst_ratFunc_point`: combines both sides to prove `PlaneGenusAt G`
     unconditionally for every plane curve $G$ admitting a non-constant rational parametrization in
     $\overline{\mathbb{Q}}(T)$.

3. **Unconditional `EffectiveMordell.PlaneGenus` across five infinite plane-curve families (`PlaneGenusRationalCurveFamilies.lean`).**
   - `planeGenusAt_of_degreeOf_Y_le_one` and `planeGenusAt_of_degreeOf_X_le_one`: all $Y$-linear
     and $X$-linear rational-graph curves $A(X) Y + B(X) = 0$ or $A(Y) X + B(Y) = 0$ of arbitrary
     total degree.
   - `planeGenusAt_of_weighted_binomial`: all weighted-binomial and cuspidal curves
     $c_1 Y^p + c_2 X^q$ for arbitrary $c_1, c_2 \in \overline{\mathbb{Q}}$ and arbitrary $p, q \in \mathbb{N}$.
   - `planeGenusAt_of_monoid_at_point`: all degree-$d$ ($d \ge 1$) monoid plane curves possessing a
     point $(x_0, y_0) \in \overline{\mathbb{Q}}^2$ whose Taylor shift $G(x_0 + X_0, y_0 + X_1)$ is
     supported in total degrees $\{d - 1, d\}$, parametrized via homogeneous secant lines
     $u_0 = -G_{d-1}(1, T) / G_d(1, T)$.
   - `planeGenusAt_of_totalDegree_le_two`: **all** plane curves of total degree $\le 2$ over
     $\overline{\mathbb{Q}}$ (constants, lines, reducible quadrics, and smooth plane conics).
   - `planeGenusAt_of_singular_cubic`: **all** singular cubic plane curves ($\deg G \le 3$ with
     $G(x_0, y_0) = \partial_0 G(x_0, y_0) = \partial_1 G(x_0, y_0) = 0$, covering all nodal,
     cuspidal, and reducible cubics).

## Open frontier

- **`AlpogeEffectiveMordellPlaneGenus`**: full `SmoothCurve.PlaneGenus` for arbitrary plane curves
  $G \in \overline{\mathbb{Q}}[X_0, X_1]$ beyond genus-$0$ / rationally parametrized curves — in
  particular, excluding $g \ge 2$ on genus-$1$ smooth plane cubics and constructing a proper
  `Scheme.{0}` desingularization `C : SmoothCurve AlgebraicNumbers` with matching valuative and
  Kähler-differential genus $g \ge 2$ when $\operatorname{HasLargeHeight}(G)$ holds.
- **`AlpogeEffectiveMordellStatement`**: full `EffectiveMordell.Statement`
  (`CurveHeights.Plane ∧ SmoothCurve.PlaneGenus`).
