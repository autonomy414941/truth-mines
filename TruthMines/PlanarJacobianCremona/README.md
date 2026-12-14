# Planar Jacobian Conjecture Exclusions for General Tangent Sweeps under Arbitrary-Depth 2D Cremona Transformations

## Problem Statement and External Literature Attribution

Following Levent Alpöge's July 2026 three-variable characteristic-zero counterexample to the
Jacobian Conjecture constructed from a space-curve tangent sweep, two external works examined
two-dimensional tangent sweeps in connection with the planar Jacobian Conjecture `JC(2)`
(Ott-Heinrich Keller, *Ganze Cremona-Transformationen*, *Monatsh. Math. Phys.* 47 (1939), 299–306):

* **David E. Speyer** (*The geometry and structure of Gallagher's counterexamples to the Jacobian
  conjecture*, July 2026, p. 3,
  `https://sbseminar.wordpress.com/wp-content/uploads/2026/07/jacobiantangentsweep.pdf`) asked
  whether composing a two-dimensional curve tangent sweep with **compositions of monomial maps and
  linear maps** (mirroring the monomial/blow-up pole-clearing steps in the 3D counterexample) can
  produce a two-variable polynomial counterexample to the Jacobian Conjecture.
* **Shuhong Gao** (*Counterexamples to the Jacobian conjecture in dimensions greater than two*,
  `arXiv:2608.00222v2`, November 4, 2026, §3.1, `https://arxiv.org/abs/2608.00222`) derived a
  normal form for planar tangent sweeps and analyzed their elimination polynomials (including
  Lemma 3.1 under the special differential relation $2 q' = w p'$).

### Scope of Our Two-Sided Cremona Formulation and Why It Goes Beyond Classical Finite Ramification

Every invertible monomial transformation $(x, y) \mapsto (x^a y^b, x^c y^d)$ ($ad - bc = \pm 1$)
and every affine/linear transformation in $\mathrm{GL}_2(K) \ltimes K^2$ is a birational
automorphism of $\mathbb{P}^2_K$, i.e., an element of the planar Cremona group
$\mathrm{Cr}_2(K) = \mathrm{Aut}_{\text{Alg}_K}(K(x, y))$. To avoid restricting either the curve
family (no $2 q' = w p'$ or smoothness assumption) or the depth/generators of the monomial and
linear steps, we formulate and study the full **two-sided arbitrary-depth Cremona composition
problem**:

For **any** non-collinear polynomial plane curve $w \mapsto (p(w), q(w))$ over a characteristic-zero
field $K$ ($p'(w) q''(w) \neq q'(w) p''(w)$) and **any** nonzero tangent-parallel velocity
$(u(w), v(w))$ ($p'(w) v(w) = q'(w) u(w)$, $u \neq 0$, including Speyer's canonical velocity
$(u, v) = (p', q')$ where $T(\gamma, w) = (p(w) + \gamma p'(w), q(w) + \gamma q'(w))$), can a
two-sided composition

$$F = \Psi \circ T \circ \Phi : \mathbb{A}^2_K \dashrightarrow \mathbb{A}^2_K \qquad (\Phi, \Psi \in \mathrm{Cr}_2(K))$$

clear all poles to yield a planar Keller pair $F = (F_1, F_2) \in K[x, y]^2$ with
$[F_1, F_2] = \kappa \in K^\times$?

Unlike polynomial automorphism compositions ($\Phi, \Psi \in \mathrm{Aut}(\mathbb{A}^2_K)$) where
$\det DT = \gamma (u v' - v u')(w)$ forces a visible height-1 ramification curve on
$\mathbb{A}^2_K$, genuine birational maps $\Phi, \Psi \in \mathrm{Cr}_2(K) \setminus
\mathrm{Aut}(\mathbb{A}^2_K)$ escape naive height-1 finite-ramification arguments in four ways:
1. **Point blow-ups (Case B1, $\nu_\varphi(x) \ge 0, \nu_\varphi(y) \ge 0$ with height-2 center,
   witnessed by `originBlowupCremona`)** contract the entire ramification locus $\gamma = 0$ to a
   single point $(x_0, y_0) \in \mathbb{A}^2_{\overline{K}}$, erasing the height-1 divisor on
   $\mathbb{A}^2$.
2. **Infinite centers (Case B2, $\min(\nu_\varphi(x), \nu_\varphi(y)) < 0$, witnessed by
   `infiniteCenterCremona`, `positiveDiscrepancyB2Cremona`, and
   `nonMonomialDeJonquieresB2Cremona`)** send $\gamma = 0$ entirely to infinity so $\gamma = 0$ has
   no center on $\mathbb{A}^2_K$ at all.
3. **Singular curves where $\gcd(u, v) \neq 1$** (such as the cuspidal cubic $(w^2, w^3)$ where
   $p'(0) = q'(0) = 0$) allow $W = \varphi(w) \in K[x, y]$ while $\Gamma = \varphi(\gamma) = A / B$
   could a priori retain non-constant denominator factors dividing $(u(W), v(W))$, preventing direct
   integral-closure reduction to $\Gamma \in K[x, y]$ without prime-power Jacobian peeling.
4. **Simultaneous double-infinity cancellation ($\Phi, \Psi \notin \mathrm{Aut}(\mathbb{A}^2_K)$ on
   curves of degree $\ge 3$)**, where $\Phi$ sends $\gamma = 0$ (and/or ruling fibers $w = \alpha_j$)
   to infinity with positive canonical discrepancy (e.g., $(x, y) \mapsto (1/x, x^3 y)$ with
   $\nu_\varphi(x) + \nu_\varphi(y) = +2 > 0$) while a non-automorphism $\Psi \in \mathrm{Cr}_2(K)$
   could attempt to cancel poles against the sweep pullback.

## Main Results

All theorems are proved over **any** characteristic-zero field `K` (`[Field K] [CharZero K]`,
without requiring algebraic closure) across 6 modules (10,679 lines of Lean 4) with `0` `sorry`,
`0` custom `axiom`, and `0` `native_decide`:

1. **Double-Infinity Exclusions for Fibered, Invertible Laurent Monomial (`GL₂(ℤ)`), and
   Ruling-Preserving de Jonquières (`Jonq_w(K)`) Pre-Cremona Maps (with Arbitrary
   $\Theta \in \mathrm{Aut}(\mathbb{A}^2_K)$) $\times$ Arbitrary-Depth Post-Cremona
   ($\Psi \in \mathrm{Cr}_2(K)$) Across All Curves of All Degrees**
   (`not_isPlanarKellerPair_of_fiberedWithAut_arbitrary_twoSided_cremona`,
   `not_isPlanarKellerPair_of_fibered_arbitrary_twoSided_cremona`,
   `not_isPlanarKellerPair_of_laurentMonomialWithAut_arbitrary_postCremona`,
   `not_isPlanarKellerPair_of_laurentMonomial_arbitrary_postCremona`,
   `speyer_canonical_laurentMonomial_arbitrary_postCremona_exclusion`,
   `not_isPlanarKellerPair_of_deJonquieresWithAut_arbitrary_postCremona`,
   `not_isPlanarKellerPair_of_deJonquieres_arbitrary_postCremona` in
   `DoubleInfinityExclusion.lean`):
   For **every** non-collinear polynomial curve $(p, q)$ of **any** degree (including all degree
   $\ge 3$ smooth and singular curves), **every** nonzero tangent-parallel velocity $(u, v)$,
   **every** polynomial automorphism $\Theta \in \mathrm{Aut}(\mathbb{A}^2_K)$, and **every**
   arbitrary-depth post-Cremona transformation $\Psi \in \mathrm{Cr}_2(K)$, the two-sided
   composition is **never** a planar Keller pair whenever the pre-Cremona map $\Phi$ is:
   - **any fibered / ruling-supported Cremona map** whose inverse $(A_x / D, A_y / D)$ has common
     denominator $D = \gamma^N f(w)$ ($f \neq 0$) and cleared Jacobian numerator
     $\mathrm{numJac}(D, A_x, A_y) = \gamma^k g(w)$ ($g \neq 0$);
   - **any invertible Laurent monomial Cremona map in $\mathrm{GL}_2(\mathbb{Z}) \subset
     \mathrm{Cr}_2(K)$**, $(x, y) \mapsto (x^a y^b, x^c y^d)$ ($ad - bc = \pm 1$), **including all
     positive-discrepancy infinite-center Case B2 monomial blow-ups** (witnessed by
     `positiveDiscrepancyB2Cremona_caseB2_witness`: $(x, y) \mapsto (1/x, x^3 y)$ with
     $\nu_\varphi(x) = -1 < 0$, $\nu_\varphi(y) = 3$, $\nu_\varphi(x) + \nu_\varphi(y) = +2 > 0$);
   - **any ruling-preserving de Jonquières Cremona map in $\mathrm{Jonq}_w(K) \subset
     \mathrm{Cr}_2(K)$** whose inverse sends
     $(x, y) \mapsto ((a(w)\gamma + b(w))/(c(w)\gamma + d(w)),\, r_1(w)/r_2(w))$
     ($ad - bc \neq 0$, $r_1 r_2' - r_1' r_2 \neq 0$), covering both finite-center ($d \neq 0$) and
     genuinely non-monomial infinite-center ($d = 0$) de Jonquières maps (witnessed by
     `nonMonomialDeJonquieresB2Cremona_witness`: $(\gamma, w) \mapsto ((w^2 \gamma + 1)/\gamma, w)$
     with $\nu_\varphi(x) = -1 < 0$, $\nu_\varphi(y) = 0$).

   *Proof mechanism*: canonical base-change `baseChangeCremona` extends any $\varphi, \Psi \in
   \mathrm{Cr}_2(K)$ to $L = \overline{K}$; passing to the primitive tangent sweep $(u_0, v_0)$
   (which surjects onto $\mathbb{A}^2_L$ by Bézout's identity and preserves coprimality via
   `isRelPrime_aeval_primitive_sweep`), every irreducible $Q_0 \in L[U, V]$ whose primitive-sweep
   pullback divides $\gamma^k g(w)$ must vanish on a ruling fiber or on $\gamma = 0$, forcing
   $\deg Q_0 \le 2$ (`eq_C_mul_gamma_sq_of_irreducible_aeval_dvd`, pulling back to $c \gamma^2$ on
   parabolas); under any hypothetical Keller pair, Wang's quadratic radical closure
   (`sq_mem_kellerSubfield_imp_mem`) forces $\gamma d(w) \in K(T_1, T_2)$, contradicting
   $\nu_\gamma(\gamma d(w)) = 1 \notin 2\mathbb{Z}$ (`isUnit_of_aeval_primitive_dvd_under_keller`).
   Hence $\Psi \in \mathrm{Aut}(\mathbb{A}^2_L)$, reducing directly to Result 2!

2. **Unconditional Arbitrary-Depth Pre-Cremona (Including 100% of Infinite-Center Case B2) $\times$
   Arbitrary-Depth Post-Automorphism Exclusion for All Curves of All Degrees**
   (`not_isPlanarKellerPair_of_rational_sweep`,
   `not_isPlanarKellerPair_of_arbitrary_preCremona_postAutomorphism`,
   `speyer_canonical_arbitrary_preCremona_postAutomorphism_exclusion` in
   `InfiniteCenterExclusion.lean`):
   For **every** non-collinear polynomial curve $(p, q)$ of **any** degree (smooth or singular,
   with no $2 q' = w p'$ condition), **every** nonzero tangent-parallel velocity $(u, v)$,
   **every** arbitrary-depth $\Phi \in \mathrm{Cr}_2(K)$ (**with zero center or fiberedness
   assumption — completely eliminating infinite-center Case B2!** — and in fact any rational
   substitution $(\Gamma, W) \in K(x, y)^2$), and **every** arbitrary-depth polynomial automorphism
   $\Psi \in \mathrm{Aut}(\mathbb{A}^2_K)$, $(F_1, F_2)$ is **never** a planar Keller pair.

3. **Direct Two-Sided Arbitrary-Depth Cremona Exclusion ($\Phi, \Psi \in \mathrm{Cr}_2(K)$, Zero
   Center or Fiberedness Assumption) for All Non-Collinear Conic / Quadratic Curves
   ($\deg p \le 2, \deg q \le 2$)**
   (`not_isPlanarKellerPair_of_conic_arbitrary_twoSided_cremona`,
   `speyer_conic_arbitrary_twoSided_cremona_exclusion` in `InfiniteCenterExclusion.lean`):
   For **every** non-collinear polynomial curve $(p, q)$ with $\deg p \le 2$ and $\deg q \le 2$ and
   **every** pair of arbitrary-depth Cremona transformations $\Phi, \Psi \in \mathrm{Cr}_2(K)$
   (**including simultaneous infinite-center Case B2 $\Phi \notin \mathrm{Aut}$ and
   $\Psi \notin \mathrm{Aut}$!**), $F = \Psi \circ T_{p, q} \circ \Phi$ is **never** a planar Keller
   pair.
   *(Note on fiber degree vs. $\deg p = 1$)*: When $\deg p \le 2$ and $\deg q \le 2$, the $w^3$
   terms in $q' p - p' q$ cancel identically (`natDegree_canonical_wronskian_poly_le_two`), forcing
   $[K(x, y) : K(F_1, F_2)] \le 2$ and contradicting $[K(x, y) : K(F_1, F_2)] \ge 3$. By contrast,
   higher-degree rectifiable curves with $\deg p = 1$ and $\deg q \ge 3$ — such as
   $(p, q) = (w, w^3)$, where $q' p - p' q = 2 w^3$ gives generic fiber degree $3$ — are **not**
   quadratic extensions; they are covered by Results 1, 2, and 4.

4. **Unified Finite-Center Arbitrary-Depth Pre-Cremona $\times$ Arbitrary-Depth Post-Cremona
   Exclusion for All Curves of All Degrees**
   (`not_isPlanarKellerPair_of_finiteCenter_arbitrary_twoSided_cremona` in
   `InfiniteCenterExclusion.lean`; `not_isPlanarKellerPair_of_finiteCenter_cremona`,
   `not_isPlanarKellerPair_of_preAutomorphism_arbitrary_postCremona` in
   `ArbitraryCremonaExclusion.lean`):
   For **every** non-collinear polynomial curve $(p, q)$ of **any** degree, **every** finite-center
   $\Phi \in \mathrm{Cr}_2(K)$ ($\nu_\varphi(x) \ge 0$ and $\nu_\varphi(y) \ge 0$, covering all
   $\Phi \in \mathrm{Aut}(\mathbb{A}^2_K)$, all height-1 curve centers Case A, and all height-2
   point blow-ups Case B1), and **every** arbitrary-depth $\Psi \in \mathrm{Cr}_2(K)$ (or rational
   post-composition), $(F_1, F_2)$ is **never** a planar Keller pair.

5. **Unconditional Finite Two-Sided Cremona Degree Sandwich, Cleared Rational Chain Rule, Base
   Change, and Foundational Planar Jacobian Theorems**
   (`KellerFullness.lean`, `WangQuadratic.lean`, `TangentSweepValuation.lean`,
   `ArbitraryCremonaExclusion.lean`, `InfiniteCenterExclusion.lean`,
   `DoubleInfinityExclusion.lean`):
   - **Finite Two-Sided Cremona Degree Sandwich** (`arbitrary_twoSided_cremona_exact_finrank_bounds`:
     $3 \le [K(x, y) : K(F_1, F_2)] \le \deg(v p - u q)$ across all $\Phi, \Psi \in \mathrm{Cr}_2(K)$)
     and **Subalgebra Rigidity** ($\varphi(K(T_1, T_2)) \cap K[x, y] = K[F_1, F_2]$).
   - **Canonical Base-Change of 2D Cremona Maps** (`baseChangeCremona`: $\mathrm{Cr}_2(K) \to
     \mathrm{Cr}_2(L)$ for any field embedding $K \hookrightarrow L$) and **Cleared-Denominator
     Rational Jacobian Chain Rule** (`cleared_jacobianBracket_aeval_div`).
   - **Planar Keller Algebraic Fullness & Keller's 1939 Birational Theorem**
     (`planar_keller_algebraic_fullness`, `keller_birational_theorem_1939` — Keller, *Monatsh. Math.
     Phys.* 47 (1939), 299–306) and **Wang's 1980 Quadratic Planar Jacobian Theorem**
     (`wang_quadratic_jacobian_theorem_1980`: $[K(x, y) : K(F_1, F_2)] \neq 2$ — Stuart S.-S. Wang,
     *J. Algebra* 65 (1980), 453–494; cf. Bass, Connell, and Wright, *Bull. Amer. Math. Soc. (N.S.)*
     7 (1982), 287–330).
   - **Universal Even Ramification Valuation Theorem** (`even_gammaValuation_of_mem_sweepSubfield`:
     $\nu_\gamma(K(T_1, T_2)^\times) \subseteq 2\mathbb{Z}$ while $\nu_\gamma(\gamma) = 1$).
   - **Explicit Non-Vacuity Witnesses**: `wronskian_parabola_ne_zero`,
     `wronskian_cuspidal_cubic_ne_zero`, `originBlowupCremona_finiteCenter_witness` (Case B1 point
     blow-up), `infiniteCenterCremona_caseB2_witness` (Case B2 with $\nu_\varphi(y) = -1 < 0$),
     `positiveDiscrepancyB2Cremona_caseB2_witness` (positive-discrepancy Case B2 Laurent monomial
     blow-up with $\nu_\varphi(x) = -1 < 0, \nu_\varphi(y) = 3, \nu_\varphi(x) + \nu_\varphi(y) =
     +2 > 0$), and `nonMonomialDeJonquieresB2Cremona_witness` (non-monomial Case B2 de Jonquières
     map $(\gamma, w) \mapsto ((w^2 \gamma + 1)/\gamma, w)$).

## Remaining Open Frontier

The sole remaining open subcase of two-sided $F = \Psi \circ T \circ \Phi$
($\Phi, \Psi \in \mathrm{Cr}_2(K)$) is when **all four** of the following hold simultaneously:
1. $\deg(v p - u q) \ge 3$ (curves of degree $\ge 3$, such as $(w, w^3)$ or $(w^2, w^3)$),
2. $\Phi \in \mathrm{Cr}_2(K) \setminus \mathrm{Aut}(\mathbb{A}^2_K)$ has **infinite center
   (Case B2: $\min(\nu_\varphi(x), \nu_\varphi(y)) < 0$)**,
3. $\Phi$ is **non-fibered modulo $\mathrm{Aut}(\mathbb{A}^2_K)$** — i.e., outside
   $\mathrm{GL}_2(\mathbb{Z}) \circ \mathrm{Aut}(\mathbb{A}^2_K)$ and
   $\mathrm{Jonq}_w(K) \circ \mathrm{Aut}(\mathbb{A}^2_K)$, so that its inverse
   $(x_0, y_0) = (A_x / D, A_y / D)$ has pole divisor $D$ or cleared Jacobian numerator
   $\mathrm{numJac}(D, A_x, A_y)$ containing irreducible factors transverse to $\{\gamma = 0\}$ and
   the $w$-ruling (for instance, multi-stage alternating non-ruling Cremona words such as
   $(\gamma / T_1(\gamma, w),\, w T_1(\gamma, w) / \gamma)$), and
4. $\Psi \in \mathrm{Cr}_2(K) \setminus \mathrm{Aut}(\mathbb{A}^2_K)$ is simultaneously a
   **non-automorphism** birational map whose denominator divisors cancel against those transverse
   non-fibered components.

## Module Architecture

* `KellerFullness.lean` — Algebraic independence, preservation of coprimality via
  `AlgebraicClosure K`, squarefreeness of irreducible pullbacks (`squarefree_aeval_of_irreducible`),
  `planar_keller_algebraic_fullness`, and `keller_birational_theorem_1939`.
* `WangQuadratic.lean` — Quadratic radical closure (`sq_mem_kellerSubfield_imp_mem`),
  `wang_quadratic_jacobian_theorem_1980`, and `keller_automorphism_of_finrank_le_two`.
* `TangentSweepValuation.lean` — Equivalence between Wronskian non-vanishing and geometric
  non-collinearity (`wronskian_ne_zero_iff_not_collinear`), exact order-2 $\gamma$-adic contact of
  the minimal curve relation (`natTrailingDegree_sweep_curve_relation`), and
  `even_gammaValuation_of_mem_sweepSubfield`.
* `ArbitraryCremonaExclusion.lean` — Valuation subring $\mathcal{O}_\gamma$ and residue map
  $\mathrm{res}_\gamma : \mathcal{O}_\gamma \to K(w)$, inductive formal Taylor lifting modulo
  $(x - x_0, y - y_0)^m$, unified finite-center and pre-automorphism exclusions, and Case B1
  blow-up witnesses.
* `InfiniteCenterExclusion.lean` — Strict degree dominance, unconditional finite extension degree
  sandwich $3 \le [K(x, y) : K(F_1, F_2)] \le \deg(v p - u q)$, canonical `sweepFieldEmbedding` and
  exact two-sided Cremona subfield equality $K(F_1, F_2) = \varphi(K(T_1, T_2))$, unconditional
  two-sided conic exclusion, unconditional arbitrary-depth pre-Cremona (including Case B2) $\times$
  post-automorphism exclusion via prime-power Wronskian Jacobian peeling, and Case B2 non-vacuity
  witness `infiniteCenterCremona_caseB2_witness`.
* `DoubleInfinityExclusion.lean` — Cleared-denominator rational Jacobian chain rule
  (`cleared_jacobianBracket_aeval_div`), canonical Cremona base change (`baseChangeCremona`),
  primitive tangent-sweep surjectivity and coprimality preservation
  (`primitive_sweep_surjective`, `isRelPrime_aeval_primitive_sweep`), ruling-supported divisor
  classification via Wang's quadratic closure (`eq_C_mul_gamma_sq_of_irreducible_aeval_dvd`,
  `isUnit_of_aeval_primitive_dvd_under_keller`), unconditional exclusions for fibered, invertible
  Laurent monomial (`GL₂(ℤ)`), and ruling-preserving de Jonquières (`Jonq_w(K)`) pre-Cremona maps
  (with arbitrary $\Theta \in \mathrm{Aut}(\mathbb{A}^2_K)$) composed with arbitrary-depth
  $\Psi \in \mathrm{Cr}_2(K)$, and non-vacuity witnesses `positiveDiscrepancyB2Cremona_caseB2_witness`
  and `nonMonomialDeJonquieresB2Cremona_witness`.
