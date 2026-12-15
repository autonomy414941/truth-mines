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
without requiring algebraic closure) across 37 modules (44,901 lines of Lean 4) with `0` `sorry`,
`0` custom `axiom`, and `0` `native_decide`:

0. **All-Depth Structural Foundations: Universal Projective Contraction (`Step A`), Unconditional
   Unit-`numJac` Exclusion (`deg(numJac) = 0`), All-Depth Branch-Curve Contraction (`Step B1`),
   All-Depth Squarefree-Jacobian & Disjoint-Center Polynomial-Inverse Exclusions, Elementary UFD
   Two-Value Picard Lemma, and Scylla–Charybdis Squared-Factor Obstruction**
   (`dvd_numJac_of_sq_dvd_denom`, `squarefree_denom_of_isUnit_numJac`, `numJac_mul_common`,
   `twoSided_cremona_algClosed_transfer`,
   `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_isUnit_numJac`,
   `cremona_finite_contraction_of_irreducible_dvd_numJac`,
   `cremona_projective_contraction_of_irreducible_dvd_numJac`
   in `CremonaContractedFactor.lean`;
   `not_common_dvd_cremona_inverse_pullback_of_isPlanarKellerPair`,
   `allDepth_Qgamma_prime_contracts_to_branchCurve`,
   `isRelPrime_mvPoly_map_of_isRelPrime`,
   `squarefree_mvPoly_map_of_squarefree_charZero`,
   `not_isPlanarKellerPair_of_allDepth_polyInverse_disjoint_branchCurve`,
   `not_isPlanarKellerPair_of_allDepth_polyInverse_squarefree_jacobian`,
   `crossFibrationThreeStagePolyInverseCremona_witness`,
   `not_isPlanarKellerPair_of_arbitrary_preCremona_crossFibrationThreeStagePost`
   in `AllDepthPolyInverseAndBranchContraction.lean`;
   `eq_C_pair_of_two_unit_linear_combinations`,
   `eq_algebraMap_of_two_unit_linear_combinations_frac`,
   `eq_algebraMap_of_omits_two_values_frac`,
   `isUnit_linear_comb_of_sq_dvd_squarefree_mul_pow`,
   `not_isPlanarKellerPair_of_two_squarefree_pullback_sq_dvd`,
   `titanThreeStageAdversarialCremona_witness`,
   `not_isPlanarKellerPair_of_arbitrary_preCremona_titanThreeStagePost`
   in `AlgebraicPicardObstruction.lean`):
   - **Automatic Squarefreeness & All-Depth Unit-`numJac` Exclusion (`deg(numJac) = 0` Base Case)**:
     Over any commutative ring $R$, $h^2 \mid M \implies h \mid \mathrm{numJac}(M, R_1, R_2)$
     (with no coprimality assumption on $(M, R_1, R_2)$), so $\mathrm{IsUnit}(\mathrm{numJac}(M, R_1, R_2))$
     automatically forces $\mathrm{Squarefree}(M)$ and excludes **100% of arbitrary-depth
     $\Psi \in \mathrm{Cr}_2(K)$ with unit inverse-Jacobian numerator** against **100% of
     $\Phi \in \mathrm{Cr}_2(K)$**.
   - **Universal Projective & Branch-Curve Contraction (`Step A` & `Step B1`)**: For **every**
     $\Psi \in \mathrm{Cr}_2(L)$ ($L = \overline{K}$) of **arbitrary stage depth** with reduced
     inverse $(R_1 / M, R_2 / M)$, every irreducible $f \mid \mathrm{numJac}(M, R_1, R_2)$ is
     contracted by $[M : R_1 : R_2]$ to a constant point $[c_0 : c_1 : c_2] \in \mathbb{P}^2(L)$
     (`cremona_projective_contraction_of_irreducible_dvd_numJac`), and every irreducible factor
     $\pi \mid Q_\gamma$ with $\pi \nmid G_0$ satisfies $\pi \nmid M(F_1, F_2)$, divides $f(F_1, F_2)$
     for an irreducible $f \mid \mathrm{numJac}(M, R_1, R_2)$ ($f \nmid M$) contracting to a finite
     branch-curve point $(p(w_0), q(w_0)) \in \mathcal{K}(L)$, and divides $W_1 - w_0 G_0$
     (`allDepth_Qgamma_prime_contracts_to_branchCurve`).
   - **All-Depth Polynomial-Inverse Exclusions (`M = 1`, Arbitrary Stage Depth)**: Unconditionally
     excludes **100% of arbitrary-depth polynomial-inverse post-Cremona maps**
     $\Psi^{-1}(u_1, u_2) = (R_1, R_2)$ (with **no** de Jonquières or fibration hypothesis) against
     **100% of $\Phi \in \mathrm{Cr}_2(K)$** whenever either no contracted curve of $\Psi^{-1}$
     lands on $\mathcal{K}(\overline{K})$ or $\mathrm{Squarefree}([R_1, R_2])$ — illustrated by an
     explicit cross-fibration 3-stage `monomial ∘ translation ∘ monomial` witness
     `crossFibrationThreeStagePolyInverseCremona` ($[R_1, R_2] = u_1(u_1 u_2 + 1)$, mixed-degree
     non-pencil Jacobian strictly outside every depth-1 de Jonquières double coset).
   - **Elementary UFD Two-Value Picard & Scylla–Charybdis Squared-Factor Obstruction (Zero Geometric
     Axioms)**: Formalizes the affine-plane regular-unit / two-value algebraic Picard lemma directly
     in `FractionRing (MvPolynomial (Fin 2) K)` and proves that two non-proportional squared linear
     factors $(a_1 P + b_1 Q)^2 \mid H_1(F_1, F_2) Q^{k_1}$ and
     $(a_2 P + b_2 Q)^2 \mid H_2(F_1, F_2) Q^{k_2}$ against squarefree $H_1, H_2 \in K[u_1, u_2]$
     for a non-constant lowest-terms $z = P / Q \in K(x, y)$ are impossible for any planar Keller
     pair — unconditionally eliminating the 3-stage `monomial ∘ polyAut ∘ monomial` adversarial map
     `titanThreeStageAdversarialCremona` ($M = u_1^9$, $\deg \mathrm{numJac} = 28$, genus-$0$
     contracted curve $H_1 = u_1^4 + 3 u_1 u_2^2 - 6 u_2^3 = 0$, and 1-place-at-infinity weighted
     $(3, 4)$ binomial $u_1^4 - 6 u_2^3$ on both odd discriminant factors $H_1$ and
     $H_2 = 9 H_1 - u_1^3$).
   - **All-Depth Zero-`numJac` & Zero-`M` General-Curve Divisibility Exclusions**
     (`not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_cusp` in
     `AllDepthZeroNumJacCuspExclusion.lean`;
     `q_w_pow_deg_p_dvd_M_aeval`, `sub_C_mul_pow_contact_dvd_tangentLine_aeval`,
     `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_generalCurve_infinity_and_point`,
     `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_cusp_sharp`,
     `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_generalCurve_twoPoints`,
     `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_generalCurve_twoPoints_squarefree`,
     `arbitraryPoleOrderShearCremona_witness`,
     `not_isPlanarKellerPair_of_arbitrary_preCremona_arbitraryPoleOrderShearPost_quintic` in
     `AllDepthGeneralCurveDivisibility.lean`):
     * **Universal Infinity Pole Law**: For **any** non-collinear polynomial curve $(p(w), q(w))$
       with $1 \le \deg p < \deg q$ and **any** arbitrary-depth $(\Phi, \Psi) \in \mathrm{Cr}_2(L) \times
       \mathrm{Cr}_2(L)$ with inverse $(R_1/M, R_2/M)$, any planar Keller pair satisfies
       $q_w^{\deg p} \mid M(F_1, F_2)$.
     * **Universal Finite Contact-Order Law**: For **any** point $c \in L$ and tangent line
       $L_c(Y_1, Y_2) = \alpha(Y_2 - q(c)) - \beta(Y_1 - p(c))$ with contact excess $m_q - m_p \ge 1$,
       any planar Keller pair satisfies $(p_w - c q_w)^{m_q - m_p} \mid L_c(R_1, R_2, M)(F_1, F_2)$.
     * **Zero-`M`, Zero-`numJac` Two-Inflection All-Depth Exclusion**: Excludes 100% of
       $(\Phi, \Psi) \in \mathrm{Cr}_2(L) \times \mathrm{Cr}_2(L)$ whenever two distinct points
       $c_1 \neq c_2$ have contact excesses $k_1, k_2 \ge 1$ and no irreducible $P^{k_i} \mid L_{c_i}$
       (in particular, `Squarefree L_{c_1}` and `Squarefree L_{c_2}` for $k_1, k_2 \ge 2$), with
       **zero** hypotheses on $M$, $\mathrm{numJac}(M, R_1, R_2)$, or $\mathrm{IsRelPrime}(M, R_1)$ —
       witnessed on the generic degree-$5$ two-inflection curve $(w, 3 w^5 - 10 w^3)$ (strictly
       beyond Orevkov $d = 3$ and Domrina $d = 4$) against the arbitrary-pole-order multi-stage
       Cremona family `arbitraryPoleOrderShearCremona K k` ($M = (u_1 + u_2^2)^k$, $M \mid R_1$,
       all $k \ge 1$).
   - **Tangent-Pencil `numJac` Multiplicity Upgrade & Non-Concurrent Inflection Pigeonhole
     Exclusions** (`numJac_linear_comb_three`, `dvd_all_three_of_dvd_three_indep_linear_comb`,
     `pow_pred_dvd_numJac_of_pow_dvd_linear_comb`, `pow_add_pred_dvd_numJac_right`,
     `cremona_pow_dvd_numJac_and_contraction_of_pow_dvd_linear_comb`,
     `not_pow_dvd_mvPoly_map_of_not_pow_dvd_charZero`,
     `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_twoPoints_bounded_numJac`,
     `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_infinity_and_point_bounded_numJac`,
     `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_nonconcurrent_inflectionTangents`,
     `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_fourInflections_primePower_numJac`,
     `inflectionTangentPoleCremona_witness`,
     `not_isPlanarKellerPair_of_arbitrary_preCremona_sextic_primePower_numJac`,
     `not_isPlanarKellerPair_of_arbitrary_preCremona_inflectionTangentPolePost_sextic` in
     `AllDepthTangentPencilMultiplicity.lean`):
     * **`3 × 3` Wronskian-Jacobian Linear Invariance & Full `P^k ∣ numJac` Upgrade**: Proves
       $\mathrm{numJac}((M, R_1, R_2) A) = \det(A) \cdot \mathrm{numJac}(M, R_1, R_2)$ over any
       commutative ring, upgrades $P^k \mid (a_0 M + a_1 R_1 + a_2 R_2)$ ($k \ge 2$) for any
       primitive $\Psi \in \mathrm{Cr}_2(\overline{K})$ to **full $P^k \mid \mathrm{numJac}(M, R_1, R_2)$**
       with projective center-line incidence $a_0 c_0 + a_1 c_1 + a_2 c_2 = 0$, and establishes
       base-field `[Field K] [CharZero K]` bounded-`numJac` exclusions assuming only
       $\neg (P^{\min(k_1, k_2)} \mid \mathrm{numJac}(M, R_1, R_2))$ (zero hypothesis on $M$ or $L_c$).
     * **Position-, Multiplicity-, and Pole-Order-Independent All-Depth Pigeonhole Exclusion
       ($N \ge 2 s + 2$ Non-Concurrent Inflection Tangents)**: Over any `[Field L] [CharZero L]`
       (no `IsAlgClosed` needed), if $(p(w), q(w))$ has $N$ points of contact excess $\ge 2$ with
       pairwise non-concurrent projective tangent lines, then **100%** of $(\Phi, \Psi) \in
       \mathrm{Cr}_2(L) \times \mathrm{Cr}_2(L)$ whose primitive inverse has $\mathrm{numJac}(M, R_1, R_2)$
       supported on $\le s$ prime factors ($2 s + 2 \le N$) are unconditionally excluded —
       regardless of pole orders, `numJac` exponents, or where the contracted curves land in
       $\mathbb{P}^2$. Illustrated on the generic degree-$6$ four-inflection curve
       $(w, 2 w^6 - 18 w^5 + 55 w^4 - 60 w^3)$ (excluding **all** prime-power-`numJac` Cremona maps
       at once, including the reduced multiple-pole inflection-hitting family
       `inflectionTangentPoleCremona K k` with $\mathrm{IsRelPrime}(M, R_1)$,
       $M = (u_1 + u_2^2)^k$, $L_0 = (u_1 + u_2^2)^{k+1}$, and $\mathrm{numJac} = -(u_1 + u_2^2)^{2k}$).
   - **Intrinsic Wronskian Inflection-Factor All-Depth Two-Sided Cremona Exclusion (Zero Rational
     Inflection Points, Arbitrary Number $s$ of `numJac` Prime Factors, Multiple Poles Allowed)**
     (`immersed_wronskian_pow_dvd_tangent_taylor`,
     `exists_two_distinct_roots_algClosed_of_not_eq_C_mul_sub_pow`,
     `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_intrinsic_wronskian_factor`,
     `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_graphCurve_intrinsic`,
     `not_isPlanarKellerPair_of_arbitrary_preCremona_doubleInflectionSextic_noCubeNumJac`,
     `twoFactorDoublePoleCremona_witness`,
     `not_isPlanarKellerPair_of_arbitrary_preCremona_twoFactorDoublePolePost_doubleInflectionSextic`
     in `AllDepthIntrinsicInflectionExclusion.lean`):
     * **Automatic Immersed Wronskian-to-Tangent Contact Extraction**: Proves that $p'(c) \neq 0$
       and $(X - C c)^r \mid (p' q'' - q' p'')$ automatically yield exact order $1$ on $p - p(c)$
       and order $\ge r + 2$ (contact excess $r + 1$) on $p'(c)(q - q(c)) - q'(c)(p - p(c))$ with
       **zero** manual Taylor expansion.
     * **Intrinsic Base-Field `[Field K] [CharZero K]` All-Depth Exclusion**: Whenever a
       non-constant $g \in K[X]$ not of single-root power form $c_0(X - c)^d$ satisfies
       $\mathrm{IsRelPrime}(p', g)$ and $g^r \mid (p' q'' - q' p'')$ ($r \ge 1$), excludes **100%**
       of primitive $(\Phi, \Psi) \in \mathrm{Cr}_2(K) \times \mathrm{Cr}_2(K)$ with
       $\forall P \in K[u_1, u_2],\, \mathrm{Irreducible}(P) \implies \neg (P^{r+1} \mid
       \mathrm{numJac}(M, R_1, R_2))$ — requiring **zero** $K$-rational inflection points, allowing
       an **arbitrary** number $s$ of distinct irreducible factors in `numJac`, and allowing
       multiple poles ($\neg \mathrm{Squarefree}(M)$) whenever $r \ge 2$. Illustrated on the
       zero-real-inflection sextic $(w, w^6 + 5 w^4 + 15 w^2)$ ($q'' = 30(w^2 + 1)^2$, $r = 2$)
       against the 3-stage two-factor double-pole map `twoFactorDoublePoleCremona K`
       ($M = (u_1 + 1)^2 u_2$, $\mathrm{numJac} = u_2 (u_1 + 1)^2$, $s = 2$,
       $\neg \mathrm{Squarefree}(M)$, $\neg \mathrm{Squarefree}(\mathrm{numJac})$).
   - **Plücker Dual Inflection Defect Barrier & All-`s`, All-Multiplicity Irrational-Inflection
     Binomial Exclusions**
     (`immersed_wronskian_pow_dvd_tangentLine_aeval`,
     `pluckerDualPoly_ne_zero`,
     `pluckerDualPoly_natDegree_le`,
     `pow_succ_dvd_pluckerDualPoly_of_eval_zero`,
     `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_plucker_defect_algClosed`,
     `exists_primeSupport_finset_card_le_totalDegree`,
     `irreducible_X_zero_add_aeval_X_one`,
     `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_immersed_squarefree_wronskian`,
     `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_graphCurve_deg_ge_seven`
     in `AllDepthPluckerInflectionBarrier.lean`;
     `binomialInflectionQ_second_deriv_separable`,
     `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_binomialCurve_allS`,
     `twoFactorArbitraryExponentCremona_witness`,
     `not_isPlanarKellerPair_of_arbitrary_preCremona_twoFactorArbitraryExponentPost_octic`
     in `AllDepthArbitraryFactorBinomialExclusion.lean`):
     * **Full `GL₂`-Symmetric Immersed Contact & Plücker Class Bound (`deg F ≤ deg W_{pq} + 2`)**:
       Upgrades immersed contact divisibility to $p'(c) \neq 0 \lor q'(c) \neq 0$ (covering vertical
       tangents and 100% of smooth/immersed curves $\mathrm{IsRelPrime}(p', q')$), proves
       $p' F' - p'' F = (z_0 p - z_1) W_{pq}$ and $q' F' - q'' F = (z_0 q - z_2) W_{pq}$ for the
       Plücker dual polynomial $F_{[z_0 : z_1 : z_2]} = z_0(p q' - q p') - z_1 q' + z_2 p'$, and
       establishes $F \neq 0$, $\deg F \le \deg W_{pq} + 2$, and $(X - C c)^{r+1} \mid F$ at every
       incident immersed inflection — unconditionally excluding **100% of immersed curves with
       $\mathrm{Squarefree}(W_{pq})$ and $\deg W_{pq} \ge 5$** (including **100% of degree-$\ge 7$
       graph curves $(w, q(w))$ with $\mathrm{Squarefree}(q'')$**, with zero rational inflection
       points and zero non-concurrency assumption) against every geometric-prime-power-`numJac`
       Cremona map of arbitrary depth, pole order, and `numJac` exponent.
     * **All-`s`, All-Multiplicity, All-Pole-Order Exclusion for $(w, w^d + a w^2)$ ($d \ge 2 s + 4$)**:
       Proves via `exists_primeSupport_finset_card_le_totalDegree` and an exact quadratic-Vandermonde
       reduction modulo $c^{d-2} = -2 a / (d(d - 1))$ that all $d - 2$ geometric inflection tangents
       of $(w, w^d + a w^2)$ ($a \in K^\times, d \ge 2 s + 4$) are pairwise non-concurrent in
       $\mathbb{P}^2(\overline{K})$, unconditionally excluding **100%** of
       $(\Phi, \Psi) \in \mathrm{Cr}_2(K) \times \mathrm{Cr}_2(K)$ with
       $\mathrm{numJac}(M, R_1, R_2) \mid C(\kappa) A^E$ ($\mathrm{totalDegree}(A) \le s$,
       **arbitrary $s$**, **arbitrary exponent $E$**, **arbitrary pole multiplicity of $M$**, and
       **zero** $K$-rational inflections), witnessed across **all $k \ge 1$ simultaneously** on
       $(w, w^8 + w^2)$ against the 3-stage family `twoFactorArbitraryExponentCremona K k`
       ($M = (u_1 + 1)^{k+1} u_2$, $\mathrm{numJac} = u_2 (u_1 + 1)^{2 k}$, $s = 2$).
   - **Uncontracted Inflection Fibers & All-Depth Arbitrary Post-Cremona ($\forall \Psi \in
     \mathrm{Cr}_2(K)$, Zero Hypotheses on $\Psi$) Exclusions**
     (`exists_primTriple_cremona_inv`,
     `exists_irreducible_sq_dvd_and_dvd_aeval_of_sq_dvd_aeval`,
     `sub_C_mul_dvd_homEval_sub`,
     `isPlanarKellerPair_algEquiv_iff`,
     `not_isPlanarKellerPair_of_uncontracted_inflection_fiber_arbitrary_postCremona`,
     `not_isPlanarKellerPair_of_boundedPreSupport_arbitrary_postCremona`,
     `not_isPlanarKellerPair_of_boundedPreSupportWithAut_arbitrary_postCremona`,
     `not_isPlanarKellerPair_of_boundedPreSupport_arbitrary_postCremona_graphCurve`,
     `oddJacobianObliqueArbitraryOrderB2Cremona_witness`,
     `not_isPlanarKellerPair_of_oddJacobianObliqueArbitraryOrderPre_arbitrary_postCremona`,
     `not_isPlanarKellerPair_of_oddJacobianObliqueArbitraryOrderPre_arbitrary_postCremona_graphCurve`
     in `AllDepthArbitraryPostCremonaExclusion.lean`):
     * **Chain-Rule-Free Uncontracted-Inflection-Fiber Obstruction Against 100% of
       $\Psi \in \mathrm{Cr}_2(K)$**: Extracts a primitive inverse triple $(M, R_1, R_2)$ for
       $\Psi^{-1}$ internally (`exists_primTriple_cremona_inv`) and proves that if
       $\varphi(X_0) = A_1 / B$, $\varphi(X_1) = A_2 / B$ admits an irreducible divisor
       $\pi \mid (A_2 - \alpha B)$ at an immersed Wronskian root $\alpha \in \overline{K}$ with
       $\pi \nmid B$ and $\pi \nmid \mathrm{numJac}(B, A_1, A_2)$, then **100% of arbitrary-depth
       post-Cremona transformations $\Psi \in \mathrm{Cr}_2(\overline{K})$ (with zero hypotheses on
       $\Psi$)** fail `IsPlanarKellerPair`.
     * **Bounded-Support Pre-Cremona ($\circ\,\Theta \in \mathrm{Aut}(K[x, y])$) & Arbitrary-Order
       Odd-Jacobian Oblique Case B2 Family Against 100% of $\Psi \in \mathrm{Cr}_2(K)$**: Excludes
       every $\varphi \in \mathrm{Cr}_2(K)$ with $B \cdot \mathrm{numJac}(B, A_1, A_2) \mid
       C(\kappa) G^E$ ($\mathrm{totalDegree}(G) \le r$) followed by any $\Theta \in
       \mathrm{Aut}(K[x, y])$ against **100% of $\Psi \in \mathrm{Cr}_2(K)$** on all immersed curves
       whose Wronskian has a squarefree divisor of degree $\ge r + 2$ (including **100% of
       degree-$\ge r + 4$ graph curves $(w, q(w))$ with $\mathrm{Squarefree}(q'')$**), and excludes
       the infinite multi-stage arbitrary-order odd-Jacobian oblique Case B2 family
       `oddJacobianObliqueArbitraryOrderB2Cremona K k` ($\forall k \in \mathbb{N}$,
       $D = \gamma(w + \gamma + 1)$, $\nu_\varphi(x) = -1$, odd Jacobian $\gamma$-order $2 k - 1$,
       $B = x^{2 k + 2} y$, $\mathrm{numJac}(B, A_1, A_2) = -x^{6 k + 4} y^2$) against **100% of
       $\Psi \in \mathrm{Cr}_2(K)$** across **100% of immersed curves with $\deg W_{pq} \ge 1$**
       (including **100% of graph curves $(w, q(w))$ of degree $\ge 3$** with zero squarefreeness
       hypothesis).

1. **Unconditional All-Curve, All-Velocity, All-Multiplicity Full-$\mathrm{Aff}_2(K)$ Projective-Fiber
   De Jonquières Exclusion ($\mathrm{Aut}(\mathbb{A}^2_K) \circ \Psi_m \circ \mathrm{Aff}_2(K)$ for All
   $m \ge 1$), Squarefree Multi-Fiber Polynomial-Inverse De Jonquières Exclusion
   ($\Psi^{-1}(u_1, u_2) = (u_1, a(u_1) u_2 + b(u_1))$ with $\mathrm{Squarefree}(a)$),
   Universal Inverse-Pullback Reduced-Eliminant Law
   ($\varphi^{-1}(Q_\gamma G_0^{\deg W_0 - (m_{uv} - 1)}) = -\gamma \varphi^{-1}(M_F)$),
   Universal Fiber-Affine De Jonquières Reduced-Eliminant Quotient Law ($Q_2 \mid a(F_1) B_{u_0}$),
   Universal Reduced Sweep-Eliminant Cramer–Bézout Theory ($\neg \mathrm{IsUnit}(Q_2)$,
   $Q_2 \mid G_0 \cdot J_F$, $\mathrm{Squarefree}(M) \implies Q_2 \mid J_F$), and Quadratic Cremona
   Involution Exclusion**
   (`squarefree_map_of_squarefree_charZero`,
   `not_isPlanarKellerPair_of_arbitrary_preCremona_squarefreePolyInvDeJonquieres_algClosed`,
   `not_isPlanarKellerPair_of_arbitrary_preCremona_squarefreePolyInvDeJonquieres`,
   `not_isPlanarKellerPair_of_arbitrary_preCremona_squarefreePolyInvDeJonquieresWithFullAff`,
   `twoFiberAffineBlowupCremona_witness`
   in `SquarefreePolyInverseDeJonquieres.lean`;
   `not_isPlanarKellerPair_of_arbitrary_preCremona_affineBlowupPost_algClosed`,
   `not_isPlanarKellerPair_of_arbitrary_preCremona_affineBlowupPost`,
   `not_isPlanarKellerPair_of_arbitrary_preCremona_affineBlowupWithFullAff`,
   `speyer_canonical_arbitrary_preCremona_affineBlowupWithFullAff_exclusion`
   in `AffineBlowupPostExclusion.lean`;
   `exists_wronskian_coprime_quotient_algClosed`,
   `natDegree_wronskian_of_lt`,
   `not_pow_dvd_wronskian_of_eval_ne_zero`,
   `not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiber_unconditional_algClosed`
   in `UnconditionalAllMultiplicityProjectiveFiber.lean`;
   `not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiber_unconditional`,
   `not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiberWithFullAff_unconditional`,
   `speyer_canonical_arbitrary_preCremona_allMultiplicityProjectiveFiberWithFullAff_exclusion`
   in `UnconditionalAllMultiplicityWithFullAff.lean`;
   `reducedEliminant_Qgamma_pullback_eq`,
   `not_isUnit_Qgamma_mul_G0_pow_of_projectiveFiber`,
   `isUnit_Qgamma_of_natDegree_u0_eq_max`,
   `not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiber_deg_v0_zero_algClosed`,
   `not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiber_linearVelocity_algClosed`
   in `ProjectiveFiberUnitQuotientExclusion.lean`;
   `not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiber_bidirectional`,
   `not_isPlanarKellerPair_of_postAut_preAff_predicate_conjugate`,
   `not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiberFullAff`,
   `speyer_consecutive_monomial_arbitrary_preCremona_allMultiplicityFullAff_exclusion`,
   `speyer_any_monomial_arbitrary_preCremona_allMultiplicityBidirectional_exclusion`,
   `speyer_any_graph_arbitrary_preCremona_allMultiplicityBidirectional_exclusion`
   in `AllMultiplicityFullAffineAndBidirectional.lean`;
   `fiberAffineDeJonquieres_reducedEliminant_quotient_law` in
   `FiberAffineEliminantQuotient.lean`;
   `not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiberPost_algClosed` in
   `AllMultiplicityProjectiveFiberExclusion.lean`;
   `not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiberPost`,
   `not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiberWithAut`,
   `speyer_graph_arbitrary_preCremona_allMultiplicityProjectiveFiberWithAut_exclusion`,
   `speyer_monomial_arbitrary_preCremona_allMultiplicityProjectiveFiberWithAut_exclusion` in
   `AllMultiplicityProjectiveFiberWithAut.lean`;
   `universal_reduced_sweepEliminant_cramer_bezout`,
   `universal_reduced_sweepEliminant_not_isUnit`,
   `universal_reduced_sweepEliminant_squarefree_coprime`,
   `not_isPlanarKellerPair_of_squarefree_denom_isUnit_numJac_algClosed`,
   `not_isPlanarKellerPair_of_postAut_preAff_conjugate`,
   `not_isPlanarKellerPair_of_arbitrary_preCremona_quadraticCremonaInvolution`,
   `not_isPlanarKellerPair_of_arbitrary_preCremona_quadraticCremonaInvolutionWithAut`,
   `speyer_canonical_arbitrary_preCremona_quadraticCremonaInvolutionWithAut_exclusion`,
   `not_isPlanarKellerPair_of_arbitrary_preCremona_quadraticProjectiveFiberPost`,
   `not_isPlanarKellerPair_of_arbitrary_preCremona_quadraticProjectiveFiberWithAut`,
   `speyer_canonical_arbitrary_preCremona_quadraticProjectiveFiberWithAut_exclusion`,
   `higherDegreePostPoleCancellation_witness` in `HigherDegreePostExclusion.lean`):
   - **Unconditional All-Curve, All-Velocity, All-Multiplicity Full-$\mathrm{Aff}_2(K)$ Projective-Fiber
     Exclusion ($\mathrm{Aut}(\mathbb{A}^2_K) \circ \Psi_m \circ \mathrm{Aff}_2(K)$, All $m \ge 1$)**:
     Factoring $W_0 = D_{wu} H$ with $D_{wu} = \gcd(W_0, u_0)$ proves $\deg D_{wu} + 1 \le \deg u_0$
     and $u_0(\beta) \neq 0$ at every root $\beta$ of $H$
     (`exists_wronskian_coprime_quotient_algClosed`). Combined with
     $B_{W_0}(G_0, W_1) \mid B_{u_0}(G_0, W_1)$ (`fiberAffineDeJonquieres_reducedEliminant_quotient_law`),
     every root $\beta$ of $H$ forces $W_1 - \beta G_0 \in L^\times$:
     * when $1 \le \deg u_0 < \deg v_0$, $(X - \beta)^{\deg v_0} \nmid W_0$
       (`not_pow_dvd_wronskian_of_eval_ne_zero`) forces $H$ to admit at least two distinct roots
       $\beta_1 \neq \beta_2$, forcing $G_0, W_1 \in L$ and contradicting transcendence of
       $\varphi(w)$;
     * when $\deg u_0 = \max(\deg u_0, \deg v_0)$, `isUnit_Qgamma_of_natDegree_u0_eq_max` forces
       $Q_\gamma \in L^\times$ while a single root $\beta_1$ of $H$ (for $\deg W_0 \ge m_{uv}$)
       gives $\varphi^{-1}(G_0) = c_1 / (w - \beta_1)$, contradicting the $\gamma = 0$
       specialization of the universal inverse-pullback quotient law
       $$\varphi^{-1}\!\bigl(Q_\gamma \cdot G_0^{\deg W_0 - (m_{uv} - 1)}\bigr) = -\gamma \, \varphi^{-1}\!\bigl(M(F_1, F_2)\bigr)$$
       (`reducedEliminant_Qgamma_pullback_eq`).
     This **unconditionally** excludes **100% of $\Phi \in \mathrm{Cr}_2(K)$** against **every
     multiplicity $m \ge 1$** of the **entire double coset
     $\mathrm{Aut}(\mathbb{A}^2_K) \circ \Psi_m \circ \mathrm{Aff}_2(K)$** across **100% of
     non-collinear polynomial curves $(p, q)$ of any degree** and **100% of nonzero tangent-parallel
     velocities $(u, v)$**
     (`not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiberWithFullAff_unconditional`,
     `speyer_canonical_arbitrary_preCremona_allMultiplicityProjectiveFiberWithFullAff_exclusion`).
   - **Unconditional All-Curve, All-Velocity Full-$\mathrm{Aff}_2(K)$ Polynomial-Inverse Affine
     Blow-Down Exclusion ($\mathrm{Aut}(\mathbb{A}^2_K) \circ \Psi_{\mathrm{blow}} \circ
     \mathrm{Aff}_2(K)$)**: For $\Psi_{\mathrm{blow}}(U, V) = (U, V / U)$ (whose inverse
     $\Psi_{\mathrm{blow}}^{-1}(u_1, u_2) = (u_1, u_1 u_2)$ is polynomial with $M = 1$, outside
     $\mathrm{PGL}_3(K)$, $\Psi_{\mathrm{Cr}}$, and $\Psi_m$), $G_0^{d - m_{uv}} G_2 = M(F_1, F_2) = 1$
     forces $W = \varphi(w) \in L[x_1, x_2]$ while `reducedEliminant_Qgamma_pullback_eq` forces
     $\Gamma = \varphi(\gamma) = -Q_\gamma G_0^{\deg W_0 - (m_{uv} - 1)} \in L[x_1, x_2]$, giving
     $F_1 = p(W) + \Gamma u_0(W)$, $F_1 F_2 = q(W) + \Gamma v_0(W)$, and
     $\kappa F_1 = \Gamma W_0(W) [\Gamma, W]$. Eliminating $\Gamma$ yields $F_1 \mid g(W)$; peeling
     every irreducible factor $\pi \mid F_1$ (via $\mathrm{Squarefree}(F_1)$ and Bézout evaluation at
     roots of $g$) proves $F_1 \mid [\Gamma, W]$, forcing $\Gamma \in L^\times$ and contradicting
     transcendence of $\gamma$ across **100% of $\Phi \in \mathrm{Cr}_2(K)$**, all curves, and all
     velocities (`not_isPlanarKellerPair_of_arbitrary_preCremona_affineBlowupWithFullAff`,
     `speyer_canonical_arbitrary_preCremona_affineBlowupWithFullAff_exclusion`).
   - **Universal Reduced Sweep-Eliminant Cramer–Bézout & Wronskian Factorization Law**: For
     **every** pair $(\Phi, \Psi) \in \mathrm{Cr}_2(L) \times \mathrm{Cr}_2(L)$ ($L = \overline{K}$,
     $\Psi^{-1} = (R_1 / M, R_2 / M)$) and reduced pullback $\varphi(w) = W_1 / G_0$
     ($\gcd(G_0, W_1) = 1$), proves $M(F_1, F_2) = G_0^{d - m_{uv}} G_2$, the reduced eliminant
     relation $G_2 B_g(G_0, W_1) = R_1(F) B_{v_0}(G_0, W_1) - R_2(F) B_{u_0}(G_0, W_1)$ with
     $\gcd(B_{u_0}, B_{v_0}) = 1$, exact non-unitness **$\neg \mathrm{IsUnit}(Q_2)$ across 100% of
     $\mathrm{Cr}_2(L) \times \mathrm{Cr}_2(L)$**
     (`universal_reduced_sweepEliminant_not_isUnit`), **universal inverse-Jacobian divisibility
     $Q_2 \mid G_0 \cdot (\mathrm{numJac}(M, R_1, R_2))(F_1, F_2)$**, and Wronskian factorization
     $Q_2 = B_{W_0}(G_0, W_1) Q_\gamma$ with $\gcd(G_0, B_{W_0}) = 1$ and
     **$B_{W_0}(G_0, W_1) \mid (\mathrm{numJac}(M, R_1, R_2))(F_1, F_2)$**.
   - **Direct Squarefree-Denominator Post-Cremona Divisibility**: Whenever the post-Cremona inverse
     denominator $M \in L[u_1, u_2]$ is **squarefree** ($\mathrm{Squarefree}(M)$), proves
     $\gcd(G_0, Q_2) = 1$ and **$Q_2 \mid (\mathrm{numJac}(M, R_1, R_2))(F_1, F_2)$** directly
     (`universal_reduced_sweepEliminant_squarefree_coprime`), immediately excluding **100% of
     $\Phi \in \mathrm{Cr}_2(L)$** whenever $M$ is squarefree and $\mathrm{numJac}(M, R_1, R_2) \in
     L^\times$, and cleanly resolving the Noether–Castelnuovo standard quadratic Cremona involution
     $\Psi_{\mathrm{Cr}}(U, V) = (1/U, 1/V)$ ($M = u_1 u_2$, $\mathrm{numJac} = u_1 u_2$) and all
     double-coset conjugates $\mathrm{Aut}(\mathbb{A}^2_K) \circ \Psi_{\mathrm{Cr}} \circ
     \mathrm{Aff}_2(K)$ against **100% of $\Phi \in \mathrm{Cr}_2(K)$** across all curves of all
     degrees.
   - **Non-Squarefree Quadratic Projective-Fiber De Jonquières Exclusion ($M = u_1^2$) & Two-Sided
     Complete Pole-Cancellation Witness**: Resolves the non-squarefree quadratic projective-fiber
     post-Cremona $\Psi_2(U, V) = (1/U, V / U^2)$ ($M = u_1^2$, $\mathrm{numJac} = -u_1^2$) and all
     double-coset conjugates $\mathrm{Aut}(\mathbb{A}^2_K) \circ \Psi_2 \circ \mathrm{Aff}_2(K)$
     against **100% of $\Phi \in \mathrm{Cr}_2(K)$**, verified non-vacuous by
     `higherDegreePostPoleCancellation_witness` on both $(w + 1, (w + 1)^2)$ with $\Psi_2$ and
     $(w + 1, (w + 1)^3)$ with $\Psi_3$ (the latter itself now unconditionally excluded for all
     $\Phi \in \mathrm{Cr}_2(K)$ and all $m \ge 1$ by
     `speyer_graph_arbitrary_preCremona_allMultiplicityProjectiveFiberWithAut_exclusion`).

2. **Universal Sweep-Eliminant Integrality, Per-Factor Oblique Multiplicity Balance, Velocity-Scaling
   Primitive Reduction, and Unconditional Exclusion of Arbitrary Pre-Cremona
   ($\Phi \in \mathrm{Cr}_2(K)$) $\times$ Arbitrary Projective Post-Cremona
   ($\Psi \in \mathrm{Aut}(\mathbb{A}^2_K) \circ \mathrm{PGL}_3(K)$) Across All Curves of All Degrees**
   (`velocityScalingCremona`,
   `sweepFieldEmbedding_eq_velocityScalingCremona_comp`,
   `tangentSweepSubfield_eq_map_velocityScalingCremona`,
   `aeval_primitive_denom_dvd_pow_preDenom`,
   `fiberLinear_sweep_specialization_nonconstant`,
   `oblique_factor_master_jacobian_dvd_balance`,
   `universal_sweepEliminant_integrality_and_derivation_dvd`,
   `not_isPlanarKellerPair_of_zeroDim_sweepEliminant_arbitrary_preCremona`,
   `not_isPlanarKellerPair_of_arbitrary_preCremona_standardProjectivePost`,
   `not_isPlanarKellerPair_of_arbitrary_preCremona_postPGL3`,
   `not_isPlanarKellerPair_of_arbitrary_preCremona_postPGL3WithAut`,
   `speyer_canonical_arbitrary_preCremona_postPGL3WithAut_exclusion`,
   `oddJacobianObliqueB2Cremona_witness` in `SweepEliminantAndObliqueExclusion.lean`):
   - **Velocity-Scaling Cremona Equivalence (Zero `IsRelPrime u v` Requirement)**: Constructs the
     explicit fibered Cremona automorphism `velocityScalingCremona d hd`
     ($(\gamma, w) \mapsto (\gamma d(w), w)$) for any $d \in K[w] \setminus \{0\}$ and proves that
     every non-collinear sweep $T(p, q, u, v)$ with $u = d u_0, v = d v_0$ satisfies
     `sweepFieldEmbedding (p, q, u, v) = velocityScalingCremona d hd ∘ sweepFieldEmbedding (p, q, u₀, v₀)`,
     reducing every theorem quantified over all $\varphi \in \mathrm{Cr}_2(K)$ unconditionally to
     primitive coprime velocity $(u_0, v_0)$ ($a_u u_0 + b_v v_0 = 1$).
   - **Per-Factor Oblique Denominator Divisibility, Non-Contraction & Multiplicity Balance**:
     Proves that every coprime post-Cremona coordinate $P_i / Q_i$ satisfies
     $Q_i(T_1, T_2) \mid D^k$ (`aeval_primitive_denom_dvd_pow_preDenom`), that no fiber-linear
     curve $a(w) \gamma + b(w) = 0$ ($a \neq 0$) is ever contracted to a point by a non-collinear
     sweep (`fiberLinear_sweep_specialization_nonconstant`), and that every oblique prime
     $\pi \in K[\gamma, w]$ transverse to $\{\gamma = 0\}$ and $(u v' - v u')(w)$ satisfies exact
     $\pi^m$-divisibility balance across $D^3 (\mathrm{numJac}(Q, P_1, P_2))(T_1, T_2)$ and
     $Q(T_1, T_2)^3 \mathrm{numJac}(D, A_x, A_y)$ (`oblique_factor_master_jacobian_dvd_balance`).
   - **Universal Sweep-Eliminant Integrality & Keller-Derivation Divisibility Law**: For **every**
     $\varphi, \Psi \in \mathrm{Cr}_2(K)$ ($\Psi^{-1} = (R_1 / M, R_2 / M)$, $M \neq 0$), proves
     that $M(F_1, F_2) \varphi(w) = Z \in K[x, y]$ is a polynomial root of the cleared sweep
     eliminant $P(F_1, F_2, Z) = 0$ whose vertical derivative $P_Z(F_1, F_2, Z)$ is nonzero,
     non-unit, outside $K(F_1, F_2)$, and divides $\sum_k (\partial_j P_k)(F_1, F_2) Z^k$ for
     $j = 0, 1$ (`universal_sweepEliminant_integrality_and_derivation_dvd`), immediately ruling out
     all $\varphi \in \mathrm{Cr}_2(K)$ whenever $(P, P_Z, P_{u_1}, P_{u_2})$ has zero-dimensional
     conductor locus over $\overline{K}$
     (`not_isPlanarKellerPair_of_zeroDim_sweepEliminant_arbitrary_preCremona`).
   - **Unconditional Exclusion of 100% of $\Phi \in \mathrm{Cr}_2(K)$ Against All
     $\Psi \in \mathrm{Aut}(\mathbb{A}^2_K) \circ \mathrm{PGL}_3(K)$ (Including Odd Jacobian Order &
     Genuinely Non-Bi-Fibered Oblique Pole Cancellation)**: Resolves the positive-dimensional
     conductor locus of projective transformations $\Psi(U, V) = ((a_{11} U + a_{12} V + a_{10}) /
     (c_1 U + c_2 V + c_0),\, (a_{21} U + a_{22} V + a_{20}) / (c_1 U + c_2 V + c_0)) \in
     \mathrm{PGL}_3(K)$ followed by any $\alpha_{\mathrm{post}} \in \mathrm{Aut}(\mathbb{A}^2_K)$
     across **all** curves of **all** degrees — combining Bézout factorization $F_1 = G_0 G_1$,
     $Z = G_1 W_1$, $P_Z = c G_1^{d - 2}$ (eliminating $d \ge 4$ by $\gamma$-valuation divisibility
     $(d - 2) \nu_\gamma(\varphi^{-1}(G_0)) = -1$) and solving the degree-$d = 3$ bivariate
     homogeneous Jacobian PDE $[G_0, W_1] = \mu_c\,\mathrm{bivHomog}_4(W_0 p, G_0, W_1)$ across all
     root multiplicities over $\overline{K}$. Strictly separated from all earlier exclusions by
     `oddJacobianObliqueB2Cremona_witness` ($\varphi^{-1}(x, y) = (1/(\gamma(w + \gamma + 1)),\,
     \gamma(w + \gamma + 1)^2)$, having Case B2 infinite center $\nu_\varphi(x) = -1$, **odd**
     rational Jacobian order $-1$, **genuinely non-bi-fibered** oblique denominator
     $D = \gamma(w + \gamma + 1) \neq f_1(\gamma) f_2(w)$, and exact cancellation of
     $w + \gamma + 1 = T_1(\gamma, w)$ against $\Psi_{\mathrm{std}}(U, V) = (1/U, V/U)$ on the
     cubic sweep $(w + 1, (w + 1)^3)$).

3. **Universal Two-Sided Cremona Master Jacobian Identity, Non-Fibered Jacobian Parity Exclusion,
   and Bi-Fibered Shifted-Pole / Affine $\gamma$-De Jonquières Exclusions Across All Curves of All
   Degrees**
   (`universal_twoSided_cremona_master_jacobian_identity`,
   `not_isPlanarKellerPair_of_even_jacobianValuation_arbitrary_twoSided_cremona`,
   `exists_aeval_primitive_eq_gamma_sq_of_irreducible_dvd_biFibered`,
   `not_isPlanarKellerPair_of_biFiberedWithAut_arbitrary_twoSided_cremona`,
   `not_isPlanarKellerPair_of_biFibered_arbitrary_twoSided_cremona`,
   `not_isPlanarKellerPair_of_gammaDeJonquieresAffineWithAut_arbitrary_postCremona`,
   `nonFiberedTransverseB2Cremona_witness`,
   `speyerThreeStageShiftedPoleCremona_witness` in `BiFiberedAndParityExclusion.lean`):
   - **Universal Master Jacobian Identity & Non-Fibered Jacobian Parity Exclusion**: For **every**
     non-collinear polynomial curve $(p, q)$ of **any** degree, **every** nonzero tangent-parallel
     velocity $(u, v)$, and **every** pair $\varphi, \Psi \in \mathrm{Cr}_2(K)$ (**with zero center
     or fiberedness assumptions**), writing $\varphi^{-1} = (A_x / D, A_y / D)$ and
     $\Psi = (P_1 / Q, P_2 / Q)$ yields the exact cleared polynomial identity
     $D^3 \cdot (\mathrm{numJac}(Q, P_1, P_2))(T_1, T_2) \cdot \gamma(u v' - v u')(w) =
     \kappa \cdot Q(T_1, T_2)^3 \cdot \mathrm{numJac}(D, A_x, A_y)$ with
     $\mathrm{numJac}(D, A_x, A_y) \neq 0$ (`numJac_ne_zero_of_cremona`). Since
     $(\mathrm{numJac}(Q, P_1, P_2))(T_1, T_2) / Q(T_1, T_2)^3 \in K(T_1, T_2)^\times$ has **even**
     $\gamma$-valuation while $\nu_\gamma(\gamma(u v' - v u')) = 1$, **every** $\Phi \in
     \mathrm{Cr}_2(K)$ whose rational Jacobian order
     $\nu_\gamma(\mathrm{numJac}(D, A_x, A_y)) - 3 \nu_\gamma(D)$ along $\{\gamma = 0\}$ is **even**
     is unconditionally excluded against **all** $\Psi \in \mathrm{Cr}_2(K)$ — including genuinely
     **non-fibered transverse infinite-center Case B2** maps such as
     $(\gamma, w) \mapsto ((w + \gamma + 1)/\gamma,\, \gamma^2/(w + \gamma + 1)^3)$ where
     $D = \gamma (w + \gamma + 1)^3$ contains the transverse line $w + \gamma + 1 = 0$
     (`nonFiberedTransverseB2Cremona_witness`).
   - **Bi-Fibered / Grid-Supported Shifted-Pole & Affine $\gamma$-De Jonquières Exclusions**: For
     primitive velocities ($\gcd(u, v) = 1$, which includes Speyer's canonical velocity $(p', q')$
     on every smooth / immersed curve), any irreducible $Q_0 \in \overline{K}[U, V]$ whose sweep
     pullback divides $f_1(\gamma) f_2(w)$ ($f_1, f_2 \neq 0$, allowing arbitrary nonzero shifted
     horizontal poles $\gamma = \beta_i \neq 0$ as well as vertical poles $w = \alpha_j$) forces
     $(p, q)$ to be an affine parabola with $\gamma^2 \in \overline{K}[T_1, T_2]$
     (`exists_aeval_primitive_eq_gamma_sq_of_irreducible_dvd_biFibered`), contradicting Wang's
     quadratic radical closure under any Keller pair. Consequently, **every** bi-fibered
     $\Phi \in \mathrm{Cr}_2(K)$ ($D = f_1(\gamma) f_2(w)$, $\mathrm{numJac}(D, A_x, A_y) =
     g_1(\gamma) g_2(w)$) and **every** affine $\gamma$-ruling de Jonquières Cremona map
     $(x, y) \mapsto (r_1(\gamma)/r_2(\gamma),\, (a(\gamma) w + b(\gamma))/e(\gamma))$
     (pre-composed with any $\Theta \in \mathrm{Aut}(\mathbb{A}^2_K)$ and post-composed with **any**
     $\Psi \in \mathrm{Cr}_2(K)$) is unconditionally excluded — including Speyer's 3-stage
     $\text{monomial} \circ \text{translation} \circ \text{monomial}$ shifted-pole map
     $(x, y) \mapsto (x + 1, (x + 1)(x y + 1))$ with inverse
     $(\gamma - 1, (w - \gamma)/(\gamma(\gamma - 1)))$, $D = \gamma(\gamma - 1)$,
     $\nu_\varphi(y) = -1 < 0$, and **odd** Jacobian order $-1$
     (`speyerThreeStageShiftedPoleCremona_witness`, proving strict non-overlap with both Result 4
     and the parity exclusion above).

4. **Double-Infinity Exclusions for Fibered, Invertible Laurent Monomial (`GL₂(ℤ)`), and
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
   Hence $\Psi \in \mathrm{Aut}(\mathbb{A}^2_L)$, reducing directly to Result 5!

5. **Unconditional Arbitrary-Depth Pre-Cremona (Including 100% of Infinite-Center Case B2) $\times$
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

6. **Direct Two-Sided Arbitrary-Depth Cremona Exclusion ($\Phi, \Psi \in \mathrm{Cr}_2(K)$, Zero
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
   quadratic extensions; they are covered by Results 1, 2, 3, 4, 5, and 7.

7. **Unified Finite-Center Arbitrary-Depth Pre-Cremona $\times$ Arbitrary-Depth Post-Cremona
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

8. **Unconditional Finite Two-Sided Cremona Degree Sandwich, Cleared Rational Chain Rule, Base
   Change, and Foundational Planar Jacobian Theorems**
   (`KellerFullness.lean`, `WangQuadratic.lean`, `TangentSweepValuation.lean`,
   `ArbitraryCremonaExclusion.lean`, `InfiniteCenterExclusion.lean`,
   `DoubleInfinityExclusion.lean`, `BiFiberedAndParityExclusion.lean`,
   `SweepEliminantAndObliqueExclusion.lean`, `HigherDegreePostExclusion.lean`):
   - **Finite Two-Sided Cremona Degree Sandwich** (`arbitrary_twoSided_cremona_exact_finrank_bounds`:
     $3 \le [K(x, y) : K(F_1, F_2)] \le \deg(v p - u q)$ across all $\Phi, \Psi \in \mathrm{Cr}_2(K)$)
     and **Subalgebra Rigidity** ($\varphi(K(T_1, T_2)) \cap K[x, y] = K[F_1, F_2]$).
   - **Canonical Base-Change of 2D Cremona Maps** (`baseChangeCremona`: $\mathrm{Cr}_2(K) \to
     \mathrm{Cr}_2(L)$ for any field embedding $K \hookrightarrow L$) and **Cleared-Denominator
     Rational-Output Jacobian Chain Rules** (`cleared_jacobianBracket_aeval_div`,
     `cleared_numJac_aeval_div_eq_div`).
   - **Planar Keller Algebraic Fullness & Keller's 1939 Birational Theorem**
     (`planar_keller_algebraic_fullness`, `keller_birational_theorem_1939` — Keller, *Monatsh. Math.
     Phys.* 47 (1939), 299–306) and **Wang's 1980 Quadratic Planar Jacobian Theorem**
     (`wang_quadratic_jacobian_theorem_1980`: $[K(x, y) : K(F_1, F_2)] \neq 2$ — Stuart S.-S. Wang,
     *J. Algebra* 65 (1980), 453–494; cf. Bass, Connell, and Wright, *Bull. Amer. Math. Soc. (N.S.)*
     7 (1982), 287–330).
   - **Universal Even Ramification Valuation Theorem** (`even_gammaValuation_of_mem_sweepSubfield`:
     $\nu_\gamma(K(T_1, T_2)^\times) \subseteq 2\mathbb{Z}$ while $\nu_\gamma(\gamma) = 1$).
   - **Explicit Non-Vacuity & Separation Witnesses**: `wronskian_parabola_ne_zero`,
     `wronskian_cuspidal_cubic_ne_zero`, `originBlowupCremona_finiteCenter_witness`,
     `infiniteCenterCremona_caseB2_witness`, `positiveDiscrepancyB2Cremona_caseB2_witness`,
     `nonMonomialDeJonquieresB2Cremona_witness`, `nonFiberedTransverseB2Cremona_witness`
     (non-fibered transverse Case B2 map with even Jacobian order), `speyerThreeStageShiftedPoleCremona_witness` (Speyer 3-stage shifted-pole Case B2 map with
     $D = \gamma(\gamma - 1)$ and odd Jacobian order $-1$), and
     `oddJacobianObliqueB2Cremona_witness` (non-bi-fibered oblique Case B2 map with
     $D = \gamma(w + \gamma + 1)$, odd Jacobian order $-1$, and exact cubic pole cancellation).

## Remaining Open Frontier

The remaining open subcase of two-sided $F = \Psi \circ T \circ \Phi$
($\Phi, \Psi \in \mathrm{Cr}_2(K)$) is narrowed to when **all five** of the following hold
simultaneously:
1. $\deg(v p - u q) \ge 3$ (curves of degree $\ge 3$, such as $(w, w^3)$ or $(w^2, w^3)$),
2. $\Phi \in \mathrm{Cr}_2(K) \setminus \mathrm{Aut}(\mathbb{A}^2_K)$ has **infinite center
   (Case B2: $\min(\nu_\varphi(x), \nu_\varphi(y)) < 0$)**,
3. $\Phi$ has **odd rational Jacobian order**
   $\nu_\gamma(\mathrm{numJac}(D, A_x, A_y)) - 3 \nu_\gamma(D) \in 2\mathbb{Z} + 1$ along
   $\{\gamma = 0\}$,
4. $\Phi$ is **non-bi-fibered / transverse modulo $\mathrm{Aut}(\mathbb{A}^2_K)$** — i.e., outside
   $\mathrm{GL}_2(\mathbb{Z}) \circ \mathrm{Aut}(\mathbb{A}^2_K)$,
   $\mathrm{Jonq}_w(K) \circ \mathrm{Aut}(\mathbb{A}^2_K)$,
   $\mathrm{Jonq}_\gamma^{\mathrm{aff}}(K) \circ \mathrm{Aut}(\mathbb{A}^2_K)$ (for primitive
   velocities), and all bi-fibered grid-supported Cremona maps $D = f_1(\gamma) f_2(w),
   \mathrm{numJac} = g_1(\gamma) g_2(w)$, so that $(x_0, y_0) = (A_x / D, A_y / D)$ has pole or
   Jacobian components genuinely transverse to both $\{\gamma = c\}$ and $\{w = c\}$, and
5. $\Psi \in \mathrm{Cr}_2(K)$ lies outside
   $(\mathrm{Aut}(\mathbb{A}^2_K) \circ \mathrm{PGL}_3(K)) \cup
   (\mathrm{Aut}(\mathbb{A}^2_K) \circ \Psi_{\mathrm{Cr}} \circ \mathrm{Aff}_2(K)) \cup
   \bigcup_{m \ge 1} (\mathrm{Aut}(\mathbb{A}^2_K) \circ \Psi_m \circ \mathrm{Aff}_2(K))$
   — i.e., **all** unit-$\mathrm{numJac}$ arbitrary-depth post-Cremona maps (including all
   $\mathrm{Aut}(\mathbb{A}^2_K) \circ \mathrm{PGL}_3(K)$), **all** arbitrary-depth
   polynomial-inverse post-Cremona maps with $\mathrm{Squarefree}([R_1, R_2])$ or contracted curves
   disjoint from $\mathcal{K}(\overline{K})$, **all** standard quadratic Cremona involution,
   negative-row/mixed-pole $\mathrm{GL}_2(\mathbb{Z})$, all-multiplicity projective-fiber
   ($\Psi_m$, $m \ge 1$), and rational-inverse fiber-affine de Jonquières double cosets, and
   multi-stage Scylla–Charybdis squared-factor maps such as $\Psi_{\mathrm{titan}}$ are
   unconditionally excluded — and is a multi-stage non-polynomial-inverse post-Cremona map with
   non-constant $\mathrm{numJac}(M, R_1, R_2)$ whose contracted prime factors land on
   $\mathcal{K}(\overline{K})$ (`allDepth_Qgamma_prime_contracts_to_branchCurve`).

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
* `BiFiberedAndParityExclusion.lean` — Cleared rational-output `numJac` chain rule
  (`cleared_numJac_aeval_div_eq_div`), universal Cremona Jacobian non-vanishing
  (`numJac_ne_zero_of_cremona`), Universal Two-Sided Cremona Master Jacobian Identity
  (`universal_twoSided_cremona_master_jacobian_identity`), universal Jacobian parity exclusion
  covering genuinely non-fibered transverse Case B2 maps
  (`not_isPlanarKellerPair_of_even_jacobianValuation_arbitrary_twoSided_cremona`,
  `nonFiberedTransverseB2Cremona_witness`), bi-fibered / shifted-pole divisor classification
  (`exists_aeval_primitive_eq_gamma_sq_of_irreducible_dvd_biFibered`), and unconditional exclusions
  for all bi-fibered and affine $\gamma$-ruling de Jonquières pre-Cremona maps including Speyer's
  3-stage shifted-pole family (`not_isPlanarKellerPair_of_biFiberedWithAut_arbitrary_twoSided_cremona`,
  `not_isPlanarKellerPair_of_gammaDeJonquieresAffineWithAut_arbitrary_postCremona`,
  `speyerThreeStageShiftedPoleCremona_witness`).
* `SweepEliminantAndObliqueExclusion.lean` — Velocity-scaling Cremona equivalence removing
  `IsRelPrime u v` (`velocityScalingCremona`, `sweepFieldEmbedding_eq_velocityScalingCremona_comp`),
  per-factor oblique denominator divisibility, fiber-linear non-contraction, and master Jacobian
  multiplicity balance (`aeval_primitive_denom_dvd_pow_preDenom`,
  `fiberLinear_sweep_specialization_nonconstant`, `oblique_factor_master_jacobian_dvd_balance`),
  Universal Sweep-Eliminant Integrality & Keller-Derivation Divisibility Law
  (`universal_sweepEliminant_integrality_and_derivation_dvd`,
  `not_isPlanarKellerPair_of_zeroDim_sweepEliminant_arbitrary_preCremona`), unconditional
  exclusion of 100% of $\Phi \in \mathrm{Cr}_2(K)$ against all
  $\Psi \in \mathrm{Aut}(\mathbb{A}^2_K) \circ \mathrm{PGL}_3(K)$ across all curve degrees
  (`not_isPlanarKellerPair_of_arbitrary_preCremona_postPGL3`,
  `not_isPlanarKellerPair_of_arbitrary_preCremona_postPGL3WithAut`,
  `speyer_canonical_arbitrary_preCremona_postPGL3WithAut_exclusion`), and the 5-condition strict
  separation witness `oddJacobianObliqueB2Cremona_witness`.
* `HigherDegreePostExclusion.lean` — Bivariate homogenization algebra and exact velocity-Wronskian
  degree laws (`bivHomog_mod_linear_factor`, `derivation_bivHomog_euler`,
  `isRelPrime_bivHomog_velocity`, `exact_velocity_wronskian_degree_laws`), Universal Reduced
  Sweep-Eliminant Cramer–Bézout & Wronskian Factorization Theory
  (`universal_reduced_sweepEliminant_cramer_bezout`,
  `universal_reduced_sweepEliminant_not_isUnit`,
  `universal_reduced_sweepEliminant_squarefree_coprime`,
  `not_isPlanarKellerPair_of_squarefree_denom_isUnit_numJac_algClosed`), general double-coset
  conjugation transfer (`not_isPlanarKellerPair_of_postAut_preAff_conjugate`), unconditional
  exclusions of 100% of $\Phi \in \mathrm{Cr}_2(K)$ against the standard quadratic Cremona
  involution $\mathrm{Aut}(\mathbb{A}^2_K) \circ \Psi_{\mathrm{Cr}} \circ \mathrm{Aff}_2(K)$ and
  quadratic projective-fiber post-Cremona $\mathrm{Aut}(\mathbb{A}^2_K) \circ \Psi_2 \circ
  \mathrm{Aff}_2(K)$ (`not_isPlanarKellerPair_of_arbitrary_preCremona_quadraticCremonaInvolutionWithAut`,
  `not_isPlanarKellerPair_of_arbitrary_preCremona_quadraticProjectiveFiberWithAut`), and complete
  two-sided pole-cancellation polynomial witnesses (`completeTwoSidedPoleCancelPreCremona`,
  `higherDegreePostPoleCancellation_witness`).
* `FiberAffineEliminantQuotient.lean` — Squarefree derivation divisibility
  (`dvd_derivation_of_forall_irreducible_dvd`), exact prime-power multiplicity and 3-term
  ultrametric minimum laws in `MvPolynomial (Fin 2) L` (`pow_mul_not_dvd_add_min_two_mvPoly`,
  `eq_C_mul_pow_of_squarefree_same_exponent`), and the Universal Fiber-Affine De Jonquières
  Reduced-Eliminant Quotient Law (`fiberAffineDeJonquieres_reducedEliminant_quotient_law`:
  $D_1(G_0) = G_0 E_1$, $Q_2 (D_1 W_1 - W_1 E_1) = -a(F_1) B_{u_0}(G_0, W_1)$, and
  $Q_2 \mid a(F_1) B_{u_0}$).
* `AllMultiplicityProjectiveFiberExclusion.lean` — Algebraic-closure exclusion of all multiplicities
  $m \ge 2$ of the projective-fiber de Jonquières post-Cremona family $\Psi_m(U, V) = (1/U, V / U^m)$
  for $\deg u_0 = 0$ across 100% of $\varphi \in \mathrm{Cr}_2(L)$
  (`not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiberPost_algClosed`).
* `AllMultiplicityProjectiveFiberWithAut.lean` — General-field descent to arbitrary characteristic-zero
  fields $K$ for all multiplicities $m \ge 1$ under $m \le 2 \lor u \mid v$, pencil-preserving
  double-coset conjugation $\mathrm{Aut}(\mathbb{A}^2_K) \circ \Psi_m \circ \mathrm{Aff}_2^{(U)}(K)$,
  and unconditional all-multiplicity exclusions for all polynomial graph curves ($\deg p \le 1$) and
  all non-collinear monomial curves $(w^r, w^s)$ ($1 \le r < s$, smooth or cuspidal).
* `ProjectiveFiberUnitQuotientExclusion.lean` — Universal inverse-pullback quotient identity
  (`reducedEliminant_Qgamma_pullback_eq`:
  $\varphi^{-1}(Q_\gamma G_0^{\deg W_0 - (m_{uv} - 1)}) = -\gamma \varphi^{-1}(M_F)$ across all
  $(\varphi, \Psi) \in \mathrm{Cr}_2(L)^2$), $\gamma = 0$ specialization exclusion of unit
  $Q_\gamma G_0^k$ (`not_isUnit_Qgamma_mul_G0_pow_of_projectiveFiber`), unit-$Q_\gamma$ forcing
  under $\deg u_0 = \max(\deg u_0, \deg v_0)$ (`isUnit_Qgamma_of_natDegree_u0_eq_max`), and
  algebraic-closure exclusions for $\deg v_0 = 0$ and $\deg u_0 \le 1, \deg v_0 \le 1$ across all
  $m \ge 2$.
* `AllMultiplicityFullAffineAndBidirectional.lean` — General-field descent for bidirectional
  divisibility ($u \mid v \lor v \mid u$) and linear primitive velocity (`HasLinearPrimitiveVelocity`),
  full-$\mathrm{Aff}_2(K)$ double-coset conjugation transfer
  (`not_isPlanarKellerPair_of_postAut_preAff_predicate_conjugate`,
  `not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiberFullAff`), and
  all-multiplicity exclusions for consecutive monomial curves $(w^r, w^{r+1})$ / $(w^{r+1}, w^r)$
  under full $\mathrm{Aff}_2(K)$ plus arbitrary distinct-exponent monomial curves $(w^r, w^s)$
  ($r \neq s$) and bidirectional graph curves ($\deg p \le 1 \lor \deg q \le 1$).
* `UnconditionalAllMultiplicityProjectiveFiber.lean` — Wronskian GCD quotient factorization
  (`exists_wronskian_coprime_quotient_algClosed`), exact degree and root-multiplicity bounds on
  $W_0 = u_0 v_0' - v_0 u_0'$ (`natDegree_wronskian_of_lt`,
  `not_pow_dvd_wronskian_of_eval_ne_zero`), and unconditional algebraic-closure exclusion of all
  multiplicities $m \ge 2$ of $\Psi_m(U, V) = (1/U, V / U^m)$ across 100% of curves, velocities, and
  $\varphi \in \mathrm{Cr}_2(L)$
  (`not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiber_unconditional_algClosed`).
* `UnconditionalAllMultiplicityWithFullAff.lean` — General-field descent to arbitrary
  characteristic-zero fields $K$ and unconditional full-$\mathrm{Aff}_2(K)$ double-coset exclusion
  of $\mathrm{Aut}(\mathbb{A}^2_K) \circ \Psi_m \circ \mathrm{Aff}_2(K)$ across all $m \ge 1$, all
  non-collinear curves, all tangent-parallel velocities, and 100% of $\varphi \in \mathrm{Cr}_2(K)$
  (`not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiber_unconditional`,
  `not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiberWithFullAff_unconditional`,
  `speyer_canonical_arbitrary_preCremona_allMultiplicityProjectiveFiberWithFullAff_exclusion`).
* `AffineBlowupPostExclusion.lean` — Unconditional exclusion of the polynomial-inverse affine
  blow-down post-Cremona double coset $\mathrm{Aut}(\mathbb{A}^2_K) \circ \Psi_{\mathrm{blow}} \circ
  \mathrm{Aff}_2(K)$ ($\Psi_{\mathrm{blow}}(U, V) = (U, V / U)$, $M = 1$) across 100% of curves,
  velocities, and $\Phi \in \mathrm{Cr}_2(K)$ over arbitrary characteristic-zero fields $K$ via
  `reducedEliminant_Qgamma_pullback_eq` polynomiality of $(W, \Gamma)$ and squarefree Bézout root
  peeling $F_1 \mid [\Gamma, W]$
  (`not_isPlanarKellerPair_of_arbitrary_preCremona_affineBlowupPost_algClosed`,
  `not_isPlanarKellerPair_of_arbitrary_preCremona_affineBlowupPost`,
  `not_isPlanarKellerPair_of_arbitrary_preCremona_affineBlowupWithFullAff`,
  `speyer_canonical_arbitrary_preCremona_affineBlowupWithFullAff_exclusion`).
* `SquarefreePolyInverseDeJonquieres.lean` — Characteristic-zero squarefree base-change preservation
  (`squarefree_map_of_squarefree_charZero`), unconditional exclusion of all squarefree
  polynomial-inverse fiber-affine de Jonquières post-Cremona transformations
  $\Psi^{-1}(u_1, u_2) = (u_1, a(u_1) u_2 + b(u_1))$ ($\mathrm{Squarefree}(a)$) and their full double
  cosets $\mathrm{Aut}(\mathbb{A}^2_K) \circ \Psi \circ \mathrm{Aff}_2(K)$ across 100% of curves,
  velocities, and $\Phi \in \mathrm{Cr}_2(K)$, and explicit multi-fiber quadratic witness
  `twoFiberAffineBlowupCremona_witness` ($a(X) = X(X + 1)$).
* `LaurentMonomialPostQuotientLaw.lean` — Logarithmic Keller dual-derivation integrality on
  monomial divisors (`dvd_mul_kellerDualDerivation_of_dvd_monomial`), monomial logarithmic
  cross-derivative identities (`monomial_pderiv_cross_zero`, `monomial_pderiv_cross_one`), the
  Universal $\mathrm{GL}_2(\mathbb{Z})$ / Laurent-Monomial Post-Cremona Reduced-Eliminant Quotient
  Law (`laurentMonomial_reducedEliminant_quotient_law`: polynomial Cramer-quotient equations
  $(I^*)$, $(II^*)$, and $(III^*)$ across 100% of $\Phi \in \mathrm{Cr}_2(L)$), and general-field
  all-multiplicity polynomial-inverse blow-down exclusions for $\widetilde{\Psi}_m(U, V) =
  (U, V / U^m)$ ($m \ge 1$) whenever $m = 1 \lor v \mid u \lor \mathrm{IsCoprime}\ p\ q \lor
  \mathrm{IsCoprime}\ p\ v \lor \mathrm{IsCoprime}\ q\ v$
  (`not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityAffineBlowup_algClosed`,
  `not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityAffineBlowup`).
* `NegativeRowMonomialHelpers.lean` — Squarefree prime-power divisibility assembly
  (`pow_dvd_of_squarefree_irreducible_pow_dvd`), universal monomial inverse-Jacobian support for
  $R_2 = 1$ (`mul_X0_X1_numJac_monomial_one`,
  `irreducible_dvd_MF_of_dvd_numJac_monomial_one`), rational pullback and Wronskian linear-unit
  contradiction helpers (`symm_MF_and_R1F_of_R2_one`,
  `not_isUnit_Qgamma_of_k_zero_inv_sweepT2`,
  `not_isUnit_Qgamma_and_linear_W1_of_inv_sweepT2`), $\mathrm{PGL}_3$ boundary witnesses for
  $(1, 0, 0, 1)$ and $(0, 1, 1, 0)$, and symmetric prime-power divisibility forcing
  $R_{1,F} \mid Q_\gamma$ for $\deg u_0 = 0$ (`prime_pow_dvd_Qgamma_of_R2_one_deg_u0_zero`).
* `NegativeRowLaurentMonomialExclusion.lean` — Universal general-field descent for
  $\mathrm{GL}_2(\mathbb{Z})$ post-Cremona maps
  (`not_isPlanarKellerPair_of_algClosed_laurentMonomial`), **unconditional all-curve, all-velocity
  exclusions** for all negative-row and mixed-pole $\mathrm{GL}_2(\mathbb{Z})$ post-Cremona
  transformations ($R_2 = 1$ or $R_1 = 1$, i.e. $(\alpha_2 \le 0 \land \beta_2 \le 0 \land
  \alpha_2 \le \alpha_1 \land \beta_2 \le \beta_1) \lor (\alpha_1 \le 0 \land \beta_1 \le 0 \land
  \alpha_1 \le \alpha_2 \land \beta_1 \le \beta_2)$) and their full two-sided double cosets
  $\mathrm{Aut}(\mathbb{A}^2_K) \circ \Psi \circ \mathrm{Aff}_2(K)$ across 100% of
  $\Phi \in \mathrm{Cr}_2(K)$
  (`not_isPlanarKellerPair_of_arbitrary_preCremona_monomialR2One_algClosed`,
  `not_isPlanarKellerPair_of_arbitrary_preCremona_monomialR1One_algClosed`,
  `not_isPlanarKellerPair_of_arbitrary_preCremona_negativeRowLaurentMonomial`,
  `not_isPlanarKellerPair_of_arbitrary_preCremona_negativeRowLaurentMonomialWithFullAff`,
  `speyer_canonical_arbitrary_preCremona_negativeRowLaurentMonomialWithFullAff_exclusion`), and
  explicit degree-5 mixed-pole witness `not_isPlanarKellerPair_mixedPoleNegativeRow_example`
  ($\Psi^{-1}(u_1, u_2) = (u_1^2 u_2, u_1^{-3} u_2^{-2})$).
* `RationalFiberAffineDeJonquieresPullback.lean` — Universal inverse-Jacobian formula
  $\mathrm{numJac}(m(X_0), r_1(X_0), c_a X_1 + b(X_0)) = C(c_a(\alpha_0 \delta_0 - \beta_0 \gamma_0)) D(X_0)^2$
  (`numJac_rationalFiberAffineDeJonquieres`), shifted-fiber squarefreeness and coprimality
  (`squarefree_and_isRelPrime_shifted_fiber_ratdj`), exact rational pullback of $m(F_1)$ via
  Möbius inversion (`symm_MF_of_rationalFiberAffineDeJonquieres`), $\gamma = 0$ pullback
  contradiction helpers, and post-automorphism shear reduction to $\mathrm{PGL}_3(L)$ when
  $\deg D = 0$ (`not_isPlanarKellerPair_of_rationalDeJonquieres_deg_D_zero_algClosed`).
* `RationalFiberAffineDeJonquieresDegU0Zero.lean` — Unconditional $\deg u_0 = 0$ algebraic-closure
  exclusion across arbitrary root multiplicities of $D \in L[X] \setminus \{0\}$
  (`not_isPlanarKellerPair_of_rationalDeJonquieres_deg_u0_zero_algClosed`): 3-term ultrametric
  minimum valuation analysis forces $M_F = C c_M G_0^d$ and $Q_\gamma = C c_q G_0$ when $m_{uv} = 1$
  ($d \ge 3$), and constructs a univariate polynomial $P_G \in L[X]$ with $G_0 = C c_0 P_G(F_1)$
  ($D_1 G_0 = 0, D_1 W_1 = 0$) when $m_{uv} \ge 2$.
* `RationalFiberAffineDeJonquieresExclusion.lean` — Unconditional all-curve, all-velocity,
  arbitrary-multiplicity exclusion of all rational-inverse fiber-affine de Jonquières post-Cremona
  maps $\Psi^{-1}(u_1, u_2) = (((\alpha_0 u_1 + \beta_0) D(u_1)) / ((\gamma_0 u_1 + \delta_0) D(u_1)),\,
  (c_a u_2 + b(u_1)) / ((\gamma_0 u_1 + \delta_0) D(u_1)))$
  ($\alpha_0 \delta_0 - \beta_0 \gamma_0 \neq 0$, $c_a \neq 0$, $D \neq 0$,
  $\gamma_0 = 0 \lor \deg D = 0 \lor (\gamma_0 X + \delta_0) \mid D$) and their full two-sided
  double cosets $\mathrm{Aut}(\mathbb{A}^2_K) \circ \Psi \circ \mathrm{Aff}_2(K)$ across 100% of
  $\Phi \in \mathrm{Cr}_2(K)$ over arbitrary characteristic-zero fields $K$
  (`not_isPlanarKellerPair_of_arbitrary_preCremona_rationalFiberAffineDeJonquieres`,
  `not_isPlanarKellerPair_of_arbitrary_preCremona_rationalFiberAffineDeJonquieresWithFullAff`),
  unconditional $\mathrm{GL}_2(\mathbb{Z})$ polynomial fiber-multiplier exclusions for
  $\Psi(U, V) = (U, U^m V)$ and $\Psi'(U, V) = (U V^m, V)$ ($m \ge 0$) and their full double cosets
  (`not_isPlanarKellerPair_of_arbitrary_preCremona_polynomialFiberMultiplierMonomialWithFullAff`,
  `not_isPlanarKellerPair_of_arbitrary_preCremona_polynomialFiberMultiplierFirstCoordWithFullAff`),
  and non-squarefree witness `repeatedPoleRationalDeJonquieres_witness` ($D(X) = X^2(X + 1)^2$).
* `CremonaContractedFactor.lean` — Automatic denominator squarefreeness under unit `numJac`
  (`dvd_numJac_of_sq_dvd_denom`, `squarefree_denom_of_isUnit_numJac`), cubic common-factor scaling
  (`numJac_mul_common`), canonical two-sided Cremona base-change transfer
  (`twoSided_cremona_algClosed_transfer`), unconditional all-depth unit-`numJac` exclusion
  (`not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_isUnit_numJac`), and the Universal
  Projective Contraction Theorem (`Step A`: `cremona_finite_contraction_of_irreducible_dvd_numJac`,
  `cremona_projective_contraction_of_irreducible_dvd_numJac`).
* `AllDepthPolyInverseAndBranchContraction.lean` — Base-point pullback disjointness
  (`not_common_dvd_cremona_inverse_pullback_of_isPlanarKellerPair`), All-Depth Branch-Curve
  Contraction Theorem (`Step B1`: `allDepth_Qgamma_prime_contracts_to_branchCurve`), bivariate
  characteristic-zero `Squarefree` base-change (`isRelPrime_mvPoly_map_of_isRelPrime`,
  `squarefree_mvPoly_map_of_squarefree_charZero`), unconditional all-depth polynomial-inverse
  exclusions (`not_isPlanarKellerPair_of_allDepth_polyInverse_disjoint_branchCurve`,
  `not_isPlanarKellerPair_of_allDepth_polyInverse_squarefree_jacobian`), and explicit cross-fibration
  3-stage `monomial ∘ translation ∘ monomial` witness `crossFibrationThreeStagePolyInverseCremona`.
* `AlgebraicPicardObstruction.lean` — Elementary UFD Two-Value Picard Lemma on `K(x, y)`
  (`eq_C_pair_of_two_unit_linear_combinations`,
  `eq_algebraMap_of_two_unit_linear_combinations_frac`,
  `eq_algebraMap_of_omits_two_values_frac`), Universal Scylla–Charybdis Squared-Factor Pullback
  Obstruction (`isUnit_linear_comb_of_sq_dvd_squarefree_mul_pow`,
  `not_isPlanarKellerPair_of_two_squarefree_pullback_sq_dvd`), and unconditional all-pre-Cremona
  exclusion of the 3-stage `monomial ∘ polyAut ∘ monomial` adversarial map
  `titanThreeStageAdversarialCremona` (`not_isPlanarKellerPair_of_arbitrary_preCremona_titanThreeStagePost`).
* `UniversalTangentialContractionAndMultiplicity.lean` — Exact divisorial multiplicity preservation
  $\pi^k \mid P(F_1, F_2) \iff f^k \mid P$ under planar Keller pairs
  (`pow_dvd_aeval_iff_pow_dvd_of_irreducible_of_isPlanarKellerPair`), primitive-triple field
  extension invariance (`isPrimTriple_mvPoly_map`), quadratic `numJac` divisibility from tangential
  contractions (`sq_dvd_numJac_of_tangential_contraction`), All-Depth Second-Order Tangential
  Branch-Curve Contraction (`Step B2`: `allDepth_Qgamma_prime_secondOrder_tangential_contraction`),
  universal non-unitness of $Q_\gamma \cdot G_0^{\deg W_0 - (m_{uv} - 1)}$ and $Q_\gamma$ under
  `Squarefree M` (`not_isUnit_Qgamma_mul_G0_pow_universal`, `not_isUnit_Qgamma_of_squarefree_denom`),
  all-depth exclusions (`not_isPlanarKellerPair_of_allDepth_squarefree_denom_nonTangential`,
  `not_isPlanarKellerPair_of_allDepth_squarefree_denom_and_numJac`), and bivariate-pole multi-stage
  witness `twoStageInversionShiftInversionCremona` ($\tau \circ (+1, +1) \circ \tau$).
* `AllDepthSquarefreeNumJacAndPoleDichotomy.lean` — Universal quadratic `numJac` divisibility of
  multiple poles $h^2 \mid M \implies h^2 \mid \mathrm{numJac}(M, R_1, R_2)$ and automatic
  `Squarefree M` from `Squarefree (numJac M R₁ R₂)` across $\mathrm{Cr}_2(K)$
  (`sq_dvd_numJac_of_sq_dvd_denom_of_cremona`, `squarefree_denom_of_squarefree_numJac_of_cremona`),
  **unconditional zero-denominator-assumption all-depth `Squarefree (numJac M R₁ R₂)` two-sided
  Cremona exclusions**
  (`not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_squarefree_numJac`,
  `speyer_canonical_arbitrary_twoSided_cremona_squarefree_numJac_exclusion`), exact Wronskian upper
  bound and $n_{pq} = \max(\deg p, \deg q)$ degree law (`exact_wronskian_upper_and_npq_degree_laws`),
  universal $G_0$-prime congruence $\pi \mid Q_\gamma \iff \pi \mid G_2$
  (`allDepth_G0_prime_Qgamma_iff_G2`), the **All-Depth Projective Squared-`numJac` Dichotomy** across
  100% of $(\Phi, \Psi) \in \mathrm{Cr}_2(L) \times \mathrm{Cr}_2(L)$
  (`allDepth_twoSided_cremona_projective_squared_numJac_dichotomy`), and unconditional exclusion of
  the non-squarefree-denominator, non-squarefree-`numJac` multi-stage witness
  `obliqueDoublePoleCremona` ($M = (u_1 + u_2 + 1)^2$, $\mathrm{numJac} = -(u_1 + u_2 + 1)^2$) across
  all rectifiable non-collinear curves $(w, q(w))$
  (`not_isPlanarKellerPair_of_arbitrary_preCremona_obliqueDoublePolePost_rectifiable`).

### Target-Automorphism Invariance, Complete Radical Closure, Split-Fold Descent & Mixed Repeated-Pole Exclusion (`AllDepthRepeatedPoleAndPowerDescent.lean`)

- **Target `Aut(𝔸²_K)` Post-Composition Invariance (`exists_jacobianBracket_algEquiv_eq_C`, `isPlanarKellerPair_aeval_algEquiv_iff`)**: proves `[Θ(X 0), Θ(X 1)] = C c` (`c ≠ 0`) for every `Θ ∈ Aut(K[u₁, u₂])`, so stripping or attaching any outermost polynomial automorphism preserves `IsPlanarKellerPair` unconditionally.
- **Complete Radical Closure & Univariate Polynomial Denominator Descent (`exists_aeval_of_pow_eq_C_mul_aeval`, `pow_mem_kellerSubfield_imp_mem`, `keller_automorphism_of_kummer_generator`, `exists_denom_eq_aeval_of_univariate_poly_eval_mem_kellerSubfield`)**: generalizes Wang's quadratic radical closure (`b = 2`) to **every** degree `b ≥ 1` (`g₀ ^ b ∈ K(F₁, F₂) → g₀ ∈ K(F₁, F₂)` over any `[Field K] [CharZero K]`), and proves that `P(p / q) ∈ K(F₁, F₂)` (`deg P ≥ 1`, `IsRelPrime p q`) forces `q ∈ K[F₁, F₂]`.
- **Two-Sided Cremona Split-Fold Identity for All Cusp/Monomial Curves `(w^a, w^b)` (`cuspSplitFoldPoly`, `cuspSplitFoldPoly_natDegree`, `cuspSplitFoldPoly_aeval_eq`)**: reduces `(w^a, w^b)` (`1 ≤ a < b`) across `Cr₂(K) × Cr₂(K)` to the degree-`b` univariate fold polynomial `P_{a,b}(S) = S^(b-a) (b - (b-a) S)^a` evaluated at `S = w^a / T₁` (`P_{a,b}(S) = a^a T₂^a / T₁^b`). *Literature boundary note*: for generic degree `b = 3` (including Speyer's specific example curves `(w, w³)` and `(w², w³)`) and `b = 4`, topological/analytic exclusions over `ℂ` are classically known via S. Yu. Orevkov (*Math. USSR-Izv.* 29 (1987), 587–596) and A. V. Domrina (*Izv. Math.* 64 (2000), 1–33), whereas general curves `(p(w), q(w))` and higher cusp curves `(w^a, w^b)` with `b ≥ 5` realize arbitrarily high generic degrees `b ≥ 5` outside Orevkov (`d = 3`), Domrina (`d = 4`), Moh (`deg ≤ 100`), and Gao (`arXiv:2608.00222v2`, depth-1).
- **All-Depth Mixed Finite-Contraction & Multiple-Pole Exclusion (`not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_mixed_sqPole_degUZero`)**: eliminates arbitrary-depth `(φ, Ψ) ∈ Cr₂(K) × Cr₂(K)` across all non-collinear curves with `deg u = 0` whenever `numJac M R₁ R₂ ∣ S_fin * M ^ N` (`Squarefree S_fin`) and `M = M_sf * M_rep` (`Squarefree M_sf`, `IsRelPrime M_rep R₁`).

### All-Depth Arbitrary-Degree Cusp Split-Fold Valuation Balance & Common-Pole Barrier (`AllDepthCuspSplitFoldAndPoleBarrier.lean`)

- **All-Depth Cusp Valuation Balance Law (`cusp_allDepth_valuation_balance`)**: With **zero** assumptions on `numJac` or `M`, for any coprime cusp curve `(w^a, w^b)` (`1 ≤ a < b`) and any arbitrary-depth `(φ, Ψ) ∈ Cr₂(L) × Cr₂(L)` with inverse `(R₁/M, R₂/M)`, pulling back the cross-multiplied split-fold identity `p_S^(b-a) (b q_S - (b-a) p_S)^a R₁(F)^b = a^a R₂(F)^a M(F)^(b-a) q_S^b` via Keller unramifiedness forces `(b - a) e_p + a e_l + b r = a s + (b - a) m + b e_q` (with at most one of `e_p, e_l, e_q` nonzero) for **every** irreducible `P ∈ L[u₁, u₂]` with exact multiplicities `(m, r, s) = (v_P(M), v_P(R₁), v_P(R₂))`.
- **Unconditional Modular Pole-Order & Origin-Contraction Obstructions (`cusp_allDepth_common_pole_R1_modular_obstruction`, `cusp_allDepth_common_pole_R1_min_order_lower_bound`, `cusp_allDepth_common_R1_R2_modular_obstruction`)**: Forces `P^(min(a, b - a) + 1) ∣ M` for every irreducible common factor `P` of `M` and `R₁`, and imposes the dual modular congruence on `(v_P(R₁), v_P(R₂))` for every irreducible common factor `P` of `R₁` and `R₂` — removing the `IsRelPrime M R₁` hypothesis without any assumption on `numJac`.
- **All-Depth Arbitrary-Degree Cusp Exclusion Without `IsRelPrime M R₁` (`not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_cusp_boundedPoleOrder`)**: Eliminates **all** coprime cusp curves `(w^a, w^b)` (`2 ≤ a`, `a + 2 ≤ b`, realizing all degrees `b ≥ 5` beyond Orevkov/Domrina) and **all** arbitrary-depth `(φ, Ψ) ∈ Cr₂(K) × Cr₂(K)` with `numJac M R₁ R₂ ∣ S_fin * M ^ N` (`Squarefree S_fin`) and no common `(M, R₁)` pole factor of multiplicity `≥ min(a, b - a) + 1` over `AlgebraicClosure K`.
- **Concrete Multi-Stage Separation Witness (`doublePoleCommonR1Cremona`, `doublePoleCommonR1Cremona_witness`, `not_isPlanarKellerPair_of_arbitrary_preCremona_doublePoleCommonR1Post_cusp`)**: Explicit multi-stage Cremona map `Ψ⁻¹(u₁, u₂) = (u₁ u₂ + 1, u₁ + 1/(u₁ u₂ + 1)²)` with `M = (u₁ u₂ + 1)² ∣ R₁ = (u₁ u₂ + 1)³` (violating `Squarefree M`, `Squarefree numJac`, `numJac ∣ M^N`, and `IsRelPrime M R₁` simultaneously), unconditionally excluded across all coprime cusp curves `(w^a, w^b)` (`2 ≤ a`, `a + 2 ≤ b`) and all arbitrary-depth `φ ∈ Cr₂(K)`.

### Zero-`numJac` All-Depth Two-Sided Cremona Exclusion for Arbitrary-Degree Cusp Curves (`AllDepthZeroNumJacCuspExclusion.lean`)

- **Zero-`numJac` Multiplicity-Bounded Exclusion Directly Over Any Field `L` (`not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_cusp_zeroNumJac_field`)**: With **zero** hypotheses on `numJac M R₁ R₂` (allowing arbitrarily high-multiplicity repeated Jacobian factors contracting onto the branch curve), **zero** `IsRelPrime M R₁` hypothesis, and **without passing to `AlgebraicClosure`**, eliminates every coprime cusp curve `(w^a, w^b)` (`1 ≤ a < b`, realizing all generic degrees `b ≥ 5` beyond Orevkov/Domrina) against every arbitrary-depth `(φ, Ψ) ∈ Cr₂(L) × Cr₂(L)` whose reduced inverse `(R₁/M, R₂/M)` has no irreducible `P ∈ L[u₁, u₂]` dividing `R₂` to order `≥ b - a` or `M` to order `≥ min(a, b - a + 1)`.
- **Zero-`numJac` Polynomial-Inverse & Squarefree-Pole Corollaries (`not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_cusp_polyInverse_squarefreeR2`, `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_cusp_squarefreeM_squarefreeR2`)**: Unconditionally eliminates all arbitrary-depth polynomial-inverse `Ψ⁻¹ = (R₁, R₂)` with `Squarefree R₂` (`1 ≤ a`, `a + 2 ≤ b`, zero hypotheses on `[R₁, R₂]` or `R₁`) and all arbitrary-depth `(φ, Ψ)` with `Squarefree M` and `Squarefree R₂` (`2 ≤ a`, `a + 2 ≤ b`, zero hypotheses on `numJac` or `IsRelPrime M R₁`).
- **Concrete High-Multiplicity Branch-Contracting Witness (`branchContractingHighMultPolyInvCremona`, `branchContractingHighMultPolyInvCremona_witness`, `not_isPlanarKellerPair_of_arbitrary_preCremona_branchContractingHighMultPolyInvPost_cusp`)**: Explicit multi-stage polynomial-inverse Cremona map `Ψ⁻¹(u₁, u₂) = (u₁ u₂² + 1, u₁ u₂³ + 1)` with `M = 1`, `numJac = u₁ u₂⁴` (multiplicity 4), and `u₂ = 0` contracting to `(1, 1)` on `x₂^a = x₁^b` for every `(a, b)` — violating every prior squarefree-`numJac`, disjoint-branch-curve, and `numJac ∣ S_fin * M^N` theorem simultaneously — unconditionally excluded across all coprime `(w^a, w^b)` (`1 ≤ a`, `a + 2 ≤ b`) and all arbitrary-depth `φ ∈ Cr₂(K)`.

### General-Curve Infinity/Contact Divisibility, Tangent-Pencil `numJac` Multiplicity, Non-Concurrent Inflection Pigeonhole & Intrinsic Wronskian Exclusions (`AllDepthGeneralCurveDivisibility.lean`, `AllDepthTangentPencilMultiplicity.lean`, `AllDepthIntrinsicInflectionExclusion.lean`)

- **Universal Infinity Pole Law & Finite Contact-Order Divisibility (`generalCurve_infinity_pole_pow_dvd`, `generalCurve_contact_order_pow_dvd`, `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_generalCurve_twoPoints`)**: Proves `q_w ^ deg(p) ∣ M(F₁, F₂)` (`1 ≤ deg(p) < deg(q)`) and `(p_w - c q_w)^(m_q - m_p) ∣ L_c(R₁, R₂, M)(F₁, F₂)` for arbitrary non-collinear polynomial curves `(p(w), q(w))`, yielding zero-`M`, zero-`numJac` two-inflection all-depth exclusions witnessed on `(w, 3 w⁵ - 10 w³)` against `arbitraryPoleOrderShearCremona K k` (`M = (u₁ + u₂²)^k`).
- **`3 × 3` Wronskian-Jacobian Invariance, Full `P^k ∣ numJac` Upgrade & Non-Concurrent Inflection Pigeonhole (`numJac_linear_comb_three`, `cremona_pow_dvd_numJac_and_contraction_of_pow_dvd_linear_comb`, `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_nonconcurrent_inflectionTangents`)**: Upgrades `P^k ∣ (a₀ M + a₁ R₁ + a₂ R₂)` (`k ≥ 2`) to full `P^k ∣ numJac M R₁ R₂` with center-line incidence `a₀ c₀ + a₁ c₁ + a₂ c₂ = 0`, and unconditionally excludes 100% of `(Φ, Ψ) ∈ Cr₂(L)^2` with `numJac` supported on `≤ s` prime factors whenever `(p, q)` has `N ≥ 2 s + 2` pairwise non-concurrent inflection tangents (witnessed on `(w, 2 w⁶ - 18 w⁵ + 55 w⁴ - 60 w³)` and `inflectionTangentPoleCremona K k`).
- **Intrinsic Wronskian Factor Exclusion Over Arbitrary `[Field K] [CharZero K]` (`immersed_wronskian_pow_dvd_tangent_taylor`, `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_intrinsic_wronskian_factor`, `twoFactorDoublePoleCremona_witness`)**: Extracts tangent contact excess `r + 1` directly from `(X - C c)^r ∣ (p' q'' - q' p'')` and `p'(c) ≠ 0`, and excludes 100% of primitive `(Φ, Ψ) ∈ Cr₂(K)^2` with `¬ P^(r+1) ∣ numJac M R₁ R₂` whenever a non-single-root factor `g ∈ K[X]` (`IsRelPrime p' g`) satisfies `g^r ∣ (p' q'' - q' p'')` — requiring zero `K`-rational inflections and allowing unbounded `s` and multiple poles (`r ≥ 2`), witnessed on `(w, w⁶ + 5 w⁴ + 15 w²)` (`q'' = 30(w² + 1)²`) against `twoFactorDoublePoleCremona K` (`M = (u₁ + 1)² u₂`, `numJac = u₂(u₁ + 1)²`, `s = 2`).
- **Plücker Dual Inflection Defect Barrier & All-`s` Irrational-Inflection Binomial Exclusion (`AllDepthPluckerInflectionBarrier.lean`, `AllDepthArbitraryFactorBinomialExclusion.lean`)**: Proves full `GL₂`-symmetric immersed contact (`p'(c) ≠ 0 ∨ q'(c) ≠ 0`), Plücker's universal class bound `deg F ≤ deg W_{pq} + 2`, and `exists_primeSupport_finset_card_le_totalDegree` — unconditionally excluding 100% of immersed curves with `Squarefree W_{pq}` and `deg W_{pq} ≥ 5` (including 100% of degree-`≥ 7` graph curves `(w, q(w))` with `Squarefree q''`) against all geometric-prime-power-`numJac` Cremona maps of arbitrary multiplicity, and excluding 100% of `(Φ, Ψ) ∈ Cr₂(K)^2` with `numJac M R₁ R₂ ∣ C κ * A^E` (`A.totalDegree ≤ s`, arbitrary `s`, arbitrary exponent `E`, arbitrary pole order of `M`) on `(w, w^d + a w²)` (`a ∈ Kˣ`, `d ≥ 2 s + 4`), witnessed for all `k ≥ 1` simultaneously on `(w, w⁸ + w²)` against `twoFactorArbitraryExponentCremona K k` (`M = (u₁ + 1)^(k+1) u₂`, `numJac = u₂(u₁ + 1)^(2k)`, `s = 2`).
- **Uncontracted Inflection Fibers & 100% Arbitrary-Depth Post-Cremona (`∀ Ψ ∈ Cr₂(K)`) Exclusions (`AllDepthArbitraryPostCremonaExclusion.lean`)**: Extracts primitive `(M, R₁, R₂)` for `Ψ.symm` internally (`exists_primTriple_cremona_inv`) and proves `not_isPlanarKellerPair_of_uncontracted_inflection_fiber_arbitrary_postCremona` (zero hypotheses on `Ψ`), `not_isPlanarKellerPair_of_boundedPreSupportWithAut_arbitrary_postCremona` (`B * numJac B A₁ A₂ ∣ C κ * G^E`, `G.totalDegree ≤ r`, `deg g ≥ r + 2`, covering 100% of degree-`≥ r + 4` graph curves `(w, q(w))` with `Squarefree q''` and arbitrary `Θ ∈ Aut(K[x, y])`), and `not_isPlanarKellerPair_of_oddJacobianObliqueArbitraryOrderPre_arbitrary_postCremona` (excluding the infinite arbitrary-order odd-Jacobian oblique Case B2 family `oddJacobianObliqueArbitraryOrderB2Cremona K k` for all `k : ℕ` against 100% of `Ψ ∈ Cr₂(K)` across all immersed curves with `deg W_{pq} ≥ 1`, including 100% of degree-`≥ 3` graph curves `(w, q(w))`).
