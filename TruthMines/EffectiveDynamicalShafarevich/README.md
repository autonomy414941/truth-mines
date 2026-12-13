# Effective Dynamical Shafarevich and Minimal Resultant / Critical Discriminant Bounds (`TruthMines.EffectiveDynamicalShafarevich`)

This package establishes pure-kernel Lean 4 effective Weil height bounds, constructive Northcott
finiteness theorems, and logarithmic minimal-invariant bounds in arithmetic dynamics over
bounded-degree algebraic number fields $[K : \mathbb{Q}] \le d_{\max}$:

1. **Higher-Dimensional Dynamical Shafarevich on $\mathbb{P}^N_K$ ($N \ge 1, d \ge 2$)**:
   Formalizes Juul–Krieger–Looper–Mavraki triples $(F, X, Y)$ (*Proc. Amer. Math. Soc.* **153**(8),
   May 2025, Definition 1.8 & Theorem 1.9; $F(Y) \subseteq X$ without requiring forward-invariance
   $F(X) \subseteq X$, $Y$ not contained in any degree-$2d$ hypersurface), proves an explicit
   class-number-free and regulator-free polynomial Weil height bound over the Galois field of
   definition $L = K(X)$ ($[L : K] \le n!$, unramified outside $S$) for all $(N, d)$, descends the
   height bound to a $K$-rational $\mathrm{PGL}_{N+1}(K)$-model whenever $\gcd(d - 1, N + 1) = 1$
   or an $(N + 1)$-coprime Galois-stable orbit exists, and proves JKLM Lemma 2.5 Galois-cocycle
   fiber descent over $K$ (`jklm_same_fiber_pgl_conjugate_over_K`) for all $(N, d)$.
2. **Portrait & Ramified Jet Shafarevich and Silverman Minimal Resultant on $\mathbb{P}^1_K$ ($d \ge 2$)**:
   Proves corank-$1$ rigidity of directional ramified jet systems on $\mathbb{P}^1$ whenever
   $\sum_a e_a \ge 2d + 1$ and $\mathrm{homogResultant}(F) \ne 0$, formalizes Silverman's
   degree-normalized logarithmic minimal dynamical resultant (`dynamicalLogMinResultant`), and
   bounds both the $\mathcal{O}_K$-integral $\mathrm{PGL}_2(K)$-model height and
   `dynamicalLogMinResultant F` by $C_{\mathrm{res}} |\mathrm{discr}(K)|^{n! + \varepsilon}
   (\prod_{v \in S} N(v))^{n! - 1 + \varepsilon}$ in terms of the portrait or critical+branch
   bad-reduction set $S$ (over $K$ when $\gcd(d - 1, 2) = 1$ or an odd Galois-stable orbit exists,
   and over $L$ for all $d \ge 2$).
3. **Effective Petsche Cubic Shafarevich ($d = 3$) & Intrinsic Radical-Norm Bound on `petscheLogMinCritDiscr`**:
   Formalizes Clayton Petsche's exact standard-form cubic family $\mathcal{F}_{3,\lambda}(K)$
   ($\lambda \in K^\times$, monic cubic numerator $A$, quadratic denominator $B$, conditions
   **(F1)–(F4)** including **(F3)** $2 \lambda a_2 = (3 - \lambda) b_1$ and exact Wronskian
   $W_{A,B} = B A' - A B'$), $\mathrm{Aut}^\infty(\mathbb{P}^1_K)$-conjugation, Petsche's
   **critically separable good reduction** (requiring separability of critical points **only**,
   with no condition on critical values), and Petsche's minimal critical discriminant
   $\Delta(\phi) = \prod_{v \notin S_\lambda} \mathfrak{p}_v^{\delta_v(\phi)}$ (*Compos. Math.*
   **148**(6), 2012, Theorem 1 & §6). Proves an effective centered
   $\mathrm{Aut}^\infty(\mathbb{P}^1_K)$-model height bound (yielding a constructive Northcott
   proof of Petsche's Theorem 1 for $d = 3$) and an intrinsic radical-norm bound on the
   logarithmic minimal critical discriminant
   $$\frac{1}{[K : \mathbb{Q}]} \log \mathfrak{N}_{K/\mathbb{Q}}(\Delta(\phi))
     = \mathrm{petscheLogMinCritDiscr}(\phi)
     \le C_{\mathrm{pet}}(d_{\max}, \varepsilon) \cdot |\mathrm{discr}(K)|^{24 + \varepsilon}
       \cdot \exp((46 + 2\varepsilon) d_{\max} h(\lambda))
       \cdot \mathfrak{N}_{K/\mathbb{Q}}(\mathfrak{R}(\Delta(\phi)))^{23 + \varepsilon}$$
   in terms of $\phi$'s own bad-reduction radical
   $\mathfrak{N}_{K/\mathbb{Q}}(\mathfrak{R}(\Delta(\phi))) =
   \prod_{v \in \mathrm{petscheCritSepBadPlaces}(\phi)} N(v)$. (Note the logarithmic scale on the
   left-hand side: this bounds $\log \mathfrak{N}_{K/\mathbb{Q}}(\Delta(\phi))$ polynomially in
   the radical norm $\mathfrak{N}_{K/\mathbb{Q}}(\mathfrak{R}(\Delta(\phi)))$, analogous to von
   Känel's 2014 effective Shafarevich bound for hyperelliptic minimal discriminants, whereas
   Petsche's open Conjecture 1 asks for a bound linear in
   $\log \mathfrak{N}_{K/\mathbb{Q}}(\mathfrak{R}(\Delta(\phi)))$ with slope $12 + \varepsilon$.)

All theorems compile in pure-kernel Lean 4 (`propext`, `Classical.choice`, `Quot.sound` only; zero
`sorry`, zero `native_decide`, zero custom axioms).

## Novelty & Quantitative Comparison With External Literature

### Why Effective Dynamical Shafarevich Is Not a Routine Corollary of Classical $S$-Unit Bounds

While Coates (1970), Brumer–Kramer (1994), and von Känel (*J. Théor. Nombres Bordeaux* **26**(2),
2014, Theorem (i)) established effective Shafarevich height bounds for elliptic and hyperelliptic
curves, the corresponding dynamical Shafarevich theorems—Szpiro–Tucker (*Pure Appl. Math. Q.*
**4**(3), 2008), Petsche (*Compos. Math.* **148**(6), 2012, Theorem 1), Szpiro–West (*J. Number
Theory* **170**, 2017, Theorem 1.8), Silverman (*Pacific J. Math.* **295**(1), 2018, Theorem 1(a)),
and Juul–Krieger–Looper–Mavraki (*Proc. Amer. Math. Soc.* **153**(8), May 2025, Theorem 1.9)—are
all purely qualitative. Turning cross-ratio $S$-unit bounds into effective $K$-rational model and
minimal-invariant bounds requires overcoming three non-trivial dynamical obstacles beyond the
$S$-unit equation itself, and yields strictly sharper dependence on $S$ than classical Baker–Győry–Yu
discriminant-form reductions:

1. **Effective Projective-to-Linear Galois Cocycle Descent & Elimination of `Assumption PID`
   (`ProjectiveGoodReductionAndHilbert90.lean`, `HigherDimDynamicalShafarevich.lean`)**:
   Bounding cross-ratios of a projective configuration $Q$ only bounds a model after conjugating
   into an $L$-rational frame ($L = K(Q)$, $[L : K] \le n!$), where the Galois action produces a
   projective $1$-cocycle $[\sigma \mapsto M_\sigma] \in H^1(\mathrm{Gal}(L/K), \mathrm{PGL}_{N+1}(L))$.
   Descending back to $\mathrm{PGL}_{N+1}(K)$ with controlled Weil height requires:
   (a) an effective small-height primitive element theorem (`exists_small_height_primitive_element`)
   and explicit Galois-averaged Cramer–Vandermonde Speiser–Hilbert Theorem 90 matrix
   (`effective_hilbert90_gl`);
   (b) Bézout $2$-cocycle elimination via map homogeneity $d - 1$ or a Galois-stable orbit
   (`bezout_hilbert90_gl_descent`), together with a formalization of JKLM Lemma 2.5 fiber descent
   (`jklm_same_fiber_pgl_conjugate_over_K`); and
   (c) Minkowski geometry-of-numbers global projective scaling
   (`exists_integral_projective_scale_height_le`), eliminating JKLM's `Assumption PID` (p. 6)
   without introducing class-group coset representatives.
2. **Algebraic Corank-$1$ Rigidity for Degree-$2d$ Hypersurface Non-Containment & Ramified Jets
   (`jklm_hypersurface_noncontainment_corank_one`, `p1_ramified_jet_corank_one`)**:
   Module 2 derives collinearity corank $1$ directly from basepoint-freeness over `AlgebraicClosure E`
   and degree-$2d$ hypersurface non-containment via UFD greatest-common-divisor extraction in
   $E[X_0, \dots, X_N]$, and Module 3 proves directional jet-system corank $1$ on $\mathbb{P}^1$
   whenever $\sum_a e_a \ge 2d + 1$, feeding both into explicit Cramer minor height bounds.
3. **Bypassing $\mathrm{Cl}_S(K)$ / $\mathcal{O}_S^\times$ Cosets and the $\overline{K}$ Catalan
   Wronskian Fibre on $\mathcal{F}_{3,\lambda}(K)$ (`PetscheCubicCriticalDiscriminant.lean`)**:
   Petsche's proof of Theorem 1 (2012, §4, Lemma 10 & Proposition 11) embeds
   $\mathcal{F}_{d,\lambda}(K) / \mathrm{Aut}^\infty(\mathbb{P}^1_K)$ into $\mathrm{PGL}_2(\mathcal{O}_S)$-orbits
   of binary forms of degree $2d - 2$ using non-constructive coset representatives of
   $\mathrm{Cl}_S(K)$ and $\mathcal{O}_S^\times / (\mathcal{O}_S^\times)^{(2d-2)(2d-3)}$, then
   inverts the finite Catalan-$d$ Wronskian map over $\overline{K}$. Plugging Győry–Yu's effective
   $S$-unit and discriminant-form bounds (*Acta Arith.* **123**(1), 2006, Theorems 1–3) into that
   reduction incurs $(16 e [M:\mathbb{Q}])^{10 |S_M|} |S_M|^{2|S_M| + 3} P R_{S_M}$ (carrying the
   Baker–Wüstholz $|S|^{2|S|}$ factor and $S$-regulator / $S$-class-group overhead). Instead,
   Module 4 applies weighted Minkowski depressed-quartic scaling
   (`exists_scaled_depressed_quartic_height_le`), Alpöge's sub-exponential $abc$ 3-root invariant
   bound (`depressed_projective_invariants_height_bound` at $n = 4, m_4 = 24$), and an explicit
   **Catalan-$2$ monic $\mathcal{O}_K$-integral quadratic syzygy** $a_1^2 + c_2 a_1 - 3 c_0 = 0$
   (`catalan_quadratic_syzygies`, `quadratic_root_integrality_and_height_le`) directly over $K$,
   yielding fixed-exponent dependence $\mathfrak{N}_{K/\mathbb{Q}}(\mathfrak{R}(\Delta(\phi)))^{23 + \varepsilon}$
   with no dependence on $|S|$, $h_K$, $h_S$, or $R_K$.
4. **Distinction Between Silverman's Minimal Resultant and Szpiro–Tepper–Williams' Critical Conductor**:
   As shown by Szpiro–Tepper–Williams (*Publ. Mat.* **58**(2), 2014, Example 5.11, p. 424),
   Silverman's minimal dynamical resultant (`dynamicalLogMinResultant F`) cannot be bounded in
   terms of ordinary bad-reduction places (`dynamicalBadPlaces F`) alone; STW Conjecture 6.2
   formulates its linear conjecture in terms of a critical conductor. Module 3 bounds
   `dynamicalLogMinResultant F` in terms of portrait or critical+branch good-reduction primes $S$,
   while Module 4 bounds Petsche's `petscheLogMinCritDiscr φ` in terms of $\phi$'s intrinsic
   critically separable bad places `petscheCritSepBadPlaces φ`.

## Audit Against the December 12, 2026 `openai/math` Release

A preflight check against `https://github.com/openai/math` (commit `0a7d702ba7`, December 12, 2026;
Families 382–384) confirms disjoint scope: Family 382 treats transcendence, Family 383 treats
curve/variety Diophantine approximation (triple-exponential `EffectiveABC`, `TruncatedVojta`,
`strong_bombieri_lang`, `EffectiveZilberPink`), and Family 384 treats `ERH`. None of Families
382–384 formalizes projective dynamical morphisms, JKLM hypersurface rigidity, Speiser–Hilbert 90
$\mathrm{PGL}_{N+1}$ descent, `dynamicalLogMinResultant`, or Petsche's $\mathcal{F}_{3,\lambda}(K)$
and `petscheLogMinCritDiscr`.

## Claim-to-Lean Parity Table

| Mathematical Claim | Module | Exact Lean Declaration |
|---|---|---|
| Galois field of definition $L / K$ ($[L : K] \le n!$, unramified outside $S$, explicit Serre discriminant bound) and normalized frame cross-ratio Weil height bound on $\mathbb{P}^N$ | `ProjectiveGoodReductionAndHilbert90.lean` | `exists_galois_field_of_definition_and_normalized_frame_bound` |
| Effective small-height primitive element theorem and effective Speiser–Hilbert Theorem 90 in $\mathrm{GL}_{N+1}(L/K)$ | `ProjectiveGoodReductionAndHilbert90.lean` | `exists_small_height_primitive_element`, `effective_hilbert90_gl` |
| Class-number-free and regulator-free Minkowski global $\mathcal{O}_K$-integral projective scaling | `ProjectiveGoodReductionAndHilbert90.lean` | `exists_integral_projective_scale_height_le` |
| JKLM degree-$2d$ hypersurface non-containment implies `F.coeffVec ≠ 0` and collinearity corank $1$ | `HigherDimDynamicalShafarevich.lean` | `jklm_hypersurface_noncontainment_corank_one` |
| Effective $K$-rational Dynamical Shafarevich height bound and Northcott finiteness for JKLM triples $(F, X, Y)$ under $\gcd(d - 1, N + 1) = 1$ or an $(N + 1)$-coprime Galois-stable orbit | `HigherDimDynamicalShafarevich.lean` | `higher_dim_effective_dynamical_shafarevich`, `jklm_higher_dim_effective_dynamical_shafarevich_coprime`, `finite_pgl_conjugacy_classes_higher_dim_dynamical_shafarevich` |
| Parity-free and coprimality-free Galois-field $L$-model polynomial height bound and JKLM Lemma 2.5 Galois-cocycle fiber descent over $K$ | `HigherDimDynamicalShafarevich.lean` | `unconditional_galois_field_jklm_dynamical_shafarevich`, `jklm_same_fiber_pgl_conjugate_over_K` |
| Homogeneous binary Sylvester resultant non-vanishing criterion, $\mathrm{PGL}_2(K)$-invariance, and Silverman's logarithmic minimal dynamical resultant | `PortraitAndMinimalResultantShafarevich.lean` | `homogResultant_ne_zero_iff_no_common_root`, `dynamicalLogMinResultant`, `dynamicalLogMinResultant_pglConjEquiv` |
| Corank-$1$ rigidity of ramified directional jet systems on $\mathbb{P}^1$ ($\sum_a e_a \ge 2d + 1$) and portrait / critical+branch Shafarevich & minimal resultant bounds (coprime $K$-descent and general $L$-model) | `PortraitAndMinimalResultantShafarevich.lean` | `p1_ramified_jet_corank_one`, `portrait_and_differential_good_reduction_effective_shafarevich_and_minimal_resultant`, `unconditional_galois_field_portrait_and_differential_shafarevich` |
| Petsche's standard-form cubic family $\mathcal{F}_{3,\lambda}(K)$ (**F1–F4**), $\mathrm{Aut}^\infty(\mathbb{P}^1_K)$-action, Proposition 4(b) scaling $\Delta_{A^\sigma, B^\sigma} = \alpha^{12}\Delta_{A,B}$, critically separable good reduction (critical points only), and minimal critical discriminant | `PetscheCubicCriticalDiscriminant.lean` | `PetscheCubicMap`, `PetscheCubicMap.smul_critDiscr`, `PetscheCubicMap.HasCriticallySeparableGoodReductionOutside`, `PetscheCubicMap.petscheCritSepBadPlaces`, `PetscheCubicMap.petscheLogMinCritDiscr` |
| Weighted Minkowski depressed quartic Wronskian scaling and Catalan-$2$ quadratic syzygy integrality/height bound | `PetscheCubicCriticalDiscriminant.lean` | `exists_scaled_depressed_quartic_height_le`, `PetscheCubicMap.catalan_quadratic_syzygies`, `quadratic_root_integrality_and_height_le` |
| Effective Petsche cubic Shafarevich theorem, Northcott finiteness of $\mathrm{Aut}^\infty(\mathbb{P}^1_K)$-isomorphism classes (Theorem 1 for $d = 3$), and intrinsic radical-norm bound on `petscheLogMinCritDiscr` | `PetscheCubicCriticalDiscriminant.lean` | `petsche_cubic_effective_shafarevich`, `finite_autInf_isom_classes_petsche_cubic`, `petsche_cubic_logMinCritDiscr_bound` |
| Concrete machine-checked $\mathbb{Q}$-witnesses for **(F3)**-compliant Petsche cubic maps ($\lambda = 2, A = X^3 - 3X, B = 2X^2 + 1$) and non-forward-invariant JKLM triples ($F = (X_0^2, X_1^2)$) | `Questions.lean` | `petscheCubicWitness_nonvacuous`, `jklmWitness_nonvacuous` |
| Settled and open frontier `@[open_question]` declarations | `Questions.lean` | `HigherDimEffectiveDynamicalShafarevich`, `UnconditionalGaloisFieldJKLMDynamicalShafarevich`, `PortraitAndDifferentialEffectiveShafarevichAndMinimalResultant`, `PetscheCubicEffectiveShafarevichAndMinimalCritDiscr`, `PetscheCubicLinearCriticalDiscriminantConjecture` |
