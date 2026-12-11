---
status: active
summary: Pure-kernel Lean 4 proof of the full Steinitz structure theorem over Dedekind domains, non-free projective GlobalSections quotient and GL_n(E) frame-change identities, Scheme.{0} HasValue / integral-mass comparisons, and the fixed-coordinate detDegree frame-change theorem in Alpöge's BogomolovMiyaokaYau.lean.
---

# Steinitz `GlobalSections` quotient laws and `detDegree` frame change in `BogomolovMiyaokaYau`

Checked on 2026-12-11. This note records the pure-kernel Lean 4 formalization in
`TruthMines.BmySteinitzGlobalSectionsAndDetDegree` advancing the `GlobalSections`,
`wedgeIndex`, `wedgeNorm`, and `detDegree` clauses of `DegreeIdentities` in Levent Alpöge's
December 7, 2026 `BogomolovMiyaokaYau.lean` (lines 88–211).

## Machine-verified theorems (`TruthMines/BmySteinitzGlobalSectionsAndDetDegree/`)

1. **Full Steinitz structure theorem and non-free projective `wedgeIndex` rational frame change (`SteinitzStructureAndProjectiveWedgeChange.lean`).**
   - Over any Dedekind domain $R$ with fraction field $E$, every finitely generated $R$-submodule $M \subset V$ of an $E$-vector space $V$ satisfies $\operatorname{finrank}_R M = \operatorname{finrank}_E(\operatorname{Span}_E M)$ (`submodule_finrank_eq_span_finrank`) and, whenever $\operatorname{finrank}_R M = m + 1$, admits a nonzero ideal $I \triangleleft R$ ($I \ne \perp$) and an $R$-linear isomorphism $M \simeq_R R^m \oplus I$ (`exists_steinitz_decomp_of_finrank`), proved via fractional-ideal invertibility splitting (`dedekind_ideal_split_surjective`) and coprime ideal-class absorption $I \oplus J \simeq_R R \oplus I' J$ (`dedekind_exists_coprime_iso_ideal`, `steinitz_ideal_prod_equiv`).
   - Transporting `steinitzExteriorPowerTopEquiv` ($\bigwedge^{m+1}_R(R^m \oplus I) \simeq_R I$) across $M \simeq_R R^m \oplus I$ via `exteriorPowerLinearEquiv` proves `nonfree_submodule_wedgeIndex_and_frame_change`: over **every** number field $E$ (of arbitrary class number $h_E \ge 1$), for every finitely generated $\mathcal{O}_E$-submodule $M \subset V$ of rank $n \ge 0$ and any two $\mathcal{O}_E$-linearly independent frames $\xi, \xi' : \operatorname{Fin} n \to M$, $\operatorname{wedgeIndex}(\mathcal{O}_E, \xi) = \#(M / \operatorname{Span}_{\mathcal{O}_E}(\xi)) \ne 0$, and the invertible transition matrix $T \in \operatorname{GL}_n(E)$ ($\xi'_j = \sum_k T_{j,k} \xi_k$) satisfies
     $$\operatorname{wedgeIndex}(\mathcal{O}_E, \xi') = \Bigl(\prod_{\sigma : E \hookrightarrow \mathbb{C}} \|\sigma(\det T)\|\Bigr) \cdot \operatorname{wedgeIndex}(\mathcal{O}_E, \xi),$$
     with the Steinitz ideal-class norm $N(I)$ cancelling identically between $\xi$ and $\xi'$.

2. **`Scheme.{0}` `HasValue` calculus and `integral` vs `SmoothCurve.mass` (`GlobalSectionsAndDetDegreeFrameChange.lean`).**
   - On any integral scheme $X : \mathsf{Scheme}_0$, `IsFractionRing.injective` makes `HasValue p f z` single-valued (`hasValue_unique`), closed under ring operations, and compatible with base constants: for any `C : SmoothCurve E`, embedding $\sigma : E \hookrightarrow \mathbb{C}$, and complex point $p : \operatorname{Spec} \mathbb{C} \to C.X$ with $p \gg C.\mathrm{hom} = \operatorname{Spec}(\sigma)$, `hasValue_constants` proves $\operatorname{HasValue}\ p\ (\operatorname{algebraMap}\ E\ C.\mathrm{field}\ e)\ (\sigma(e))$.
   - Injecting regular tuple evaluations into fiber evaluations proves `bmyIntegral_le_mass` unconditionally for all $(n, m, a, \sigma, s, t, c)$:
     $$\operatorname{integral}(C, a, \sigma, m, s, t, \sigma \circ c) \le a \cdot C.\operatorname{mass}(\sigma, m, \textstyle\sum_j c_j s_j, t),$$
     with exact equality (Sub-clause 2d of `DegreeIdentities`) holding unconditionally at rank $n = 1$ (`bmyIntegral_eq_mass_fin_one`) and across arbitrary $n$ whenever the fiber-pole projection in $\mathbb{C}$ is countable (`bmyIntegral_eq_mass_of_countable_poles`).

3. **Actual `GlobalSections` quotient and fixed-coordinate `detDegree` frame-change theorem (`bmyGlobalSections_wedgeIndex_and_transition`, `bmyDetDegree_same_coord_frame_change`, `bmyDetDegree_frame_change_iff_pure_coord_change`).**
   - Directly on Alpöge's `Scheme.{0}` module $\operatorname{GlobalSections}(C, f, i, m) \subset \bigotimes^m_{C.\mathrm{field}} \Omega^1_{C.\mathrm{field}/E}$ (assuming only `Module.Finite (𝓞 E) (GlobalSections C f i m)`, Clause 4 of `SectionIdentities`, with **no** `Module.Free (𝓞 E)` hypothesis and **no** abstract measure space), Sub-clauses 2a and 2b of `DegreeIdentities` hold unconditionally for every `IsFrame C f i m ξ s t`.
   - Because $T \in \operatorname{GL}_n(E)$ is invertible on both sides ($s' = T s$ and $s = T^{-1} s'$), stalk regularity of $(s_k)_k$ and $(s'_j)_j$ is pointwise equivalent at **every** $T_{\mathrm{val}} \in \mathbb{C}$ with zero pole exceptions (`bmyIntegral_gl_transform`), yielding exact $\operatorname{GL}_n(E)$ determinant covariance $\operatorname{wedgeNorm}(C, a, \sigma, m, s', t) = \|\sigma(\det T)\|_{\mathrm{e}} \cdot \operatorname{wedgeNorm}(C, a, \sigma, m, s, t)$ (`bmyWedgeNorm_gl_transform`) and measure scaling $a^{n m / 2}$ (`bmyWedgeNorm_measure_scale`).
   - Cancelling $\sum_\sigma \log \|\sigma(\det T)\|$ between $\log \operatorname{wedgeIndex}(\mathcal{O}_E, \cdot)$ and $\sum_\sigma \log \operatorname{wedgeNorm}(C, 1, \sigma, m, \cdot, t)$ proves for **every** pair of frames `(ξ, s, t)` and `(ξ', s', t)` sharing coordinate $t$ (`0 < m`, `0 < a`, $0 < \operatorname{wedgeNorm} < \infty$):
     $$\operatorname{detDegree}(C, 1, \xi', s', t) = \operatorname{detDegree}(C, a, \xi, s, t) + [E : \mathbb{Q}] \cdot \frac{n m}{2} \log a,$$
     and collapses the full two-coordinate `detDegree` clause of `DegreeIdentities` equivalently (`↔`) to single-frame ($\xi' = \xi$) archimedean coordinate change $(s, t) \mapsto (s_0, t')$ at $a = 1$.

## Open frontier

- **`AlpogeBogomolovMiyaokaYauStatement`**: full `BogomolovMiyaokaYau.Statement`, including frame existence (Sub-clause 1 of `DegreeIdentities`), unconditional positivity/finiteness of `wedgeNorm` (Sub-clause 2c), finiteness of fiber-pole projections on `SmoothCurve E`, and the complex Riemann-surface Jacobian change-of-variables invariance $(s, t) \mapsto (s (dt/dt')^m, t')$ for a fixed frame $\xi$.
