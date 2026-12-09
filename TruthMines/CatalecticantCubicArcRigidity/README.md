# Catalecticant Cubic First-Order Hasse-Jet Rigidity and Frobenius-Bidegree Obstructions on Projective Arcs

This package formalizes characteristic-free and arbitrary-field results on homogeneous cubics
vanishing with all first partial derivatives (first-order Hasse-jet / multiplicity-two singularity)
along projective $m$-arcs $v \subset \mathrm{PG}(k - 1, F)$, together with characteristic-$p$
structural obstructions for Frobenius-bidegree auxiliary polynomials in the odd-prime-power MDS
conjecture program. [Shared arc definitions](../Core/ArcMatrix.lean) · [Frontier registrations](Questions.lean)

## Main Verified Results

- **Frobenius-bidegree collapse and univariate Stepanov closure ([FrobeniusBidegreeObstructions.lean](FrobeniusBidegreeObstructions.lean)):**
  - Over any commutative ring of characteristic $p$, $\partial_i(Q^p) = 0$ (`pderiv_pow_charP_eq_zero`), so every Frobenius-bidegree $(1, d_1)$ form $P = \sum_j X_j Q_j^p$ satisfies $\partial_i P = Q_i^p$ and $\partial_{i_1}\partial_{i_2} P = 0$. Over a field of characteristic $p > 0$, first-order Hasse-jet vanishing of $P$ on a point set $G$ collapses to simultaneous degree-$d_1$ vanishing $Q_i|_G = 0$ (`frobeniusBidegreeLinear_jet_vanish_iff`).
  - Along the Frobenius-twisted rational curve $(1, t, \dots, t^{k+1}, t^p)$, the bidegree-$(2, 2)$ form $(X_{k+2} X_0^p - X_0 X_1^p)^2$ vanishes together with all first partial derivatives (`frobeniusCurveBidegreeTwo_jet_vanish`).
  - Repeated binary linear factors $(a_1 x + b_1 y)^2$ lie in the span of squarefree binary quadratic products (`binary_quadratic_repeated_in_squarefree_span`), and curve-free univariate bidegree dimension counts satisfy $(d_0 + 1)(d_1 + 1) \le d_0 + q_0 d_1 + 1$ for $d_0 < q_0$ (`stepanov_univariate_bidegree_closure_obstruction`).
- **Catalecticant cubic annihilation and projective invariance ([Defs.lean](Defs.lean)):**
  - Every $3 \times 3$ minor of the $3 \times (n - 2)$ Catalecticant matrix vanishes together with every first partial derivative along the homogeneous rational normal curve over any commutative ring (`catalecticantCubicMinor_eval_normalRational_eq_zero`, `pderiv_catalecticantCubicMinor_eval_normalRational_eq_zero`), with rank-cap identity $\binom{k+2}{3} - \binom{k-2}{3} = 2(k - 1)^2 + 2$ (`catalecticant_cubic_nrc_rank_cap_identity`).
  - `CubicHasseJetNullspace v` is invariant under $\mathrm{GL}(k, F)$ changes of coordinates and nonzero point scalings (`cubicHasseJetEquiv`, `cubicHasseJetNullspace_finrank_projTransform`), and `IsProjectiveArc` agrees with `TruthMines.ArcMatrix.IsArc` (`isProjectiveArc_iff_isArc`).
- **Simplex-frame squarefree reduction and threefold vanishing ([SimplexFrameReduction.lean](SimplexFrameReduction.lean)):**
  - Every projective $m$-arc ($m \ge k + 1$) in $\mathrm{PG}(k - 1, F)$ normalizes to a simplex frame $(e_0, \dots, e_{k-1}, \mathbf{1}, \dots)$ with all tail coordinates nonzero and pairwise distinct (`exists_simplexFrameArc`), forcing every cubic in `CubicHasseJetNullspace` to be purely squarefree over any field (`squarefree_of_basis_jet`).
  - In $\mathrm{PG}(3, F)$ ($k = 4$), `CubicHasseJetNullspace v` vanishes identically ($\dim_F = 0$) on every projective $m$-arc with $m \ge 5$ over any field $F$ (`cubicHasseJetNullspace_threefold_finrank_eq_zero`).
- **Complete biconditional fourfold rigidity one point below Castelnuovo ([FourfoldRigidity.lean](FourfoldRigidity.lean)):**
  - Over every field $F$ with $(2 : F) \ne 0$ (including characteristic $3$), every projective $m$-arc ($m \ge 7$) in $\mathrm{PG}(4, F)$ satisfies $\dim_F \mathrm{CubicHasseJetNullspace}(v) \le 1$ (`cubicHasseJet_fourfold_finrank_le_one`).
  - For $m \ge 8 = 2r$ (one point below Castelnuovo's classical $2r + 1 = 9$ quadric-intersection threshold, where standalone Chowdhury/Fan matrix-kernel rigidity fails in characteristic $3$), $\dim_F \mathrm{CubicHasseJetNullspace}(v) = 1 \iff \mathrm{LiesOnProjectiveNRC}(v)$ (`cubicHasseJet_fourfold_finrank_eq_one_iff`, `cubicHasseJet_fourfold_nrc_rigidity_iff`).
- **Fivefold exact dimension cap, sharp nine-arc counterexample, and projection descent ([FivefoldBoundsAndSharpness.lean](FivefoldBoundsAndSharpness.lean)):**
  - Over every field $F$ (characteristic-free), every projective $m$-arc ($m \ge 10$) in $\mathrm{PG}(5, F)$ satisfies $\dim_F \mathrm{CubicHasseJetNullspace}(v) \le 4$ (`cubicHasseJet_fivefold_finrank_le_four`), with exact equality $\dim_F \mathrm{CubicHasseJetNullspace}(v) = 4$ whenever `LiesOnProjectiveNRC v` (`cubicHasseJet_fivefold_nrc_finrank_eq_four`).
  - At $m = 9$ over $\mathrm{ZMod}\; 19$, an explicit Veronese Cayley–Bacharach $9$-arc attains the full normal rational curve nullity ($4 \le \dim$) while violating the reciprocal $3 \times 3$ determinant condition `simplexFrame_fivefold_nrc_reciprocal_det_eq_zero` (`exists_fivefold_nine_arc_finrank_ge_four_not_nrc`), proving that $m \ge 10 = 2r$ is sharp in $\mathrm{PG}(5, F)$.
  - Over every field $F$ with $(2 : F) \ne 0$ and $m \ge 8$, any nonzero cubic in $\ker(\partial_5) \cap \mathrm{CubicHasseJetNullspace}(v)$ on an $(m + 1)$-arc normalized at $v_5 = e_5$ forces the projected $m$-arc in $\mathrm{PG}(4, F)$ to lie on a normal rational curve (`fivefold_finalDeriv_kernel_implies_projected_nrc`).

## Open Frontier Question

- **`FivefoldTenArcCubicJetRigidityConverse` ([Questions.lean](Questions.lean)):** Over an arbitrary field $F$ with $(2 : F) \ne 0$, does attaining the maximal Catalecticant cubic first-order Hasse-jet nullity $\dim_F \mathrm{CubicHasseJetNullspace}(v) = 4$ on a projective $m$-arc ($m \ge 10$) in $\mathrm{PG}(5, F)$ conversely force `LiesOnProjectiveNRC v`?

Build with `lake build TruthMines.CatalecticantCubicArcRigidity.Questions`.
