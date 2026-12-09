# Catalecticant Cubic First-Order Hasse-Jet Rigidity and Frobenius-Bidegree Collapse on Projective Arcs

This package formalizes characteristic-free and arbitrary-field results on homogeneous cubics
vanishing with all first partial derivatives (first-order Hasse-jet / multiplicity-two singularity)
along projective $m$-arcs $v \subset \mathrm{PG}(r, F)$ ($r = k - 1$, general linear position),
together with supporting characteristic-$p$ Frobenius-bidegree derivative collapse lemmas motivated
by the odd-prime-power MDS conjecture program.
[Shared arc definitions](../Core/ArcMatrix.lean) · [Frontier registrations](Questions.lean)

## Main Verified Results

- **Catalecticant cubic annihilation and projective invariance ([Defs.lean](Defs.lean)):**
  - Every $3 \times 3$ minor of the $3 \times (n - 2)$ Catalecticant matrix vanishes together with
    every first partial derivative along the homogeneous rational normal curve over any commutative
    ring (`catalecticantCubicMinor_eval_normalRational_eq_zero`,
    `pderiv_catalecticantCubicMinor_eval_normalRational_eq_zero`), with rank-cap identity
    $\binom{k+2}{3} - \binom{k-2}{3} = 2(k - 1)^2 + 2$ (`catalecticant_cubic_nrc_rank_cap_identity`).
  - `CubicHasseJetNullspace v` is invariant under $\mathrm{GL}(k, F)$ changes of coordinates and
    nonzero point scalings (`cubicHasseJetEquiv`, `cubicHasseJetNullspace_finrank_projTransform`),
    and `IsProjectiveArc` agrees with `TruthMines.ArcMatrix.IsArc` (`isProjectiveArc_iff_isArc`).
- **Simplex-frame squarefree reduction and threefold vanishing ([SimplexFrameReduction.lean](SimplexFrameReduction.lean)):**
  - Every projective $m$-arc ($m \ge k + 1$) in $\mathrm{PG}(k - 1, F)$ normalizes to a simplex
    frame $(e_0, \dots, e_{k-1}, \mathbf{1}, \dots)$ with all tail coordinates nonzero and pairwise
    distinct (`exists_simplexFrameArc`), forcing every cubic in `CubicHasseJetNullspace` to be
    purely squarefree over any field (`squarefree_of_basis_jet`).
  - In $\mathrm{PG}(3, F)$ ($r = 3$), `CubicHasseJetNullspace v` vanishes identically ($\dim_F = 0$)
    on every projective $m$-arc with $m \ge 5$ over any field $F$
    (`cubicHasseJetNullspace_threefold_finrank_eq_zero`).
- **Complete biconditional fourfold rigidity three points below Castelnuovo's quadric threshold ([FourfoldRigidity.lean](FourfoldRigidity.lean)):**
  - Over every field $F$ with $(2 : F) \ne 0$ (uniformly across characteristic $3$,
    characteristics $\ge 5$, and characteristic $0$), every projective $m$-arc ($m \ge 7$) in
    $\mathrm{PG}(4, F)$ ($r = 4$) satisfies $\dim_F \mathrm{CubicHasseJetNullspace}(v) \le 1$
    (`cubicHasseJet_fourfold_finrank_le_one`), attained on every $7$-arc by the secant-variety
    cubic $\sigma_2(C_4)$ of the unique rational normal quartic through $r + 3 = 7$ points.
  - For $m \ge 8 = r + 4 = 2r$ — right at the minimum non-trivial arc size in $\mathrm{PG}(4, F)$
    and **three points below** Castelnuovo's classical $2r + 3 = 11$ quadric-intersection threshold
    — $\dim_F \mathrm{CubicHasseJetNullspace}(v) = 1 \iff \mathrm{LiesOnProjectiveNRC}(v)$
    (`cubicHasseJet_fourfold_finrank_eq_one_iff`, `cubicHasseJet_fourfold_nrc_rigidity_iff`).
- **Fivefold exact dimension cap, sharp nine-arc counterexample, and projection descent ([FivefoldBoundsAndSharpness.lean](FivefoldBoundsAndSharpness.lean)):**
  - Over every field $F$ (characteristic-free, including characteristics $2$ and $3$), every
    projective $m$-arc ($m \ge 10 = 2r$, three points below Castelnuovo's $2r + 3 = 13$
    quadric-intersection threshold) in $\mathrm{PG}(5, F)$ satisfies
    $\dim_F \mathrm{CubicHasseJetNullspace}(v) \le 4$ (`cubicHasseJet_fivefold_finrank_le_four`),
    with exact equality $\dim_F \mathrm{CubicHasseJetNullspace}(v) = 4$ whenever
    `LiesOnProjectiveNRC v` (`cubicHasseJet_fivefold_nrc_finrank_eq_four`).
  - At $m = 9 = r + 4$ over $\mathrm{ZMod}\; 19$, an explicit Veronese Cayley–Bacharach $9$-arc
    attains the full normal rational curve nullity ($4 \le \dim_F$) while violating the reciprocal
    $3 \times 3$ determinant condition `simplexFrame_fivefold_nrc_reciprocal_det_eq_zero`
    (`exists_fivefold_nine_arc_finrank_ge_four_not_nrc`), proving that $m \ge 10 = 2r$ is sharp in
    $\mathrm{PG}(5, F)$.
  - Over every field $F$ with $(2 : F) \ne 0$ and $m \ge 8$, any nonzero cubic in
    $\ker(\partial_5) \cap \mathrm{CubicHasseJetNullspace}(v)$ on an $(m + 1)$-arc normalized at
    $v_5 = e_5$ forces the projected $m$-arc in $\mathrm{PG}(4, F)$ to lie on a normal rational
    curve (`fivefold_finalDeriv_kernel_implies_projected_nrc`).
- **Supporting Frobenius-bidegree collapse lemmas ([FrobeniusBidegreeObstructions.lean](FrobeniusBidegreeObstructions.lean)):**
  - Structural background identities (not registered as `@[open_question]`): over any field of
    characteristic $p > 0$, first-order Hasse-jet vanishing of $P = \sum_j X_j Q_j^p$ collapses to
    $Q_i|_G = 0$ (`frobeniusBidegreeLinear_jet_vanish_iff`), $(X_{k+2} X_0^p - X_0 X_1^p)^2$ has
    vanishing first-order Hasse jet along $(1, t, \dots, t^{k+1}, t^p)$
    (`frobeniusCurveBidegreeTwo_jet_vanish`), repeated binary quadratics lie in the span of
    squarefree binary products (`binary_quadratic_repeated_in_squarefree_span`), and curve-free
    univariate bidegree dimension counts obey $(d_0 + 1)(d_1 + 1) \le d_0 + q_0 d_1 + 1$ for
    $d_0 < q_0$ (`stepanov_univariate_bidegree_closure_obstruction`).

## Relation to Classical Algebraic Geometry and MDS Prior Work

- **Alexander–Hirschowitz double-point interpolation vs. all-arc (`IsArc`) rigidity:**
  The Alexander–Hirschowitz theorem (Alexander–Hirschowitz 1995; Brambilla–Ottaviani 2008)
  determines the Hilbert function of *Zariski-general* double points in $\mathbb{P}^r$ over
  fields of characteristic $0$. For cubics ($d = 3$), its unique defective case is
  $(r = 4, d = 3, m = 7)$ (where $7$ general points lie on a unique rational normal quartic $C_4$,
  whose secant variety $\sigma_2(C_4)$ is a cubic hypersurface singular along $C_4$), and generic
  double-point cubic spaces vanish for $m \ge 8$ in $\mathbb{P}^4$ and $m \ge 10$ in $\mathbb{P}^5$.
  Zariski-general vanishing does not, however, classify *arbitrary* configurations in general linear
  position (`IsArc`) or positive characteristic: our theorems classify *every* projective $m$-arc
  over arbitrary fields, showing that in $\mathrm{PG}(4, F)$ ($\mathrm{char}(F) \ne 2$, $m \ge 8$)
  the normal rational curve arcs form the exact locus where $\dim_F = 1$ rather than $0$, and that
  in $\mathrm{PG}(5, F)$ (characteristic-free, $m \ge 10$) no projective $m$-arc can ever exceed
  the NRC dimension $\dim_F = 4$.
- **Castelnuovo's rational normal curve thresholds and Veronese / Cayley–Bacharach geometry:**
  In $\mathrm{PG}(r, F)$, every $(r + 3)$-arc lies on a unique normal rational curve $C_r$, so
  $m = r + 4$ ($8$ in $\mathrm{PG}(4, F)$, $9$ in $\mathrm{PG}(5, F)$) is the minimum non-trivial
  arc size. Although the degree-$2$ Hilbert function of $C_r$ is $h_{C_r}(2) = 2r + 1$ ($9$ in
  $\mathrm{PG}(4, F)$, $11$ in $\mathrm{PG}(5, F)$), rank-nullity forces $\dim I_\Gamma(2) \ge
  \binom{r+2}{2} - (2r + 1) = \binom{r}{2}$ on *every* $(2r + 1)$-point set (and even $2r + 2$
  points in general linear position on two hyperplane sections of an elliptic normal curve
  $E_{r+1}$ attain $\dim I_\Gamma(2) = \binom{r}{2}$ without lying on $C_r$). Castelnuovo's
  classical quadric-intersection theorem requires $m \ge 2r + 3$ points in general linear position
  ($11$ in $\mathrm{PG}(4, F)$, $13$ in $\mathrm{PG}(5, F)$; Castelnuovo 1889; Griffiths–Harris
  1978, p. 531; Chern–Griffiths 1978, Lemma 1.4; Harris 1992, Lecture 1). In $\mathrm{PG}(5, F)$ at
  $m = 9 = r + 4$, nine Cayley–Bacharach base points of a plane cubic pencil mapped via the
  Veronese embedding $\nu_2(\mathbb{P}^2) \subset \mathbb{P}^5$ (Harris 1992, Lecture 9) carry
  $3 + 1 = 4$ independent cubics singular along the $9$ points ($\mathrm{Sym}^2$ of the two-dimensional
  plane cubic pencil plus the $3 \times 3$ symmetric secant determinant cutting out
  $\sigma_2(\nu_2(\mathbb{P}^2))$), explaining the sharp $\mathrm{ZMod}\; 19$ counterexample at
  $m = 9$ and the $m \ge 10 = 2r$ threshold.
- **MDS conjecture and Chowdhury–Fan arc matrices:**
  In the arc-matrix approach to the MDS conjecture (Ball 2012; Chowdhury 2016; Fan 2026),
  Chowdhury's degree-$1$ matrix $M_v^{\uparrow 1}$ at $(b, e, m) = (4, 1, 8)$ lies outside Fan's
  characteristic-$3$ full-row-rank interval $[5, 7]$ (so $\ker_{\mathrm{left}}(M_v^{\uparrow 1})$
  is nonzero on NRC $8$-arcs in characteristic $3$), whereas in characteristics $\ne 2, 3$ Fan's
  interval $[5, 8]$ forces $\ker_{\mathrm{left}}(M_v^{\uparrow 1}) = 0$ on *every* $8$-arc (failing
  to distinguish NRC from non-NRC $8$-arcs). By contrast, `CubicHasseJetNullspace v` characterizes
  NRC $m$-arcs ($m \ge 8$) uniformly across all characteristics $\ne 2$.

## Open Frontier Question

- **`FivefoldTenArcCubicJetRigidityConverse` ([Questions.lean](Questions.lean)):** Over an arbitrary
  field $F$ with $(2 : F) \ne 0$, does attaining the maximal Catalecticant cubic first-order
  Hasse-jet nullity $\dim_F \mathrm{CubicHasseJetNullspace}(v) = 4$ on a projective $m$-arc
  ($m \ge 10$, three points below Castelnuovo's $2r + 3 = 13$ quadric-intersection threshold) in
  $\mathrm{PG}(5, F)$ conversely force `LiesOnProjectiveNRC v`?

## References

- J. Alexander and A. Hirschowitz (1995), *Polynomial interpolation in several variables*,
  J. Algebraic Geom. 4, 201–222.
- S. Ball (2012), *On sets of vectors of a finite vector space in which every subset of basis size
  is a basis*, J. Eur. Math. Soc. 14, 733–748.
- M. C. Brambilla and G. Ottaviani (2008), *On the Alexander–Hirschowitz theorem*, J. Pure Appl.
  Algebra 212, 1229–1251 (`arXiv:math/0701409`).
- G. Castelnuovo (1889), *Ricerche di geometria sulle curve algebriche*, Atti R. Accad. Sci. Torino
  24, 196–223.
- S.-S. Chern and P. Griffiths (1978), *Abel's theorem and webs*, Jahresber. Deutsch. Math.-Verein.
  80, 13–110 (Lemma 1.4).
- A. Chowdhury (2016), *Inclusion matrices and the MDS conjecture*, Electron. J. Combin. 23(4),
  #P4.22 (`arXiv:1511.03623`).
- X. Fan (2026), *Arc matrices and the MDS conjecture*, `arXiv:2610.03740`.
- P. Griffiths and J. Harris (1978), *Principles of Algebraic Geometry*, Wiley, p. 531.
- J. Harris (1992), *Algebraic Geometry: A First Course*, Graduate Texts in Mathematics 133,
  Springer, Lectures 1 and 9.

Build with `lake build TruthMines.CatalecticantCubicArcRigidity.Questions`.
