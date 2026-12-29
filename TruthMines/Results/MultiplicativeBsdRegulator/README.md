# Transcendence of the Birch–Swinnerton-Dyer Regulator and Néron–Tate Height for Elliptic Curves with Multiplicative Reduction over $\mathbb Q$

Let $W / \mathbb Q$ be an elliptic curve having at least one rational prime $p$ of multiplicative
(split or non-split) or potentially multiplicative reduction, characterized in intrinsic $p$-adic
invariant form by $\|j(W)\|_p > 1$ (`1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖`, i.e.,
$v_p(j(W)) < 0$). For rational points $P, Q \in W(\mathbb Q)$, write

$$
\hat h_W(P) = \frac{1}{2} \lim_{n \to \infty} 4^{-n} h_{\mathrm{naive}}([2^n] P),
\qquad
\langle P, Q \rangle_{\mathrm{NT}} = \hat h_W(P + Q) - \hat h_W(P) - \hat h_W(Q)
$$

for the canonical Néron–Tate height and the bilinear Néron–Tate height pairing
($\langle P, P \rangle_{\mathrm{NT}} = 2 \hat h_W(P)$). For any $r \ge 1$ $\mathbb Z$-linearly
independent points $P_1, \dots, P_r \in W(\mathbb Q)$, let

$$
\operatorname{Reg}_{\mathrm{BSD}}(W, P)
  = \det \bigl(\langle P_i, P_j \rangle_{\mathrm{NT}}\bigr)_{1 \le i, j \le r} \in \mathbb R_{> 0}
$$

be the Néron–Tate height Gram determinant (subgroup regulator) of the rank-$r$ free subgroup
$\Lambda = \bigoplus_{i=1}^r \mathbb Z P_i \subseteq W(\mathbb Q)$. When $P_1, \dots, P_r$ form a
$\mathbb Z$-basis of $W(\mathbb Q) / W(\mathbb Q)_{\mathrm{tors}}$, $\operatorname{Reg}_{\mathrm{BSD}}(W, P)$
equals the classical Birch–Swinnerton-Dyer and LMFDB regulator $R_{W / \mathbb Q}$: our definition
combines Silverman's halved quadratic height
$\hat h_W(P) = \frac{1}{2} \lim_{n \to \infty} 4^{-n} h_{\mathrm{naive}}([2^n] P)$
(*The Arithmetic of Elliptic Curves*, VIII.9) with the unhalved polarization
$\langle P, Q \rangle_{\mathrm{NT}} = \hat h_W(P + Q) - \hat h_W(P) - \hat h_W(Q)$
($\langle P, P \rangle_{\mathrm{NT}} = 2 \hat h_W(P) = \lim_{n \to \infty} 4^{-n} h_{\mathrm{naive}}([2^n] P)$),
whereas LMFDB's canonical height
$\hat h_{\mathrm{LMFDB}}(P) = \lim_{n \to \infty} 4^{-n} h_{\mathrm{naive}}([2^n] P) = 2 \hat h_W(P)$
omits the initial $\frac{1}{2}$ factor and its regulator pairing
$\frac{1}{2}\bigl(\hat h_{\mathrm{LMFDB}}(P + Q) - \hat h_{\mathrm{LMFDB}}(P) - \hat h_{\mathrm{LMFDB}}(Q)\bigr)$
halves the polarization, so the factors of $2$ and $\frac{1}{2}$ cancel identically and both the
bilinear pairings and the basis regulators agree on the nose (conventions that instead apply a
halved polarization $\frac{1}{2}(\hat h_W(P + Q) - \hat h_W(P) - \hat h_W(Q))$ directly to
Silverman's halved height $\hat h_W$ differ on rank-$r$ Gram determinants by $2^{-r}$, a nonzero
rational factor leaving transcendence over $\mathbb Q$ invariant); when $\Lambda$ has finite index
$d = [W(\mathbb Q) / W(\mathbb Q)_{\mathrm{tors}} : \Lambda]$ at full rank,
$\operatorname{Reg}_{\mathrm{BSD}}(W, P) = d^2 R_{W / \mathbb Q}$; and when
$1 \le r < \operatorname{rank} W(\mathbb Q)$, it is the height regulator of the rank-$r$ subgroup
$\Lambda$.

* [`transcendental_bsdRegulator_of_multiplicativeReduction`](NeronTateRegulatorTranscendence.lean)
  proves that for every elliptic curve $W / \mathbb Q$ with $\|j(W)\|_p > 1$ at some prime $p$,
  every $r \ge 1$, and every $\mathbb Z$-linearly independent family
  $P : \operatorname{Fin} r \to W(\mathbb Q)$, the Néron–Tate height Gram determinant
  $\operatorname{Reg}_{\mathrm{BSD}}(W, P)$ is transcendental over $\mathbb Q$
  (`Transcendental ℚ (bsdRegulator W P)`). In particular, for every elliptic curve $W / \mathbb Q$
  with $\|j(W)\|_p > 1$ at some prime $p$ and $\operatorname{rank} W(\mathbb Q) \ge 1$,
  the classical Birch–Swinnerton-Dyer regulator $R_{W / \mathbb Q}$—as well as the regulator of
  every non-trivial free subgroup of $W(\mathbb Q)$—is transcendental over $\mathbb Q$.
* [`transcendental_neronTateHeight_of_multiplicativeReduction`](NeronTateRegulatorTranscendence.lean)
  deduces as the $r = 1$ specialization that for every non-torsion rational point
  $P \in W(\mathbb Q)$ (`¬ IsOfFinAddOrder P`), the canonical Néron–Tate height $\hat h_W(P)$ is
  transcendental over $\mathbb Q$ (`Transcendental ℚ (neronTateHeight W P)`).
* The shared [canonical height](../../Core/NumberTheory/EllipticArithmetic/Heights/CanonicalHeight.lean)
  and [variable-change](../../Core/NumberTheory/EllipticArithmetic/Heights/VariableChange.lean)
  theorems supply the existing rational height and regulator interface.
* [`bsdHeightMatrix_posDef`](CanonicalHeightFoundations.lean) and
  [`bsdRegulator_pos`](CanonicalHeightFoundations.lean) establish unconditional positive
  definiteness of $\bigl(\langle P_i, P_j \rangle_{\mathrm{NT}}\bigr)_{1 \le i, j \le r}$ and
  strict positivity $\operatorname{Reg}_{\mathrm{BSD}}(W, P) > 0$ for every elliptic curve
  $W / \mathbb Q$ and every $\mathbb Z$-linearly independent family $P$, generalizing
  `SingleFold.CurveHeight.canonicalHeight` (specialized in `TruthMines.Core` to the single curve
  $y^2 = x^3 - 25 x$) to arbitrary `W : WeierstrassCurve ℚ` via `SingleFold.QuadraticLimit.limit`,
  together with exact invariance under every rational Weierstrass change of variables
  ([`neronTateHeight_variableChange`](CanonicalHeightFoundations.lean),
  [`bsdRegulator_variableChange`](CanonicalHeightFoundations.lean)).
* [`curve37a1_neronTateHeight_and_bsdRegulator_transcendental`](NeronTateRegulatorTranscendence.lean)
  verifies joint satisfiability and non-vacuity on Cremona `37a1` ($y^2 + y = x^3 - x$,
  $j = 110592 / 37$), proving directly in Lean ellipticity, multiplicative reduction
  $1 < \|j(37a1)\|_{37}$ at $p = 37$, infinite order of $P = (0, 0)$, and transcendence of both
  $\hat h(P)$ and $\operatorname{Reg}_{\mathrm{BSD}}(37a1, [P])$ (in external LMFDB `37.a1` data,
  `37a1` has conductor $N = 37$, no complex multiplication, rank $1$ with Mordell–Weil generator
  $P = (0, 0)$, and **non-split** multiplicative reduction at $p = 37$ with
  $\#E_{\mathrm{ns}}(\mathbb F_{37}) = 38$).

## External problem and comparison with existing results

Whether the real archimedean canonical Néron–Tate height $\hat h_E(P) \in \mathbb R$ of a
non-torsion rational point on an elliptic curve over a number field—or more generally the
archimedean elliptic regulator $\det(\langle P_i, P_j \rangle_{\mathrm{NT}}) \in \mathbb R$—is
transcendental over $\mathbb Q$ is a longstanding open problem:

* **Openness of the archimedean problem:** As discussed by **J. H. Silverman** in his answers on
  [MathOverflow #56331, *"transcendence of canonical heights"*](https://mathoverflow.net/questions/56331/transcendence-of-canonical-heights)
  (question posted Feb 22, 2011; answer by J. H. Silverman, Dec 5, 2013) and
  [MathOverflow #291723, *"regulator of an elliptic curve rational/irrational/transcendental?"*](https://mathoverflow.net/questions/291723/regulator-of-an-elliptic-curve-rational-irrational-transcendental)
  (question posted Jan 30, 2018; accepted answer by J. H. Silverman, Jan 30, 2018), it is
  conjectured that over any number field $K$, the archimedean canonical height $\hat h_E(P)$ of
  every non-torsion point $P \in E(K)$ (and the elliptic regulator when $\operatorname{rk} E(K) > 0$)
  is transcendental over $\mathbb Q$; to our knowledge (and as noted by Silverman in those answers),
  no unconditional proof of irrationality or transcendence of a real archimedean canonical height
  $\hat h_E(P) \in \mathbb R$ of a non-torsion point on an elliptic curve over a number field was
  previously in the literature. In the 1-motivic period framework, **M. Kontsevich and D. Zagier** (*"Periods"*, in *Mathematics Unlimited — 2001 and
  Beyond*, Springer (2001), pp. 771–808, §3.5) discussed the BSD product
  $\Omega_E \operatorname{Reg}(E / \mathbb Q)$ in the context of effective periods, and
  **C. Bertolin** (with a letter of **Y. André** and an appendix *"Third kind elliptic integrals
  and transcendence"* by **M. Waldschmidt**, *J. Pure Appl. Algebra* **224**(10) (2020), 106396,
  [`arXiv:1905.07247v2`](https://arxiv.org/abs/1905.07247)) formulated the 1-motivic elliptic
  period conjecture governing elliptic integrals of the first, second, and third kind (which
  remains open in general; note also that Schanuel's conjecture for the ordinary exponential
  function $\exp$ on $\mathbb G_m^n$ does not cover third-kind elliptic integrals or Jacobi-theta
  canonical heights).
* **Closest known $p$-adic results (and why they do not transfer):**
  * *$p$-adic Tate-curve logarithm, Perrin-Riou's conjecture, and exceptional-zero formulae:* On a
    $p$-adic Tate curve, **D. Bertrand** (*Invent. Math.* **40** (1977), 171–193; summarized in
    *Séminaire Delange–Pisot–Poitou* **18**(1) (1976–1977), Exp. 1, Corollary 2,
    [`numdam:SDPP_1976-1977__18_1_A1_0`](https://www.numdam.org/item/SDPP_1976-1977__18_1_A1_0.pdf))
    proved transcendence (and non-vanishing on non-torsion algebraic points) of the **$p$-adic
    elliptic logarithm**—not transcendence or non-vanishing of Schneider's norm-adapted $p$-adic
    canonical height (*Invent. Math.* **69** (1982), 401–409). For an elliptic curve $A / \mathbb Q$
    with split multiplicative reduction at $p > 3$ and irreducible mod-$p$ Galois representation
    $A[p]$, **R. Venerucci** (*"Exceptional zero formulae and a conjecture of Perrin-Riou"*,
    *Invent. Math.* **203** (2016), 923–972, [`arXiv:1407.1913`](https://arxiv.org/abs/1407.1913)):
    (i) proves in **Theorem A** (assuming $L(A / \mathbb Q, 1) = 0$) the multiplicative analogue of
    Perrin-Riou's conjecture relating the formal-group logarithm
    $\log_A(\mathrm{res}_p(\zeta^{\mathrm{BK}}))$ of the $p$-adic Beilinson–Kato class to the square
    $\log_A(\mathbf P)^2$ of the logarithm of a Heegner point $\mathbf P \in A(\mathbb Q) \otimes \mathbb Q$
    (using Bertrand's $p$-adic logarithm transcendence in Remark 1.1 to deduce
    $\zeta^{\mathrm{BK}} \notin A(\mathbb Q) \otimes \overline{\mathbb Q}$ when
    $\operatorname{ord}_{s=1} L(A / \mathbb Q, s) = 1$); and (ii) proves in **Theorem D** (under
    condition **(Loc)**: $L(A / \mathbb Q, 1) = 0$ and non-zero
    $\mathrm{res}_p : H^1_f(\mathbb Q, V_p(A)) \to A(\mathbb Q_p) \widehat\otimes \mathbb Q_p$) the
    rank-$1$ Mazur–Tate–Teitelbaum exceptional-zero formula
    $\frac{d^2}{ds^2} L_p(A / \mathbb Q, s)\big|_{s=1} = \ell_3 \cdot \mathscr L_p(A) \cdot \langle \mathbf P, \mathbf P \rangle_p^{\mathrm{Sch}}$
    ($\ell_3 \in \mathbb Q^\times$) in terms of the $\mathscr L$-invariant $\mathscr L_p(A)$ and
    Schneider's $p$-adic height $\langle -, - \rangle_p^{\mathrm{Sch}}$, while noting (pp. 2–3) that
    non-vanishing of $\langle -, - \rangle_p^{\mathrm{Sch}}$ itself remained open in general in that
    setting. (**D. Disegni**, *Kyoto J. Math.* **60**(2) (2020), 473–510,
    [`arXiv:1609.02528`](https://arxiv.org/abs/1609.02528), Theorem B, p. 6, proves Hypotheses
    $(L_p)$ and $(\mathrm{BSD}_\infty)$-(1),(2) and the multi-variable $p$-adic BSD conjecture
    $(\mathrm{BSD}_p)$ for the base-change $A = E_K$ of an elliptic curve $E / \mathbb Q$ of
    conductor $N$ with ordinary reduction at $p$ to an imaginary quadratic field $K$ of
    discriminant coprime to $N p$, assuming analytic rank
    $r_{\mathrm{an}} := \operatorname{ord}_{s=1} L(A, s) \le 1$ and, in the rank-$1$
    exceptional-zero case $r_{\mathrm{an}} = 1$ and $S_p^{\mathrm{exc}}(A) \ne \emptyset$, that
    $p \ge 5$ and there exists another prime $m \ne p$ of multiplicative reduction for $E$ such
    that: (a) if $p$ is inert in $K$, the prime $m$ can be chosen inert in $K$; and (b) if $p$
    splits in $K$, every prime $v \mid N$ splits in $K$.)
  * *$p$-adic height non-vanishing and good-ordinary non-degeneracy:* On elliptic curves with
    complex multiplication at primes of good ordinary reduction, **D. Bertrand** (*"Propriétés
    arithmétiques de fonctions thêta à plusieurs variables"*, in *Number Theory, Noordwijkerhout
    1983*, *Springer Lecture Notes in Math.* **1068** (1984), pp. 17–22; cf. Silverman,
    MathOverflow #56331) proved rank-$1$ **non-vanishing** ($\hat h_p(P) \ne 0$) of the $p$-adic
    canonical height of a non-torsion point via $p$-adic transcendence methods on theta functions;
    **A. Burungale and D. Disegni** (*"On the non-vanishing of $p$-adic heights on CM abelian
    varieties, and the arithmetic of Katz $p$-adic $L$-functions"*, *Ann. Inst. Fourier* **70**(5)
    (2020), 2077–2101, [`arXiv:1803.09268`](https://arxiv.org/abs/1803.09268)) proved generic
    non-vanishing of cyclotomic $p$-adic heights on simple self-dual CM abelian varieties along
    anticyclotomic $\mathbb Z_p$-extensions under potentially ordinary reduction above $p$, root
    number $-1$, and auxiliary hypotheses. At primes $p$ of **good ordinary** reduction,
    **Y. Fan and X. Wan** give a written (unformalized) argument for arbitrary-rank
    **non-degeneracy** of Schneider's cyclotomic $p$-adic height pairing on elliptic curves over
    number fields in **Theorem A** of [*"Nondegeneracy of Schneider's cyclotomic height at primes
    of good ordinary reduction"*, `hexagon:2612.01654v1`](https://hexagonmath.org/abs/2612.01654v1)
    (Dec 13, 2026); in a separate manuscript for $E / \mathbb Q$ and **odd** primes $p > 2$ of good
    ordinary reduction ([*"BSD Formula at a Good Ordinary Prime"*,
    `hexagon:2612.02256v1`](https://hexagonmath.org/abs/2612.02256v1), Dec 15, 2026, §1), their
    **Theorem A** proves the ordinary $p$-adic BSD leading-term formula up to a $p$-adic unit
    **assuming** finiteness of $\Sha(E / \mathbb Q)[p^\infty]$ and cyclotomic height non-degeneracy,
    and **Corollary 1.1** invokes the companion height comparison and non-degeneracy claim of
    `hexagon:2612.01654v1` (Theorem A) to reduce that $p > 2$ formula to finiteness of
    $\Sha(E / \mathbb Q)[p^\infty]$. None of these $p$-adic logarithm, exceptional-zero, or
    $p$-adic height non-vanishing/non-degeneracy results in $\mathbb Q_p$ transfer to irrationality
    or transcendence of the real archimedean height $\hat h_W(P) \in \mathbb R$ or the real BSD /
    subgroup regulator $\operatorname{Reg}_{\mathrm{BSD}}(W, P) \in \mathbb R$.
* **Conditional December 2026 1-motivic and period-ring preprints:** Two separate recent preprints
  build conditionally on distinct unformalized written theorems from the `openai/math` preprint
  archive:
  * **C. D. Long and A.-A. Le Blanc** (*"The Grothendieck–André period conjecture for arbitrary
    1-motives"*, [`hexagon:2612.01652v1`](https://hexagonmath.org/abs/2612.01652v1), Dec 13, 2026,
    Theorem A and Proposition 5.2) establish a **transcendence-degree** bound for the period
    matrices of Deligne 1-motives **conditionally** on Theorem 7.6(ii) (finite-precision comparison)
    of OpenAI's written preprint on *effective Zilber–Pink for mixed Shimura varieties*—or, in
    their alternative proof over algebraic base fields (Proposition 5.2), **conditionally** on
    OpenAI's written *period-orbit bound* **together with** a separate written *Mumford–Tate theorem
    for 1-motives*; their paper does not state an elliptic-regulator non-period theorem, and its
    main proof is unformalized.
  * Separately, **L. Geiger** (*"The real period in elliptic regulators"*, Dec 15, 2026, Zenodo
    [`doi:10.5281/zenodo.25254738`](https://doi.org/10.5281/zenodo.25254738) /
    [`doi:10.5281/zenodo.25254737`](https://doi.org/10.5281/zenodo.25254737), OpenAlex-indexed
    abstract) studies period-ring membership of the elliptic regulator $R$ over $\mathbb Q$ and
    argues that $R$ is not an ordinary effective period **conditionally** on Theorem 7.3 (the
    period-orbit bound) of OpenAI's written manuscript *"Monodromy and algebraic relations among
    periods"*, noting explicitly in its abstract that the period-orbit bound is a preprint input
    outside Lean and that the main proofs are written arguments.
  * Every theorem in the present package is **unconditional** and **kernel-checked in Lean 4** from
    the standard three axioms `{propext, Classical.choice, Quot.sound}` alone. For period-relation
    Galois stability, the proof invokes the already-merged `TruthMines.Core` curve-period theorem
    `LoopD.DQual.assembled` (declared in
    `TruthMines/Core/NumberTheory/Transcendence/Proofs/HoffmanBasis.lean` for the proposition
    `LoopD.DQual` defined in `TruthMines/Core/NumberTheory/Transcendence/MixedTate/LoopD/Qual.lean`,
    adapted from `openai/math` as documented in `TruthMines/Core/NOTICE`), so the headline theorems
    inherit the trust `main` places in that ported `Core` theorem; the new contribution of
    `TruthMines/Results/MultiplicativeBsdRegulator/` is the complete unconditional arithmetic-analytic
    reduction from `LoopD.DQual.assembled` to real archimedean canonical heights and arbitrary-rank
    BSD / subgroup regulators (including proving multiplicative $\operatorname{SL}_2(\mathbb F_\ell)$
    open image over $\mathbb Q$ from scratch in Lean without Faltings or Serre).

## Architecture and proof outline (including shared Tate curve foundations)

1. **$p$-adic Tate curve and Roquette–Tate torsion grid
   ([`Padic.lean`](../../Core/NumberTheory/EllipticArithmetic/TateCurve/Padic.lean),
   [`Coordinates.lean`](../../Core/NumberTheory/EllipticArithmetic/TateCurve/Coordinates.lean),
   [`ShortModel.lean`](../../Core/NumberTheory/EllipticArithmetic/TateCurve/ShortModel.lean),
   [`ZetaAddition.lean`](../../Core/NumberTheory/EllipticArithmetic/TateCurve/ZetaAddition.lean),
   [`GroupLaw.lean`](../../Core/NumberTheory/EllipticArithmetic/TateCurve/GroupLaw.lean),
   [`OddVeluCoordinates.lean`](../../Core/NumberTheory/EllipticArithmetic/OddVeluCoordinates.lean),
   [`VeluQuotientAndOpenImage.lean`](VeluQuotientAndOpenImage.lean)).**
   Constructs the analytic Tate curve $E_q$ ($0 < \|q\|_p < 1$), inverts the $j$-series for
   $\|j(W)\|_p > 1$ to obtain $q_W \in \mathbb Q_p^\times$, and establishes the odd-prime rank-$2$
   torsion classification $E_{\mathrm{short}}(q)(\mathbb C_p)[\ell] \cong (\mathbb F_\ell)^2$
   ([`tateShort_torsion_eq_grid_of_isAlgClosed`](VeluQuotientAndOpenImage.lean)).
2. **Hasse/Faltings/Mazur/Serre-free $\operatorname{SL}_2(\mathbb F_\ell)$ open-image theorem
   ([`MultiplicativeBorelAndSl2.lean`](MultiplicativeBorelAndSl2.lean),
   [`VeluQuotientAndOpenImage.lean`](VeluQuotientAndOpenImage.lean)).**
   Proves [`multiplicative_sl2_open_image`](VeluQuotientAndOpenImage.lean) from scratch:
   combining Kummer ramification of $q_W^{1/\ell}$ with an adelic product-formula lower bound on
   the local $\mu_\ell$-Vélu quotient discriminant forces
   $\rho_{W, \ell}(G_{\mathbb Q}) \supseteq \operatorname{SL}_2(\mathbb F_\ell)$ (and hence
   $\rho_{W, \ell}(G_{\mathbb Q(i)}) \supseteq \operatorname{SL}_2(\mathbb F_\ell)$ via
   $[G_{\mathbb Q}, G_{\mathbb Q}] \le G_{\mathbb Q(i)}$) for all sufficiently large primes $\ell$.
3. **Canonical heights, real-`q` uniformization, Jacobi theta, and third-kind period identity
   ([`CanonicalHeightFoundations.lean`](CanonicalHeightFoundations.lean),
   [`RealTateUniformizationAndHeight.lean`](RealTateUniformizationAndHeight.lean),
   [`RealUniformization.lean`](../../Core/NumberTheory/EllipticArithmetic/TateCurve/RealUniformization.lean),
   [`ComplexGroupLaw.lean`](../../Core/NumberTheory/EllipticArithmetic/TateCurve/ComplexGroupLaw.lean),
   [`ThetaSigma.lean`](../../Core/NumberTheory/EllipticArithmetic/TateCurve/ThetaSigma.lean),
   [`ArchimedeanHeightAndPeriods.lean`](ArchimedeanHeightAndPeriods.lean)).**
   * *Zero-cancellation denominator formula:* Passing via [`shortIntegralChange`](VeluQuotientAndOpenImage.lean)
     to $E : y^2 = x^3 + A x + B$ ($A, B \in \mathbb Z$) and scaling by a common positive integer
     $2 M$ so that all primes $q' \mid 2(4 A^3 + 27 B^2)$ divide the denominator $d(S)$ of every
     doubled generator $S = Q_i$ and pairwise sum $S = Q_i + Q_j$,
     [`shortDen_two_nsmul_eq_of_bad_primes_dvd`](../../Core/NumberTheory/EllipticArithmetic/ShortRationalDenominators.lean) and the real-`q`
     Jacobi theta uniformization (`τ ∈ ℍ` on $\operatorname{Re} \tau \in \{0, 1/2\}$, $\omega_1 > 0$)
     eliminate all local cancellation.
   * *Punctured lattice-quotient covering, path-connected lifts, and residue winding:* On the
     punctured uniformization domain
     $\Omega_S = \mathbb C \setminus \bigl(\frac{1}{2}\Lambda \cup (z_S + \Lambda) \cup (-z_S + \Lambda)\bigr)$
     (`EllUniformDomain ω₁ τ z_S`, restricting $\mathbb C$—the universal cover of the unpunctured
     elliptic curve—by removing the period lattice $\Lambda$, half-period $2$-torsion cosets
     $2 w \in \Lambda$ where $y = 0$, and the third-kind pole cosets $\pm z_S + \Lambda$, so
     $\Omega_S \to E^\circ(\mathbb C)$ is a $\mathbb Z \times \mathbb Z$ lattice-quotient covering
     [`isAddQuotientCoveringMap_ellCoverMap`](ArchimedeanHeightAndPeriods.lean) whose puncture loops
     remain non-contractible),
     doubling ensures that $z_S \in (0, \omega_1)$ lies on the identity real component and that
     $u_2 = 2 z_S$ and $u_3 = 3 z_S$ lie in $\Omega_S$ (proved as local facts `hu₂_mem` and
     `hu₃_mem` via [`mem_ellUniformDomain_iff`](ArchimedeanHeightAndPeriods.lean) inside
     [`eight_mul_omega1_neronTateHeight_period_identity`](ArchimedeanHeightAndPeriods.lean)).
     Choosing paths $\delta_1, \delta_2, \delta_p$ in the path-connected
     open domain $\Omega_S$ (`pathConnectedSpace_ellUniformDomain`, avoiding any lattice or
     half-lattice point such as $\omega_1$ or $\omega_1 / 2$ along the segment $[2 z_S, 3 z_S]$)
     furnishes fundamental period loops $\gamma_1, \gamma_2$ based at $2 S$, a path $p_S : 2 S \to 3 S$
     on the punctured elliptic curve, a rational factor $r_S > 0$ with real logarithm
     $\log r_S \in \mathbb R$, and an explicit integer residue-winding term $k_S \cdot (2\pi i)$
     recovered from the branch difference of $\int_{p_S} \xi_S$ in
     [`eight_mul_omega1_neronTateHeight_period_identity`](ArchimedeanHeightAndPeriods.lean):
     $$
     8 \omega_1 \hat h_E(S)
       = 2 \omega_1 \int_{p_S} \xi_S
         + 4 \omega_1 \Bigl(\int_{p_S} x\frac{dx}{2y}\Bigr)\Bigl(\int_{p_S} \frac{dx}{2y}\Bigr)
         - 4 \eta_1 \Bigl(\int_{p_S} \frac{dx}{2y}\Bigr)^2
         + 4 \lambda_S \omega_1 \int_{p_S} \frac{dx}{2y}
         + 2 \omega_1 \log r_S
         - k_S \omega_1 (2\pi i).
     $$
4. **Division-cover monodromy, Bashmakov–Sah isolation, $4 \times 4$ Heisenberg period representation,
   and arbitrary-rank regulator transcendence
   ([`EllipticDivisionCoverAndIsolation.lean`](EllipticDivisionCoverAndIsolation.lean),
   [`EllipticCoverKummerAndHeisenberg.lean`](EllipticCoverKummerAndHeisenberg.lean),
   [`NeronTateRegulatorTranscendence.lean`](NeronTateRegulatorTranscendence.lean)).**
   * *Finite étale $[m]$-division cover & Bashmakov–Sah isolation:* Over $K_{\mathrm{gauss}} = \mathbb Q(i)$,
     lifting $-I_2 \in \operatorname{SL}_2(\mathbb F_\ell)$ to $\sigma_1 \in G_{\mathbb Q(i)}$
     with $\sigma_1^{\ell^n}|_{E[\ell^{n+1}]} = -I_2$ and combining Northcott mod-$\ell$ independence
     in $E(\mathbb Q(i)) / \ell E(\mathbb Q(i))$ with compactness constructs single commutators
     $\tau_1 = [g_1, \sigma_1], \tau_0 = [g_0, \sigma_1] \in G_{\mathbb Q(i)}$ fixing
     $E[\ell^{n+1}]$ and all division points of $Q_i$ ($i \ge 1$) for every $n$, while shifting
     $Q_0 / \ell$ in two independent directions $(2, 0)$ and $(0, 2)$.
   * *Unipotent $4 \times 4$ Heisenberg extension:* Using a small circle loop $\gamma_{\mathrm{res}}$
     of residue $+1$ around $z_S$, the depth-$1$ de Rham–Betti comparison matrix on the punctured
     elliptic cover factors through an invertible $4 \times 4$ period block $\Pi_S$, and applying
     `LoopD.DQual.assembled` to the Legendre relation $\omega_1 \eta_2 - \omega_2 \eta_1 = 2\pi i$
     and the two third-kind quasi-period loop identities proves
     ([`GHom_eq_heisenberg4_of_fix_torsion`](EllipticCoverKummerAndHeisenberg.lean)) that every
     $\tau \in G_{\mathbb Q(i)}$ fixing $E[\ell^\infty]$ acts on $\Pi_S$ by the **non-abelian
     $4 \times 4$ unipotent Heisenberg group**
     $$
     \mathcal H_4(u, v, r) =
     \begin{pmatrix}
       1 & 0 & 0 & u \\
       0 & 1 & 0 & v \\
       -2v & 2u & 1 & r \\
       0 & 0 & 0 & 1
     \end{pmatrix} \in \operatorname{GL}_4(\mathbb Z_\ell),
     \qquad
     [\mathcal H_4(u_1, v_1, r_1), \mathcal H_4(u_0, v_0, r_0)]
       = \mathcal H_4\bigl(0, 0, 4(u_1 v_0 - v_1 u_0)\bigr).
     $$
     Consequently $\gamma_{\mathrm{heis}}^m = [\tau_1, \tau_0]^m$ acts trivially on every
     $\mathbb G_m$ logarithmic frame (`exists_gm_log_vertex_trivial_on_double_commutator`) and
     shifts the $(0, 0)$ entry of $(8\omega_1) H_{\mathrm{BSD}}(Q)$ by
     $+16 m \omega_1 (2\pi i) \Delta_0$ ($\Delta_0 \equiv 4 \not\equiv 0 \pmod \ell$), while
     Kummer additivity on $Q_0 + Q_j$ cancels the shift identically on **every** off-diagonal and
     $(i, i)$ ($i \ge 1$) entry! Applying [`det_add_single_zero_zero`](CanonicalHeightFoundations.lean)
     and `LoopD.DQual.assembled` to the homogenized annihilating polynomial over the combined
     `Drive.Vertex.sigma` produces infinitely many roots whenever the cofactor
     $\operatorname{Reg}_{\mathrm{BSD}}(E, Q_{\ge 1}) > 0$ is non-zero, completing the proof.
