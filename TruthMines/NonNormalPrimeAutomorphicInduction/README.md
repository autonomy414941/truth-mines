# Target: Non-Normal Prime-Degree Automorphic Induction into $\mathrm{GL}_p(\mathbb{A}_F)$

**Target Main Theorem (global assembly in `Main.lean` pending Track 1 global `GL_n` interfaces; local Satake dominance/rigidity, Mackey + critical-half-plane Hecke nonvanishing, and critical-line boundary-phase elimination machine-checked in Lean 4 with `0 sorry`).** Let $F$ be an arbitrary number field, let $p \ge 5$ be an odd prime, and let $E/F$ be a non-normal
degree-$p$ field extension whose solvable Galois closure $L/F$ has Galois group
$G = \operatorname{Gal}(L/F) \cong C_p \rtimes C_d \le \mathrm{AGL}_1(\mathbb{F}_p)$ ($d \mid (p - 1)$, $d \ge 2$),
with cyclic intermediate subfield $K = L^{C_p}$ and generator $\sigma$ of $C_p = \operatorname{Gal}(L/K)$.

Let $\chi : E^\times \backslash \mathbb{A}_E^\times \to S^1$ be any unitary Hecke character of $E$, and set
$\chi_L := \chi \circ N_{L/E}$. Because $\gcd(p, d) = 1$ and all Sylow subgroups of $G = C_p \rtimes C_d$ are cyclic,
$H^2(G, S^1) = 0$ and Hilbert's Theorem 90 ($H^1(G, C_L) = 0$) imply that whenever the relative character
$\chi_L^{\sigma - 1}$ has finite order $m$, $\chi$ decomposes as $\chi = \chi_{\mathrm{fin}} \cdot (\nu \circ N_{E/F})$
where $\chi_{\mathrm{fin}}$ is a finite-order Hecke character of $E$ of the same relative order $m$ and
$\nu : F^\times \backslash \mathbb{A}_F^\times \to S^1$ is an arbitrary unitary Hecke character of $F$
(finite-order, algebraic, or non-algebraic Maass), reducing $\mathrm{AI}_{E/F}(\chi) = \mathrm{AI}_{E/F}(\chi_{\mathrm{fin}}) \otimes (\nu \circ \det)$
to the finite-order relative-order-$m$ core.

For every finite relative order $m$ in the four families:

1. **$d = 2$ ($G \cong D_{2p}$, every odd prime $p \ge 5$) and $m \in \{2, 3\}$**,
2. **$d = 3$ ($G \cong C_p \rtimes C_3$, every prime $p \equiv 1 \pmod 3$) and $m = 2$**,
3. **$p = 5$, $G \in \{D_{10}, F_{20} = C_5 \rtimes C_4\}$ (every solvable non-normal quintic) and $m \in \{2, 3\}$**,
4. **$p = 7$, $G \in \{D_{14}, C_7 \rtimes C_3, \mathrm{AGL}_1(\mathbb{F}_7) = C_7 \rtimes C_6\}$ (every solvable non-normal septic) and $m = 2$**
   (descending along $K \xrightarrow{3} K_1 \xrightarrow{2} F$ where $K_1 = K^{C_3}$ has $[K_1 : F] = 2$),

cyclic Arthur–Clozel induction and descent produce a candidate $\Pi \in \mathrm{Cusp}(\mathrm{GL}_p(\mathbb{A}_F))$
whose unramified Satake parameters satisfy $B_v^\ell = A_v^\ell$ and $\det B_v = \det A_v$, and single-ratio
Rankin–Selberg trace dominance + critical-line boundary-phase elimination force $B_v = A_v$ at **every**
unramified place $v \notin S$ of $F$.

## Relation to External Literature (Full-Text Verified)

- **Arthur–Clozel** (*Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*,
  Ann. of Math. Studies **120** (1989), Ch. III, Thms. 4.2 & 6.2): establishes cyclic prime-degree
  induction and descent along subnormal chains only; in $G = C_p \rtimes C_d$ ($d \ge 2$), the stabilizer
  $H = C_d$ of $E = L^H$ satisfies $N_G(H) = H$ (`stabilizer_normalizer_eq_self`) and is never subnormal.
- **M. Harris** (*Invent. Math.* **134** (1998), 177–210, [`doi:10.1007/s002220050262`](https://doi.org/10.1007/s002220050262))
  and **D. Goel** ([`hexagon:2612.02004v1`, Theorem C](https://hexagonmath.org/pdf/2612.02004v1)):
  require regular algebraic Hecke characters with strictly distinct infinity weights over CM / totally real
  fields, excluding the finite-order weight-$0$ core $\chi_{\mathrm{fin}}$ (which has $p$ identical weights).
- **H. H. Kim** (*Invent. Math.* **156** (2004), no. 3, 495–502, [`doi:10.1007/s00222-003-0340-5`](https://doi.org/10.1007/s00222-003-0340-5);
  cf. **S. Wang**, [`arXiv:math/0301074`](https://arxiv.org/pdf/math/0301074)): constructs non-normal $A_5$
  quintic automorphic induction only for characters pulled back from $F$ ($\chi_L^{\sigma - 1} = 1$) via
  $\mathrm{Sym}^4 \pi$ assuming a modular icosahedral $\mathrm{GL}_2$ base form $\pi$; does not cover solvable
  $C_p \rtimes C_d$, $p \ge 7$, or nontrivial relative order $m \in \{2, 3\}$.
- **D. Goel** ([`hexagon:2612.02011v1`](https://hexagonmath.org/pdf/2612.02011v1)): `§6.3` (p. 17) explicitly
  excludes $D_{10}$ and $F_{20}$, `Theorem 6.2(3)` (p. 18) explicitly excludes $D_{14}$, and
  `Propositions 7.2–7.3` (pp. 22–23) require a Heisenberg-type normal subgroup of square order $n^2$ on which
  all non-scalar powers have $|\operatorname{tr} \rho(g)| = 1$. **D. Goel**
  ([`zenodo:25184837`](https://doi.org/10.5281/zenodo.25184837)) covers only ranks $2$ and $3$
  ($\mathrm{GL}_2, \mathrm{GL}_3$) strong isobaric base change for $\{2, 3\}$-groups and Artin holomorphy in
  degrees dividing $6$ and $12$. **D. Goel**
  ([`hexagon:2612.05362v2`](https://hexagonmath.org/pdf/2612.05362v2)) proves GRH for algebraic Weil
  $L$-functions without constructing $\mathrm{GL}_p$ automorphic transfers.
- **B. Liu** ([`arXiv:2612.28560v1`, Corollary 38.12 & Theorem 38.13](https://arxiv.org/pdf/2612.28560#page=209)):
  proves non-normal prime-degree automorphic induction **only** for $(p = 5, G \in \{D_{10}, F_{20}\}, m = 2)$
  via $\mathrm{Sp}_4(\mathbb{C}) \to \mathrm{SO}_5(\mathbb{C})$ and Kim's $\Lambda^2 \mathrm{GL}_4$. Liu's
  scalar-power descent lemma (`Lemma 16.1`, p. 58) requires $|\operatorname{tr} A^j| = 1$ for all
  $m_{\mathrm{tot}} \nmid j$, which fails at $j = \ell$ on non-normal monomial inductions. Because $p \ge 5$
  is prime and $H = C_d$ satisfies $N_G(H) = H$, $\operatorname{Ind}_H^G(\chi_{\mathrm{fin}})$ is neither
  induced from any proper normal/subnormal subgroup nor a nontrivial tensor product, so no finite-order
  $\chi_{\mathrm{fin}}$ in $(D_{2p}, p \ge 7, m = 2)$, $(D_{2p}, p \ge 5, m = 3)$, $(C_p \rtimes C_3, m = 2)$,
  $(F_{20}, m = 3)$, or $(\mathrm{AGL}_1(\mathbb{F}_7), m = 2)$ is covered by any known solvable Strong Artin
  result (Langlands–Tunnell in degree $2$, JPSS in degree $3$, Martin/Ramakrishnan in degree $4$, or Liu in
  $(p = 5, m = 2)$).

## Machine-Checked Lean 4 Modules (`0 sorry`) and Remaining Track 1 Assembly

- **`AntipodalTraceDominance.lean` (Machine-checked, `0 sorry`)**:
  Proves `SatakeParameter`-level power-trace dominance `‖tr(B^j)‖² ≥ ‖tr(A^j)‖²` ($\forall j \ge 1$) and
  spectrum rigidity `B = A` across **all six** family steps directly on
  `TruthMines.Core.NumberTheory.Automorphic.SatakeParameter N`:
  `dihedralQuadratic_satake_dominance_and_rigidity` ($D_{2p}, m = 2, \forall p$),
  `dihedralCubic_satake_dominance_and_rigidity` ($D_{2p}, m = 3, \forall p$),
  `metacyclicCubicQuadratic_satake_dominance_and_rigidity` ($C_p \rtimes C_3, m = 2, \forall p \equiv 1 \pmod 3$),
  `frobenius20Quadratic_satake_dominance_and_rigidity` ($F_{20}, p = 5, m = 2$),
  `frobenius20Cubic_satake_dominance_and_rigidity` ($F_{20}, p = 5, m = 3$), and
  `agl1SevenQuadratic_satake_dominance_and_rigidity` ($\mathrm{AGL}_1(\mathbb{F}_7), p = 7, m = 2$ along
  $K_1 = K^{C_3} \to F$).
- **`MackeyEndomorphism.lean` (Machine-checked, `0 sorry`)**:
  Constructs `AffineMetacyclic p Hd`, proves self-normalizing non-normality
  `stabilizer_normalizer_eq_self`, conjugate disjointness `stabilizer_inter_conj_eq_bot`,
  degree decomposition `mackey_degree_identity`, uniform coboundary order `coboundary_order_invariant`,
  and — connecting directly to `ExtendedRiemannHypothesis.dedekindZeta_criticalLine` and
  `classFieldTheory` — proves unconditional nonvanishing on $\operatorname{Re}(s) > 1/2$ for every
  nontrivial finite-order Hecke $L$-function (`nontrivialHeckeL_analytic_and_ne_zero_of_re_gt_half`) and
  every Mackey endomorphism $L$-product (`mackeyEndomorphism_L_analytic_and_ne_zero_of_re_gt_half`).
- **`BoundaryPhaseComparison.lean` (Machine-checked, `0 sorry`)**:
  Proves critical-line pole unimodular cancellation (`criticalLine_meromorphic_phase_ratio`),
  bad-place $S^1$ unimodularity without bad-place Ramanujan (`badPlace_linear_factor_conj_ratio_norm`),
  archimedean Stirling balance (`archimedean_stirling_exponent_and_phase`), Fatou $L^2((T, 2T])$
  boundary transfer (`fatou_dyadic_L2_boundary_transfer`), strict uniform circle Fourier contraction
  `sup_n ‖f̂(n)‖ ≤ q < 1` and $\ell^1$ summability (`periodic_exp_phase_uniform_contraction`,
  `summable_fourierCoeff_expPhaseMap`), prime-log frequency uniqueness for arbitrary real $b \in \mathbb{R}$
  via `PrimeLogs.prime_mult_independent` (`primeLog_frequency_at_most_one_match`), and complete
  dyadic good-prime phase elimination (`boundary_phase_good_prime_elimination`).
- **`Main.lean` (Planned final global assembly — not yet formalized)**:
  Awaits the Track 1 `TruthMines/Core/NumberTheory/Automorphic` global interfaces for completed
  Rankin–Selberg $\Lambda(s, \Pi \times \widetilde{\Pi})$ functional equation, Strong Multiplicity One on
  $\mathrm{Cusp}(\mathrm{GL}_p(\mathbb{A}_F))$, and Arthur–Clozel prime-degree cyclic automorphic
  induction/descent so the end-to-end global transfer closes with zero conditional wrappers.
