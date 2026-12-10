---
status: obstructed
related: [birch-swinnerton-dyer]
---

# Birch and Swinnerton-Dyer conjecture in analytic and Selmer rank at least two

Checked on 2026-12-11. For an elliptic curve $E/\mathbb{Q}$, the Birch and Swinnerton-Dyer
conjecture remains open whenever $\operatorname{ord}_{s=1} L(E, s) \ge 2$, as do general finiteness
of $\Sha(E/\mathbb{Q})$ and the full leading-term formula beyond analytic rank $\le 1$
(Gross-Zagier 1986, Kolyvagin 1990) and Selmer corank $\le 1$ (`openai/math` Oct 2026;
Colliot-Thelene and Skorobogatov, [arXiv:2612.02859v1](https://arxiv.org/abs/2612.02859v1);
Burungale and Kezuka, [arXiv:2612.05177v1](https://arxiv.org/abs/2612.05177v1)). Recent rank-2
investigations include finite-prime $\Sha[p^\infty] = 0$ checks for $p < 30000$ on $y^2 = x^3 + 39x$
(Chang and Xiao, [arXiv:2611.38422v1](https://arxiv.org/abs/2611.38422v1)) and the rank-2 CM
two-variable Katz/Rubin height and BDP-regulator theory on $E_D : y^2 = x^3 - Dx$ (Calonge
Fabregat, [arXiv:2611.09192v1](https://arxiv.org/abs/2611.09192v1)).

## Verified obstructions in analytic and Selmer rank at least two

- **Unified symplectic Cassels-Tate radical barrier at $s^\circ \ge 2$ (`TruthMines/BSDHigherRankBarriers/SymplecticSelmerBarrier.lean`).**
  On concrete finite primary symplectic groups $\bigoplus_i (\mathbb{Z}/p^{n_i}\mathbb{Z})^2$
  ($n_i \ge 1$, $p$ prime), the radical of the alternating pairing restricted to $p$-torsion equals
  $p \cdot (\Sha_{\mathrm{nd}}[p^2])$ (`shaGroupInRadical_iff_pMulP2Torsion`). Because the
  Cassels-Tate pairing vanishes on $\Sha(E)[p^\infty]_{\mathrm{div}}$, $s^\circ \le 1$ without
  external $\Sha$-finiteness permits $(\operatorname{rank} = 0, \operatorname{corank}\Sha_{\mathrm{div}} = 1)$
  (`corank_at_most_one_allows_single_divisible_sha`, matching `arXiv:2612.02859v1` Lemma 1.1 and
  `arXiv:2610.09370v1` Remark 4.2). At every $s^\circ \ge 2$, every threshold $M$, and every
  sub-maximal rank $s^\circ - 2k$ ($1 \le k \le \lfloor s^\circ / 2 \rfloor$), a single finite-$\Sha$
  model simultaneously realizes $\operatorname{rank} = s^\circ - 2k$, $\#\Sha_{\mathrm{nd}} > M$,
  and nonzero $\Sha_{\mathrm{nd}}[p]^\circ$ with identical first-descent invariants
  (`higher_rank_first_descent_indistinguishability`).
- **Single-step definite anticyclotomic rank-2 level-raising, dihedral $\lambda$-shift, and three-way corank-2 ambiguity (`TruthMines/BSDHigherRankBarriers/AnticyclotomicRankTwoBarriers.lean`).**
  Starting from an analytic-rank-2 newform $f/K$ ($\varepsilon(f/K) = +1$), raising the level at any
  single prime $\ell \nmid N$ either flips $\varepsilon(g/K) = -1$ when $\ell$ is $K$-inert or
  violates $K \hookrightarrow B'$ when $\ell$ is $K$-split (`definite_single_prime_level_raising_obstruction`),
  whereas in $\mathrm{Gal}(K_\infty^-/\mathbb{Q}) = \Gamma^- \rtimes \{1, \tau\}$ every element of
  the $K$-inert Frobenius coset satisfies $(\gamma\tau)^2 = 1$ (`dihedral_anticyclotomic_coset_sq_eq_one`)
  and split BDP congruences $\overline{G} = \overline{E}_\ell \overline{F} \ne 0$ satisfy
  $\lambda(\overline{G}) = \lambda(\overline{E}_\ell) + \lambda(\overline{F})$. Moreover, with
  unrestricted divisible-$\Sha$ corank, $\operatorname{corank}_{\mathbb{Z}_p} \operatorname{Sel}_{p^\infty}(E/K) = 2$
  plus Kato's bound $\operatorname{rank} E(\mathbb{Q}) \le 2$ and vanishing twist Selmer corank
  permits both $(0, 2)$ and $(1, 1)$ alongside $(2, 0)$ (`corank_two_kato_bound_three_way_ambiguity`),
  so even $1 \le \operatorname{rank} E(\mathbb{Q})$ does not rule out $(1, 1)$ without an
  independent proof of divisible-$\Sha$ evenness.
- **Anticyclotomic height rank-asymmetry vanishing, sesquilinear sign flip, and $2 \times 2$ $p$-adic logarithm degeneracy (`TruthMines/BSDHigherRankBarriers/TwoVariablePadicHeightReduction.lean`, `CMSesquilinearHeightReduction.lean`).**
  Any $\tau$-odd rational anticyclotomic $p$-adic height pairing vanishes on both $M^+ \times M^+$
  and $M^- \times M^-$ (`odd_pairing_self_eigenspace_vanishing`), and every $(r^+ + r^-) \times (r^+ + r^-)$
  off-diagonal block matrix has $\det = 0$ whenever $r^+ \ne r^-$
  (`offDiagonalBlockMatrix_det_eq_zero_of_ne`), with $X^{r^+ - r^-} \mid \det(X G_{\mathrm{cyc}} +
  \beta G_{\mathrm{anti}})$ in $R[X]$ (`alpha_pow_dvd_two_variable_height_pencil_det`). Across any
  conjugation eigenbasis, $\det(G_{\mathrm{sesq}}) = (-1)^{|S^-|} \det(G_{\mathrm{bil}})$ flips sign
  for odd $|S^-|$, making literal bilinear BDP formulas incompatible with $q_p = q_\infty$
  (`literal_bilinear_bdp_incompatible_with_regulator_equality`), while $2 \times 2$ $p$-adic
  logarithm matrices admit all four entries nonzero with $\det = 0$
  (`rank_two_padic_log_all_entries_nonzero_yet_singular`, `arXiv:2611.09192v1` §9.1).

## Surviving hypotheses

- **Unconditional divisible-$\Sha$ evenness over $\mathbb{Q}_p$ at inert CM/RM primes and Bertolini-Darmon two-prime Selmer collapse (`EndomorphismDivisibleShaParity.lean`, `BertoliniDarmonReciprocityReduction.lean`).**
  Directly over $\mathbb{Q}_p$, quadratic endomorphisms $J^2 = s \cdot I_\delta$ with residue
  non-square $s$ force $\delta = \operatorname{corank}_{\mathbb{Z}_p} \Sha[p^\infty]_{\mathrm{div}}$
  to be even independently of Mordell-Weil rank (`even_dim_of_matrix_sq_eq_nonsquare_scalar`,
  `padic_intCast_nonsquare_of_zmod_nonsquare`), verified unconditionally for Gaussian CM curves
  $E_\alpha : y^2 = x^3 - \alpha x$ over $\mathbb{Q}(i)$ at every prime $p \equiv 3 \pmod 4$,
  Eisenstein CM curves $A_\beta : y^2 = x^3 + \beta$ over $\mathbb{Q}(\sqrt{-3})$ at every odd prime
  $p \equiv 2 \pmod 3$, and $\mathbb{Q}$-rational RM abelian surfaces at inert primes. Paired with
  two-prime Bertolini-Darmon Poitou-Tate reciprocity (`bertoliniDarmonSelmerLinearEquiv` giving
  $\operatorname{Sel}(K, E[p^n]) \simeq (\mathbb{Z}/p^n\mathbb{Z})^2$ when
  $\operatorname{Sel}^{[\ell_1, \ell_2]} = 0$), exhibiting one point of infinite order eliminates
  the $(1, 1)$ profile and collapses the entire $p$-primary $\Sha$
  (`inert_endomorphism_corank_two_one_point_collapse`, `selmer_dim_two_even_divSha_complete_collapse`).
- **Two-variable Katz/Rubin height identities and rank-2 CM sesquilinear regulator equality (`TwoVariablePadicHeightReduction.lean`, `CMSesquilinearHeightReduction.lean`).**
  Over any ring with $\iota^2 = -1$, the directional height matrix $(a - b)H - (a + b)\iota J$ has
  determinant $(a - b)^2 \det H - (a + b)^2 j^2$ (`katz_three_direction_height_pencil_det`,
  `arXiv:2611.09192v1` Theorem A), Rubin's elliptic-unit vector $x^* = \operatorname{adj}(H - \iota J)\ell$
  satisfies $\ell \cdot x^* = Q_\lambda^{\mathsf{T}} H Q_\lambda = h^+(Q_\lambda)$
  (`rubin_elliptic_unit_zero_log_height_identity`, Theorem B), and proving $q_p(E_D) = q_\infty(E_D)$
  (`arXiv:2611.09192v1`, Conjecture 3.8) remains strictly equivalent to the sesquilinear
  Agboola-Castella formula $\Xi^2 = q_p s_F$ (`sesquilinear_agboola_castella_iff_regulator_equality`,
  Theorem 7.4).
