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
anticyclotomic BDP-regulator equivalence on $E_D : y^2 = x^3 - Dx$ (Calonge Fabregat,
[arXiv:2611.09192v1](https://arxiv.org/abs/2611.09192v1)).

## Verified obstructions in analytic and Selmer rank at least two

- **Symplectic Cassels-Tate radical barrier at $s^\circ \ge 2$ (`TruthMines/BSDHigherRankBarriers/SymplecticSelmerBarrier.lean`).**
  On concrete finite primary symplectic groups $\bigoplus_i (\mathbb{Z}/p^{n_i}\mathbb{Z})^2$
  ($n_i \ge 1$, $p$ prime), the radical of the alternating pairing restricted to $p$-torsion equals
  $p \cdot (\Sha_{\mathrm{nd}}[p^2])$ (`shaGroupInRadical_iff_pMulP2Torsion`). While $s^\circ :=
  \dim_{\mathbb{F}_p} \operatorname{Sel}_p(E)^\circ - \dim_{\mathbb{F}_p} E(\mathbb{Q})[p] \le 1$
  forces $\Sha_{\mathrm{nd}}[p]^\circ = 0$ and $\operatorname{rank} E(\mathbb{Q}) = s^\circ$
  (`corank_at_most_one_collapses_sha`, matching `arXiv:2612.02859v1` Cor. 1.3), for every $s^\circ
  \ge 2$ and every threshold $M$, $\lfloor s^\circ / 2 \rfloor + 1$ distinct Mordell-Weil ranks and
  finite nondegenerate symplectic models with $\#\Sha_{\mathrm{nd}} > M$ share identical
  $(t, \dim \operatorname{Sel}_p, \dim \operatorname{Sel}_p^\circ, s^\circ)$
  (`higher_rank_first_descent_indistinguishability`), and neither rational isogenies nor quadratic
  base-changes can move a curve of rank $\ge 2$ into $s^\circ \le 1$.
- **Single-step definite anticyclotomic rank-2 level-raising, dihedral $\lambda$-shift, and corank-2 parity barriers (`TruthMines/BSDHigherRankBarriers/AnticyclotomicRankTwoBarriers.lean`).**
  Starting from an analytic-rank-2 newform $f/K$ ($\varepsilon(f/K) = +1$), raising the level at any
  single prime $\ell \nmid N$ either flips $\varepsilon(g/K) = -1$ when $\ell$ is $K$-inert
  (forcing $L(g/K, 1) = 0$) or violates $K \hookrightarrow B'$ when $\ell$ is $K$-split
  (`definite_single_prime_level_raising_obstruction`), explaining why Bertolini-Darmon (2005, Thm.
  4.2) requires admissible pairs of $K$-inert primes (`admissible_inert_pair_preserves_definite_regime`).
  Moreover, in $\mathrm{Gal}(K_\infty^-/\mathbb{Q}) = \Gamma^- \rtimes \{1, \tau\}$, every element
  $\gamma\tau$ in the $K$-inert Frobenius coset satisfies $(\gamma\tau)^2 = 1$
  (`dihedral_anticyclotomic_coset_sq_eq_one`), so $\mathrm{Frob}_{\mathfrak{l}/K} = 1$ yields
  zero mod-$p$ $\lambda$-shift (`inert_frobenius_factor_zero_modPLambda`), while split BDP
  congruences $\overline{G} = \overline{E}_\ell \overline{F} \ne 0$ with $\lambda(\overline{G}) = 0$
  force $\lambda(\overline{F}) = 0$ (`split_euler_factor_monotone_modPLambda`). Finally,
  $\operatorname{corank}_{\mathbb{Z}_p} \operatorname{Sel}_{p^\infty}(E/K) = 2$ combined with
  Kato's bound $\operatorname{rank} E(\mathbb{Q}) \le 2$, $\operatorname{rank} E^K(\mathbb{Q}) = 0$,
  $\#\Sha(E^K)[p^\infty] < \infty$, and even divisible-$\Sha$ corank admits the rank-0 model
  $\Sha(E/\mathbb{Q})[p^\infty]_{\mathrm{div}} \cong (\mathbb{Q}_p/\mathbb{Z}_p)^2$
  (`corank_two_kato_bound_allows_rank_zero_divisible_sha`), ruling out Xiong Wang's March 2026
  deduction of $\operatorname{rank} E(\mathbb{Q}) = 2$.
- **Bilinear vs. sesquilinear CM height sign discrepancy and $2 \times 2$ $p$-adic logarithm degeneracy (`TruthMines/BSDHigherRankBarriers/CMSesquilinearHeightReduction.lean`).**
  Across any conjugation eigenbasis with minus-eigenspace $S^-$, the sesquilinear and literal
  bilinear Gram determinants satisfy $\det(G_{\mathrm{sesq}}) = (-1)^{|S^-|} \det(G_{\mathrm{bil}})$
  (`sesquilinearGram_det_eq_neg_one_pow_mul_bilinearGram_det`), flipping sign whenever $|S^-|$ is
  odd (such as $(r^+, r^-) = (2, 1)$ on rank-2 $E_D : y^2 = x^3 - Dx$) and refuting the literal
  bilinear reading $\Xi^2 = -q_p s_F$ modulo $25$ on $(E_{56}, \mathbb{Q}(\sqrt{-31}), 5)$
  (`calonge_e56_mod25_refutes_bilinear_agboola_castella`, `arXiv:2611.09192v1` §8.7). In addition,
  unlike rank-1 Baker-Brumer nonvanishing, $2 \times 2$ $p$-adic logarithm matrices admit all four
  entries nonzero with $\det = 0$ whenever cross-ratios match
  (`rank_two_padic_log_all_entries_nonzero_yet_singular`, `arXiv:2611.09192v1` §9.1).

## Surviving hypotheses

- **Corank-2 one-point bootstrap reduction (`rank_two_at_corank_two_iff_positive_rank`).**
  Whenever $\operatorname{corank}_{\mathbb{Z}_p} \operatorname{Sel}_{p^\infty}(E/\mathbb{Q}) = 2$ is
  established (for instance via two-prime Bertolini-Darmon admissible inert-pair congruences or
  BDP Iwasawa main-conjecture divisibilities), symplectic parity of $\Sha(E/\mathbb{Q})[p^\infty]_{\mathrm{div}}$
  makes $\operatorname{rank} E(\mathbb{Q}) = 2$ and finiteness of $\Sha(E/\mathbb{Q})[p^\infty]$
  strictly equivalent to constructing a single rational point of infinite order
  ($1 \le \operatorname{rank} E(\mathbb{Q})$), motivating higher-order $p$-adic Gross-Zagier /
  Darmon-Rotger diagonal-cycle nonvanishing criteria in analytic rank 2.
- **Rank-2 CM sesquilinear regulator-ratio equality (`sesquilinear_agboola_castella_iff_regulator_equality`).**
  For fourth-power-free $D$ with $\operatorname{rank} E_D(\mathbb{Q}) = 2$ and good ordinary split
  primes $p \equiv 1 \pmod 4$, proving $q_p(E_D) = q_\infty(E_D)$ (Calonge Fabregat,
  `arXiv:2611.09192v1`, Conjecture 3.8) is strictly equivalent to the sesquilinear Agboola-Castella
  anticyclotomic BDP formula $\Xi^2 = q_p s_F$, reducing the leading-term compatibility to
  two-variable $p$-adic Rubin/Gross-Zagier height comparison on $(r^+, r^-) = (2, 1)$.
