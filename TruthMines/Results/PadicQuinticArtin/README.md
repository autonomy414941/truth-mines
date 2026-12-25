# Artin's Conjecture for Quintic Forms in $N \ge 26$ Variables over $\mathbb{Q}_7$

This package establishes Emil Artin's conjecture for homogeneous quintic forms ($d = 5$) in
$N \ge 26 = 5^2 + 1$ variables over the $7$-adic field $\mathbb{Q}_7$, determining the exact local
$u$-invariant $v_5(\mathbb{Q}_7) = 25$ and proving $7 \notin Y_5$ for the Ax–Kochen degree-5
exceptional prime set $Y_5$.

## Background and Prior Art

Emil Artin conjectured that every homogeneous form of degree $d$ in $N \ge d^2 + 1$ variables over
$\mathbb{Q}_p$ admits a nontrivial $\mathbb{Q}_p$-rational zero. While Ax and Kochen (1965) proved
that the set $Y_d$ of exceptional primes for degree $d$ is finite, and Terjanian (1966) found even-degree
counterexamples beginning at $d = 4, p = 2$, the prime-degree case $d = 5$ ($d^2 + 1 = 26$) has
been narrowed successively:

- **Leep & Yeomans (1996)** (*J. Number Theory* 57, 231–241): settled $p \ge 47$.
- **Heath-Brown (2010)** (*Proc. Lond. Math. Soc.* (3) 100, 560–584): settled $p \ge 17$.
- **Dumke (2017)** (*Math. Comp.* 86, 2469–2478): settled residue cardinalities $q > 9$ ($p \ge 11$),
  leaving $Y_5 \subseteq \{2, 3, 5, 7\}$.
- **2-adic counterexample at $p = 2$ (Dec 4, 2026)**: `hhmm-umr/artin-quintic-counterexample`
  (`PALOMAR-2026-12-04-000070`, `doi:10.5281/zenodo.24852840`) constructed a Lean-verified
  anisotropic quintic form in $27$ (hence $26$) variables over $\mathbb{Q}_2$, showing $2 \in Y_5$.

Prior to this package, all three odd primes $p \in \{3, 5, 7\}$ remained open. At $p = 7$,
Dumke's 4-variable elimination strategy hits a genuine obstruction: there exist $4$ orbits
($93{,}312$ forms under $S_4 \ltimes (\mathbb{F}_7^\times)^4$) of nonsingular-zero-free 4-variable
tournament quintics over $\mathbb{F}_7$. By lifting the projective clique extraction to $5$
variables (enabled unconditionally for $N \ge 26$ via Warning's Second Theorem and the triangle
vanishing property of singular quintics) and certifying that zero compatible 5-tuples of those
$93{,}312$ forms glue onto the boundary of a 5-simplex, we eliminate $p = 7$, narrowing the
degree-5 exceptional prime set to $\{2\} \subseteq Y_5 \subseteq \{2, 3, 5\}$.

## Architecture (4-Box Lean 4 + Certificate Split)

All $p$-adic analysis, lattice minimization, Hensel lifting, finite-field polynomial algebra,
Warning's Second Theorem, projective 5-clique extraction, and reduction to canonical 4-variable
tournament faces are machine-checked in Lean 4 (`0` `sorry`, `0` `native_decide`, standard axioms
only), linked directly to `certificates/quintic-artin-p7/manifest.toml`:

- `WarningTheorem.lean`: Formalizes Warning's sharp non-vanishing support bound and Warning's
  Second Theorem (`warning_second_theorem`: $|Z(f)| \ge q^{n - d}$ whenever $Z(f) \neq \emptyset$).
- `LinearPolynomialAlgebra.lean`: Formalizes linear substitutions `substLinear`, composition and
  chain-rule identities for `pderiv`, low-degree vanishing over finite fields, and subspace 1-jet
  coefficient vanishing (`coeff_eq_zero_of_subspace_singular_vanishing`: when $d < q$ and $f$ has
  only singular zeros on a subspace of codimension $k$, every monomial of degree $\le 1$ in the
  transverse $k$ variables vanishes).
- `PadicMinimization.lean`: Formalizes compactness of the primitive $\mathbb{Z}_p^N$-sphere, a
  global lower bound on the lattice weight $\mu(c, T) = 5 v_p(c) + v_p(\det T)$ of integral models
  $c \cdot (F \circ T) \in \mathbb{Z}_p[x_1, \dots, x_N]$ of an anisotropic quintic $F$ over
  $\mathbb{Q}_p$, Hensel lifting of nonsingular modulo-$p$ zeros (`PadicInt.hensel_lift`), and
  block-diagonal $p$-scaling on maximal zero subspaces (`exists_minimal_mod_p_quintic`: for $p > 5$
  and $N \ge 26$, $\dim_{\mathbb{F}_p} V + 6 \le N$).
- `SubspaceExtraction.lean`: Formalizes rectangular linear pullbacks (`pullbackCols`), the
  degree-5 triangle vanishing theorem (`triangle_span_vanishes`, using $2 + 2 + 2 = 6 > 5$), the
  linear submodule structure of `partnerSubmodule`, and inclusion-maximal zero-subspace avoidance
  extracting a 5-zero projective clique (`exists_five_zero_clique`).
- `Main.lean`: Formalizes coordinate-hyperplane restrictions (`dropCoord_isTournamentQuintic`),
  coordinate degree $\le 3$ pruning (`tournamentQuintic_deg_le_three`), Dumke's Lemma 5 binary edge
  dichotomy (`tournamentQuintic_edge_dichotomy`), kernel-checked classification of all $64$
  4-vertex tournaments into the $4$ canonical shapes (`four_vertex_tournament_shapes`), and the
  proof of `padic_quintic_artin_seven_of_certificate`.
- `Statement.lean` / `Solution.lean`: Core tournament-quintic certificate definitions and closed
  `Claim.padic_quintic_artin_seven_of_certificate` statement (`Statement.lean`), and the public
  theorem export `padic_quintic_artin_seven_of_certificate` (`Solution.lean`).
