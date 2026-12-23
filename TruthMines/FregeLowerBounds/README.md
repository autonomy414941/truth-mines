# Frege proof systems: the superpolynomial lower-bound problem and its verified baseline

**Status: work in progress. This package does not resolve the open problem.** It fixes a faithful
Lean 4 model of the problem and machine-checks the currently best known lower bound, so that any
future attack has a checked statement and a checked baseline to start from.

## The open problem

A *Frege system* (Cook–Reckhow) is a finite set of sound schematic inference rules over a finite
complete basis of Boolean connectives that is implicationally complete. Whether Frege systems are
*polynomially bounded* — whether some fixed polynomial bounds the symbol length of the shortest
proof of every tautology in terms of the length of the tautology — is open; a positive answer
would give $\mathrm{NP} = \mathrm{coNP}$.

- S. A. Cook, R. A. Reckhow, *The relative efficiency of propositional proof systems*,
  J. Symbolic Logic 44 (1979), 36–50.
- J. Krajíček, *Bounded Arithmetic, Propositional Logic and Complexity Theory*, CUP 1995, §4.4.
- S. R. Buss, *Some remarks on lengths of propositional proofs*, Arch. Math. Logic 34 (1995),
  377–394.

The best unconditional bounds for unrestricted-depth Frege systems are $\Omega(n)$ proof lines and
$\Omega(n^2)$ symbols. No superlinear line bound and no superquadratic symbol bound is known.

## Contents

- [Defs.lean](Defs.lean): bases, formulas, substitution, Frege rules, sequence-like derivations,
  proof size, `FregeSystem`, `FregeSystem.PolynomiallyBounded`, and the statement of the open
  problem `SuperpolynomialFregeLowerBound` (a `Prop`, not a theorem).
- [ActiveSubformula.lean](ActiveSubformula.lean): soundness; replacing an inactive formula by a
  variable maps proofs to proofs (`Derivation.map_repl`); the active-subformula bound
  `FregeSystem.essential_bound` for every Frege system over every basis.
- [MethodLimit.lean](MethodLimit.lean): essential formulas are subformulas, hence the quantities
  bounded by `essential_bound` never exceed $|\tau|$ and $|\tau|^2$ (`essential_sum_le_sq`): the
  method stops at the quadratic barrier. In terms of depth: all subformula occurrences of $\tau$
  together have size at most $|\tau| (\mathrm{depth}(\tau) + 1)$ (`Formula.sum_size_subs_le`,
  `essential_sum_le_size_mul_depth`), so the quadratic bound is an effect of nesting depth and
  the method gives nothing beyond $|\tau| \log |\tau|$ for tautologies of logarithmic depth.
- [Quadratic.lean](Quadratic.lean): `FregeSystem.quadratic_lower_bound` — for any basis with a
  negation connective, the towers $\neg^{2n} T$ need $\ge (2n+1)/c_F$ lines and $\ge 2n^2/c_F$
  symbols, with $c_F$ the total symbol size of the rules of $F$.
- [Simulation.lean](Simulation.lean): Frege systems over the same basis simulate each other with
  at most quadratic blow-up in size (`FregeSystem.simulation`); polynomial boundedness is
  independent of the system over a fixed basis (`FregeSystem.polynomiallyBounded_iff`).
- [Hilbert.lean](Hilbert.lean), [HilbertSystem.lean](HilbertSystem.lean): the Hilbert calculus over
  $\{\to, \neg\}$ with Kalmár's completeness proof; it is a Frege system (`hilbert`), its basis is
  finite and complete (`inBasis_finite`, `inBasis_complete`), and
  `hilbert_quadratic_lower_bound` gives $2n^2 \le 32 \cdot \mathrm{size}(\pi)$ for proofs of
  $\neg^{2n}(p_0 \to p_0)$.
- [Main.lean](Main.lean): over $\{\to, \neg\}$ the open problem for all Frege systems is
  equivalent to `¬ hilbert.PolynomiallyBounded`
  (`forall_not_polynomiallyBounded_iff_hilbert`).
- [Game.lean](Game.lean), [GameBound.lean](GameBound.lean), [GameProof.lean](GameProof.lean): the
  Prover–Adversary game of Pudlák and Buss (*How to lie without being (easily) convicted and the
  lengths of proofs in propositional calculus*, CSL 1994). `Forces s d ρ` says the Prover can
  force a simple contradiction from the record `ρ` within `d` queries of size at most `s`.
  `FregeSystem.forces_of_proves`: a proof with $m$ lines gives a strategy with
  $O(\log m)$ queries. `FregeSystem.not_polynomiallyBounded_of_adversary` and
  `not_polynomiallyBounded_hilbert_of_adversary`: **adversary criterion** — if for every $k$ some
  tautology $\tau$ has no Prover strategy with $k \lceil \log_2 |\tau| \rceil + k$ queries of
  size at most $|\tau|^k + k$, the system is not polynomially bounded. The game is sound and
  complete (`Forces.not_of_truthful`, `exists_forces_iff_tautology`). No Adversary strategy
  beyond $O(\log n)$ rounds is known for any tautology family; constructing one is the open
  problem.
- [GameConverse.lean](GameConverse.lean): the converse (Pudlák–Buss; Krajíček, *Proof Complexity*,
  CUP 2019, Lemma 2.2.3), so that the criterion is an **equivalence**. A Prover strategy with $d$
  queries of size at most $s$ unfolds into a tree-like proof with at most $2^d (2d + 6) + 1$ lines
  of size $O(|\tau| + d s)$ (`Forces.exists_proof`, in an auxiliary Frege system;
  `exists_hilbert_proof_of_forces` for the Hilbert calculus). Hence a Frege system over
  $\{\to, \neg\}$ is polynomially bounded iff for some $k$ the Prover wins on every tautology
  $\tau$ within $k \lceil \log_2 |\tau| \rceil + k$ queries of size at most $|\tau|^k + k$
  (`FregeSystem.polynomiallyBounded_iff_forces`), and the open problem over $\{\to, \neg\}$ is
  equivalent to the existence, for every $k$, of a tautology on which the Adversary survives that
  long (`forall_not_polynomiallyBounded_iff_adversary`). This restates the open problem; it does
  not advance it. `not_forces_of_large_arg`: the size bound on the queries cannot go below the
  size of the tautology — if an immediate subformula of $\tau$ is larger than the bound, the
  Prover never wins.
- [TowerAdversary.lean](TowerAdversary.lean): a worked Adversary. For the towers
  $\neg^{2n} T$ the Prover needs at least $\log_2(2n)$ queries, whatever their size
  (`not_forces_tower`): the Adversary hides a single truth-table violation among the $2n$
  negations and each answer keeps half of the candidate positions. This is the game form of the
  linear bound on proof lines.
- [CountingLimit.lean](CountingLimit.lean): why that technique stops there. The Prover's task is a
  total search problem with constant-size certificates inside $\tau$: every labelling that makes a
  tautology false violates a truth table at a connective occurrence of $\tau$
  (`exists_defect_of_label_false`). Hence among any finite family of such labellings a
  $1/(|\tau| \cdot 2^{r+1})$ fraction is consistent with one and the same contradictory record
  (`exists_contradictory_common`, $r$ a bound on the arities), and an argument that only counts
  surviving candidate labellings cannot certify more than $\log_2 |\tau| + r + 1$ rounds.
- [Certificate.lean](Certificate.lean): the algebraic certificate of a Prover strategy. Replace
  every connective by the multilinear extension of its truth table (`Formula.arith`; over
  $\{\to, \neg\}$: $v(\neg A) = 1 - v(A)$, $v(A \to C) = 1 - v(A) + v(A)\,v(C)$, `arith_neg`,
  `arith_imp`), with values in an arbitrary ring, commutative or not. For a record $\rho$ let
  $P(\rho)$ be the ordered product of the factors $v(A)$ (label true) and $1 - v(A)$ (label
  false); a record is a *clash* if it gives both labels to some formula. `Forces.clashSum`: if
  the Prover wins from $\rho$ within $d$ queries of size at most $s$, then $P(\rho)$ is a sum of
  at most $2^{d+r}$ polynomials of clash records with at most $|\rho| + d + r$ entries of size at
  most $s$ ($r$ a bound on the arities); all coefficients are $1$.
  `FregeSystem.clashSum_of_proves`: a proof of $\tau$ with $m$ lines writes $1 - v(\tau)$ as such
  a sum with $d = O(\log m)$. `forall_not_polynomiallyBounded_of_not_clashSum`: **algebraic
  criterion** — if for every $k$ some tautology $\tau$ and some ring have $1 - v(\tau)$ not of
  this form with $2^{k \lceil \log_2 |\tau| \rceil + k}$ records of
  $k \lceil \log_2 |\tau| \rceil + k$ entries of size $|\tau|^k + k$, no Frege system over
  $\{\to, \neg\}$ is polynomially bounded. This is the simulation of Frege systems by the ideal
  proof system (Grochow–Pitassi, *Circuit complexity, proof complexity, and polynomial identity
  testing: the ideal proof system*, J. ACM 2018; non-commutative form: Li–Tzameret–Wang,
  *Characterizing propositional proofs as non-commutative formulas*, SIAM J. Comput. 2018) read
  off from the game. It is an interface, not a lower bound: no family meeting the hypothesis is
  known. `one_sub_eq_geom` records why truncation does not help: modulo the $(K+1)$-st power of
  the ideal generated by the $x_i (1 - x_i)$ the element $1 - v(\tau)$ is always a sum of $K$
  clash polynomials over the single formula $\tau$.
- [DefectRank.lean](DefectRank.lean): the same criterion with the Prover's formulas eliminated.
  The *defects* of ring elements $x_i$ are the commutators $x_i x_j - x_j x_i$ and the
  idempotence errors $x_i^2 - x_i$; `DefectSum x K a` says that $a$ is a sum of at most $K$ terms
  $p\,g\,q$ with $g$ a defect and $p$, $q$ arbitrary. Arithmetized formulas commute and are
  idempotent up to defect sums whose length is the product of the sizes (`defectSum_comm_arith`,
  `defectSum_idem_arith`), so the polynomial of a clash record with $\ell$ entries of size at
  most $s$ is a defect sum with at most $(\ell + 1) s^2$ terms (`defectSum_of_clash`,
  `ClashSum.defectSum`). For square matrices over a field whose defects have rank at most $r$, a
  defect sum with $K$ terms has rank at most $K r$ (`rank_le_of_defectSum`).
  `forall_not_polynomiallyBounded_of_defect_rank`: **defect-rank criterion** — if for every $k$
  some tautology $\tau$ and some matrices $X_i$ with all defects of rank at most $r$ have
  $\operatorname{rank}(1 - v(\tau)(X))$ larger than $r$ times an explicit polynomial in
  $|\tau|$, no Frege system over $\{\to, \neg\}$ is polynomially bounded. Again an interface and
  not a lower bound. Remarks that are not formalized: on perturbations of rank $\rho$ of
  commuting idempotent matrices the rank of $1 - v(\tau)$ is at most $\rho$ times the number of
  variable occurrences of $\tau$; for commuting diagonal matrices and one further matrix the
  commutator bound is the rank bound for formula size (Razborov, *Applications of matrix methods
  to the theory of lower bounds in computational complexity*, Combinatorica 1990), which is
  submodular and therefore at most linear in the number of variables (Razborov, *On submodular
  complexity measures*, 1992), so the further matrix is diagonal plus small rank. Whether any
  matrices meet the hypothesis is open.

## Modelling conventions

- Size counts occurrences of connectives and variables. Writing variable indices in binary
  changes sizes by at most a logarithmic factor after renaming variables, so polynomial
  boundedness is unaffected.
- A proof is a list of formulas (most recent first), each obtained from earlier lines by a
  substitution instance of a rule; `F.Proves π τ` asks that `τ` occurs in `π`.
- Independence of the basis (Reckhow's theorem) is not formalized; `SuperpolynomialFregeLowerBound`
  therefore quantifies over all finite complete bases and all Frege systems over them.
