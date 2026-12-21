# Acyclic order cost for three-moment phase-type matching

Let $X$ be a positive-mean phase-type law of order $n \ge 1$ with raw moments $(m_1, m_2, m_3)$
and normalized coordinates $x = m_2 / m_1^2$ and $r = m_1 m_3 / m_2^2$. Set
$b_n = (n + 1) / n$ and $c_n = (n + 2) / (n + 1)$.

Under either consistent initial-atom convention (`allowAtom = false` for atom-free laws or
`allowAtom = true` when an atom at zero is allowed), `ph_matches_aph_succ` and
`minAPHOrder_eq_or_succ` show that every positive-mean $n$-phase moment triple admits an exact
acyclic phase-type match of order at most $n + 1$. When $n$ is the minimal PH order of the
triple, its minimal acyclic order is $n$ or $n + 1$. Orders $n = 1$ and $n = 2$ require no extra
phase (`matchesAPH_iff_matchesPH_one`, `matchesAPH_iff_matchesPH_two`). For every $n \ge 3$ and
$0 < t \le 1 / (n - 1)$, the rate-one feedback loop with $p = t^2$ gives a moment triple of
minimal PH order $n$ and minimal acyclic order $n + 1$ under both conventions
(`feedbackLoop_min_orders`). At $(n, p) = (3, 1 / 4)$,
this yields raw moments $(4, 24, 200)$ against the sharp three-phase acyclic cap $1792 / 9$
(`witness_three_quarter_separation`), matched in four atom-free phases by `rational4Phase200Rep`.

When removing an initial atom at zero while passing from general $n$-phase distributions to
atom-free acyclic distributions, `ph_with_atom_matches_atomFree_aph_add_two` proves that $n + 2$
phases always suffice. On the ratio boundary $r = c_n$ with $x > b_n$,
`mixed_boundary_min_atomFree_aph_order` establishes the exact crossover
$x_* = (n + 5) / (n + 2)$: the minimal atom-free acyclic order is $n + 1$ for $b_n < x < x_*$ and
$n + 2$ for $x \ge x_*$, with $n + 2$ attained at every order $n \ge 1$
(`mixed_gap_two_witness_every_order`).

Osogami and Harchol-Balter asked whether matching three moments with the fewest possible
phases can require a cycle. The order-three witness gives an affirmative answer.
[Original question, p. 526](https://www.cs.cmu.edu/~harchol/Papers/quasi-minimal-PH.pdf#page=3)

## Proof

- [`Representation.lean`](Representation.lean) formalizes continuous-time Markov subgenerators via
  the discrete maximum principle, proves equivalence between topological acyclicity and absence of
  directed cycles, and defines `PHRep`, raw moments, scaling, zero-thinning, state padding, and
  minimal order predicates.
- [`FirstReturnBounds.lean`](FirstReturnBounds.lean) proves the Aldous–Shepp variance inequality
  $x \ge b_n$, the third-moment ratio inequality $r \ge c_n$, and the Erlang and zero-thinned
  Erlang moment triples at equality (`ph_bounds_and_erlang_characterization`) by first-return block
  Schur elimination and Doob $h$-transform similarity (`doobPHRep`).
- [`SubsetMixtures.lean`](SubsetMixtures.lean) reduces every acyclic representation to a finite
  mixture over subsets of fixed exponential holding means (`aph_to_subsetMixture`), proves
  fastest-exponential extraction (`subsetMixture_extract_min`) and the centered cubic inequality
  (`sum_cubes_cap`), and establishes both the sharp Bobbio–Horváth–Telek compact-strip upper bound
  (`aph_compact_strip_upper_bound`) and the $(n + 1)$-phase atom-free boundary obstruction
  (`atomFree_aph_succ_boundary_obstruction`).
- [`Realizations.lean`](Realizations.lean) constructs upper-bidiagonal Coxian chains (`coxianRep`),
  Families A and B joined via the Intermediate Value Theorem
  (`strict_interior_matchesAPH_false_succ`), the two-state eigenvalue reduction, the cyclic
  feedback witnesses, and the atom-removal crossover theorems.
  [Experiment and analytic proof](../../experiments/cyclic-phase-moment-matching/README.md)

## Verification

`Questions.lean` registers `CyclicPhaseThreeMomentOrderGap`,
`AcyclicPhaseCompactStripUpperBound`, and `PhaseTypeAtomRemovalOrderCrossover` for `#frontier`.
From the repository root, build and audit the module with

```sh
lake build TruthMines.CyclicPhaseMomentMatching.Questions
python3 tools/verify_lean.py --compiled --jobs 2 --timeout 900 --json \
  TruthMines/Core/Analysis/WeightedVariance.lean TruthMines/CyclicPhaseMomentMatching/*.lean
```
