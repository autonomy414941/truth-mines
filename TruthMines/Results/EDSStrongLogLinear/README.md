# Strongly connected EDS automata: a log-linear reset bound

[Solution.lean](Solution.lean) (via [Main.lean](Main.lean)) proves the log-linear reset bound, with its
exact statement in [Statement.lean](Statement.lean).

For a strongly connected synchronizing complete DFA with an EDS
transition monoid and $n\ge 1$ states, the bound is
$$
\operatorname{rt}(A)\le 2(n-1)\lceil\log_2 n\rceil.
$$
The word uses only the original alphabet, which need not have bounded
size. The statement is about reset threshold; it does not assert a
linear bound, an optimal lower bound, or an all-ranks theorem.

## Closest results

[Volkov, item B3](https://arxiv.org/html/2508.15655v4#S2) describes
the EDS class, records the quadratic reset bound $n(n-1)/2$, and
highlights how little is known about lower bounds under strong
connectivity or a fixed alphabet. The quadratic upper bound is
[Almeida–Steinberg, Corollary 4.3](https://www.cmup.pt/cmup/jalmeida/preprints/Almeida-Steinberg-Matrix_mortality_and_Cerny-Pin_conjecture.pdf#page=9)
at minimum rank one, without strong connectivity or any alphabet
restriction. [PR #943](https://github.com/tomato414941/truth-mines/pull/943)
improves that bound at fixed alphabet size and arbitrary minimum rank;
it does not yield a log-linear bound for arbitrary alphabet size.
The proof reuses its irreducible EDS block theorem.

## Proof and formalization

Fix an integer $L$ with $n\le 2^L$. The proof inducts on $n-e$ for the stronger
claim that any chosen class of any stable equivalence relation $E$
with $e$ classes can be collapsed in at most $2(n-e)L$ letters.
The zero-debt case is immediate.

1. Span the differences of physical state basis vectors within
   $E$-classes, and take a nonzero simple quotient of that invariant
   rational space. The established EDS theorem gives a direct sum of
   blocks with partial-injective name action, including for nonfaithful
   representations. Use an anchor in each $E$-class to read coordinates
   of the projected difference. Pair differences do not depend on
   the anchor. Coordinate equality inside an $E$-class defines a
   stable equivalence relation $R$; joining codes that differ in one
   coordinate and taking components gives a stable relation $H$.
   Thus $R$ refines $H$, which refines $E$. Write $r=|Q/R|$, $c=|Q/H|$,
   and $q=r-c$. The one-block image probe from the irreducible theorem
   acts nontrivially on some generating state-pair difference, giving
   two distinct codes in one component and hence $q>0$.
2. A reverse graph has a node for each realized value of each active
   coordinate in each code component. A letter feeds at most one
   input coordinate to a given output coordinate. Follow the feeder
   backwards along a trajectory of a reset to the specified code.
   The reset acts by zero on differences, so the exact composite
   name map is empty. The reverse path must encounter a missing or
   inactive feeder; this is a terminal move that fixes the target
   value from its whole source component. Shorten the path by
   deleting repeated active nodes. Connected growth exposes at most
   one new coordinate value per new code, so the total number of
   active nodes is at most $2q$. All labels are original letters.
3. Maintain a suffix sending a freely chosen component into the
   desired output component. If its image has at least two codes,
   choose a varying coordinate and a nonempty fibre of at most half
   the current size. Prepend a short return to the appropriate
   feeding value, changing the suffix's source component. This
   halves the image. Only once at the end steer the given input
   component to the now-fixed source. If there are at least two
   nonsingleton components and no singleton, choose a smallest
   output component of size at most $n/2$ and use at most $L-1$
   return rounds; steering costs at most $c-1\le q$. With one component
   no steering is necessary; if a singleton is present, a shortest
   path to the singleton set visits at most $q$ nonsingleton
   components. This bounds the direct step by $2qL$.
4. First collapse the descended $E$-class in $Q/H$, using the
   induction hypothesis there and lifting the same literal word.
   After the direct step in $Q/R$, the image lies in one $R$-class.
   Collapse it by induction in $Q$. Both induction debts decrease
   because $q>0$, and the three charges sum using
   $n-e=(c-e)+(r-c)+(n-r)$.

[Coordinates.lean](Coordinates.lean) and [Charts.lean](Charts.lean)
construct the anchored code and cloud congruences. Equality within a
feeder fibre follows by subtracting two codes with the same anchor
before applying linear transport. A missing feeder gives a constant
output value, which need not be zero.

[Routing.lean](Routing.lean) counts distinct suffix-image codes and
proves both soundness and completeness of the short return routes;
[Direct.lean](Direct.lean) adds the single steering move.
[Instance.lean](Instance.lean) constructs the routing model from the
actual automaton. [Quotients.lean](Quotients.lean) carries the
idempotent-closure form of EDS along surjective quotient monoid maps
and proves that the three length budgets add exactly.

## Verification

```sh
lake build TruthMines.Results.EDSStrongLogLinear.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/EDSStrongLogLinear/Statement.lean TruthMines/Results/EDSStrongLogLinear/Solution.lean
```
