# Linear reset bound for EDS automata with transitive Abelian units

## Result

[Statement.lean](Statement.lean) states and [Solution.lean](Solution.lean) (via [Main.lean](Main.lean)) proves `abelian_units_reset_bound`. Let a
complete synchronizing DFA on $n\ge1$ states have transition monoid in
EDS. If the monoid contains a transitive Abelian subgroup of
permutations, then the reset threshold is at most $2n-3$ for $n\ge2$,
and zero if $n=1$. The alphabet size is unrestricted and the length
counts only original letters.

For example, if a word induces a full cycle, that permutation
generates a transitive cyclic subgroup of the transition monoid. The
word need not be a single letter. The bound is not asserted to be
sharp within the Abelian-unit subclass. The unrestricted strongly
connected EDS linear upper bound remains open.

## Proof

1. Reuse the stable-congruence induction of
   [the strongly connected EDS log-linear bound](../EDSStrongLogLinear/README.md).
   For state-equivalence debt $n-e$, take a simple rational head of the
   span of differences. The EDS block action gives code classes and
   connected coloured Hamming charts. If there are $r$ codes and $c$
   charts, the direct charge is on $q=r-c>0$; the two recursive debts
   sum to $n-e-q$. The quotient inherits the image of the Abelian unit
   subgroup. [Debt.lean](Debt.lean) implements the induction with the
   strict direct allowance $2q-1$, treating zero debt separately.
2. Each chart stabilizer is transitive on its fibre. Aggregate the
   coordinate names by its orbits. The quotient by each aggregate
   stabilizer represents one projection, without assuming any action
   on an aggregate is faithful. The one-name edge gaps generate the
   joint image by axis elements, giving the full Cartesian product
   [ChartProduct.lean](ChartProduct.lean). The nonconstant factors
   are either one-colour cliques or cycles of size at least four.
   The cycle classification compares the supports of the two
   commuting edge-gap differences and shows that every live gap
   is the same gap or its inverse on the factor
   [ChartCycle.lean](ChartCycle.lean).
3. A refined return node records a connected component after deleting
   one colour, not merely a value of that colour. Paths avoid the
   corresponding unique feeder when transported through the suffix.
   In particular the next image lies in the selected component
   **inside the actual old image**, not just in an ambient fibre
   [Refined.lean](Refined.lean). The local count is at most $S$, the
   sum of nonconstant factor sizes: in a clique the components are
   points, and in a cycle a component is labelled by the next cut.
   The other Cartesian factors remain connected, and translations
   between charts give the global return-node bound $cS$
   [TransportCount.lean](TransportCount.lean).
4. Some original letter, acting from some chart, drops an active
   colour of its output chart. Otherwise an active block trace
   would survive every word, including a reset. This first letter
   saves one refined return. Each clique locks in one cut; each
   cycle locks in at most two, first to a proper projection and
   then at a boundary of the actual projected image. Prepending
   keeps the output images nested, so previous locks persist
   [FactorLock.lean](FactorLock.lean).
5. Write $D$ for the sum of factor lock budgets, $S$ for the sum of
   nonconstant factor sizes, $m$ for the common chart size, and $c$ for
   the number of charts. The cost is at most $c((D-1)S+1)$, including the first
   letter and the final steer of length at most $c-1$.
   [Budget.lean](Budget.lean) proves $2m-(D-1)S\ge4$ from each clique
   having at least two vertices and each cycle at least four.
   Thus the direct charge is at most $2c(m-1)-1=2q-1$. Summing
   disjoint debts yields the claimed bound.

## Closest references

- [Volkov, Item B3](https://arxiv.org/html/2508.15655v4#S2) distinguishes
  strongly connected EDS automata. [Almeida and Steinberg,
  Corollary 4.3](https://www.cmup.pt/cmup/jalmeida/preprints/Almeida-Steinberg-Matrix_mortality_and_Cerny-Pin_conjecture.pdf)
  gives $n(n-1)/2$ for general EDS automata.
- [Dubuc](https://www.numdam.org/item/ITA_1998__32_1-3_21_0/) gives
  the quadratic bound $(n-1)^2$ for circular automata with a cycle
  letter, without the EDS hypothesis.
- [Wolf, Theorems 3–4, author version](https://doi.org/10.5281/zenodo.24207620)
  ([concept DOI](https://doi.org/10.5281/zenodo.24207619)) gives an exact
  bound for odd circular automata **without involutions**. A full
  even cycle has a power swapping pairs of states. The EDS theorem
  covers even circular automata and noncyclic Abelian regular
  subgroups, and does not extend Wolf's result without EDS.
- The [fixed-alphabet EDS rank bound](../EDSFixedAlphabet/README.md)
  and the strong log-linear bound above have different scopes.
