# Fixed-alphabet rank reduction in EDS

For a complete DFA with transition monoid in EDS, let $n$ be the
number of states, $k$ the number of letters, $r$ the minimum rank,
and $m=n-r$. With $L=1+\lfloor\log_2(m+1)\rfloor$, there is a word
of rank $r$ and length at most
$$
40m\bigl(L+1+\lfloor\sqrt{kmL}\rfloor\bigr).
$$
In particular the bound is
$O(m\log(m+1)+m^{3/2}\sqrt{k\log(m+1)})$, which is subquadratic for
every fixed alphabet size. No strong-connectivity, fixed-state, or
cycle assumption is needed.

[Statement.lean](Statement.lean) specifies the targets (including
Volkov's principal-ideal formulation of EDS and the integer budget) and
[Solution.lean](Solution.lean) exports `exists_minimum_rank_word`,
`fixedAlphabetRankBound`, the rank-one consequence
`resetThreshold_bound` for the standard reset threshold (via [Main.lean](Main.lean)),
and the analogous mortality bounds `partialInjectionBound` and
`partialInjectionBoundForty` for named partial-injection actions
(via [PartialBound.lean](PartialBound.lean)).

## Relation to the literature

[Volkov, item B3](https://arxiv.org/html/2508.15655v4#S2) identifies
the EDS class, records the unrestricted reset bound $n(n-1)/2$, and
highlights how little is known about lower bounds for fixed alphabets
or for strongly connected automata. [Almeida–Steinberg, Corollary 4.3](https://www.cmup.pt/cmup/jalmeida/preprints/Almeida-Steinberg-Matrix_mortality_and_Cerny-Pin_conjecture.pdf#page=9)
gives the unrestricted minimum-rank bound $m(m+1)/2$, which specializes
to $n(n-1)/2$ when $r=1$. The reset bound is sharp without an alphabet
restriction. The result here improves the upper bound for fixed alphabets;
it gives no matching lower bound and does not determine the optimal
exponent. It does not settle the case of strong connectivity with an
unrestricted alphabet.

The larger sink class in Volkov's B1 includes the quadratic binary
lower bounds of [Ananichev–Vorel](https://doi.org/10.25596/jalc-2019-153).
In the partial-automata formulation, the general unambiguous mortality
bound of [Kiefer–Mascle, Theorem 1](https://doi.org/10.1137/19M1250893)
is $n^5$. The binary quadratic lower-bound example in
[Ryzhikov, Section 4](https://arxiv.org/html/2405.19622v4#S4) allows
multiple live states to map to the same live state, unlike a partial
injection. Live registry and project checks did not identify the
fixed-alphabet EDS bound proved here.

## Partial-injection argument

- [Costs.lean](Costs.lean) uses the actual minimum length $R(S)$
  to kill a subset $S$, proves its Bellman inequality, and caps it
  by $m^2$. For analysis only, [PermutationBridge.lean](PermutationBridge.lean)
  completes each letter $a$ to a permutation $P_a$. The drift
  $\Delta_a(S)=R(S)-R(SP_a)$ has mean zero on each uniform layer
  and is at most 1. Thus $1-\Delta_a$ is a probability density
  whose relative entropy is at most $\ell=\log(1+m^2)$.
- [LayerSums.lean](LayerSums.lean), [Entropy.lean](Entropy.lean), and
  [CenteredMoments.lean](CenteredMoments.lean) compare the
  exponential moment of the centered hypergeometric overlap with
  sampling with replacement. For $S$ uniform on $j$-subsets,
  they give
  $$
  \mathbb E_j[\Delta_a(S)|S\cap U|]\le
    \sqrt{2\ell j |U|/m}.
  $$
- [Marginals.lean](Marginals.lean) expresses the difference of
  normalized insertion marginals under a completion as the sum of
  two neighboring-layer correlations. [Grounding.lean](Grounding.lean)
  bounds a marginal at an unused output by $1/(j+1)$.
  [CompletionPaths.lean](CompletionPaths.lean) takes a simple
  completed path to an unused output. Its origins partition by
  letter; the sum of the square roots of their normalized
  cardinalities is at most $\sqrt k$. This lets
  [DirectionalBound.lean](DirectionalBound.lean) and
  [HalfLayer.lean](HalfLayer.lean) sum the drift bounds, giving
  $\mathbb E R(S)\le 2m(1+2\sqrt{2\ell k})\sqrt m$ through the
  half-layer endpoint $\lceil m/2\rceil$.
- Apply this estimate in complementary half-layers to the
  original and transposed actions. [Midpoint.lean](Midpoint.lean)
  matches two strict majorities, and [TransposeSplice.lean](TransposeSplice.lean)
  reverses the transpose word so its genuine forward image lies in a
  set killed by the second word. The assembled word uses only the
  original letters, not their completions or additional transpose letters.

## EDS and rank transfer

The [Blocks/](Blocks/) modules establish the partial-injective
block action of an irreducible finite EDS representation, including
nonfaithful representations. A rectangular-support argument on
minimal nonzero matrix images gives a spanning direct sum with at
most the dimension many blocks. These modules adapt only the
dependencies of the previously checked
[irreducible block theorem](https://github.com/autonomy414941/truth-mines/blob/dde713999404c54423c052812d76e72ff3f0ee22/TruthMines/Research/EDSBlockForest/Irreducible.lean),
not the earlier draft's separate asymptotic claims. The classical
algebraic context is Almeida–Steinberg, Proposition 3.1 and
Theorems 4.1–4.2.

[MortalityTransfer.lean](MortalityTransfer.lean) concatenates
words for a nonzero proper invariant subspace and the quotient,
applying dimension induction and the superadditive budget.

[RankTransfer.lean](RankTransfer.lean) implements the
minimum-rank transfer behind Almeida–Steinberg, Proposition 2.3,
without choosing strongly connected components. The union $C$
of minimum-rank images is invariant. The quotient of the state
space modulo the coordinates supported on $C$ detects entry into
$C$, using dimension $n-|C|$. The span of indicator differences
of minimum-rank images tests rank on $C$, using dimension at most
$|C|-r$. Entry followed by the rank word has the total budget
$n-r$. [DFAConclusion.lean](DFAConclusion.lean) relates these
products to the actual words of the DFA.

## Verification

```sh
lake build TruthMines.Results.EDSFixedAlphabet.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/EDSFixedAlphabet/Statement.lean TruthMines/Results/EDSFixedAlphabet/Solution.lean
```
