# Permutation words in finite automata

The existing automaton model in `Automata.Basic` supports these shared
permutation-word constructions.

- `Basic`: injective-letter subalphabet (`Letter`), forward automaton,
  and transitivity of the permutation letters.
- `Orbits`: finite forward-word subset orbit (including the empty word), invariance and connectivity
  under permutation words, shortest escape from a forbidden set, incidence
  counting, a singleton bound and an overlap bound.
- `Letters`: inverse permutation-letter automaton, word reversal,
  transitivity backwards, and the word-reversal image/preimage identity.

The modules contain the original proof machinery used by
`TransitiveReset`, `OrbitReset`, and `SubcubicSynchronization`, now in a
single Core namespace. The single-letter defect bound, singular-letter cost estimates, recursive reset thresholds,
result-specific placement applications, and final estimates remain in the result packages.

The shared support-elimination, averaging, and cutoff machinery is in
[Placement/](Placement/README.md).
