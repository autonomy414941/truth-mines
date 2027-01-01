# Finite automaton letter cycles

The shared single-letter geometry of the two-cycle and bounded-cycle
reset proofs, without either Result's numerical restriction on the
number of cycles.

- [Definitions](Definitions.lean): nonempty forward-invariant sets,
  minimal directed cycles and repeated word evaluation.
- [Basic](Basic.lean): minimal cycle extraction, cardinality-many
  turns enumerate a cycle, entrance into a union meeting every
  closed set, and the single-cycle rotation-compression bound.
- [Flow](Flow.lean): landing after enough copies of the distinguished
  letter, integer flow, rational density and uniform indicator
  averages.

The cycle-specific two-grid formulas and number-of-cycles hypotheses
remain in their original Results. The shared weighted-variation
obstruction is in [Krylov](../Krylov.lean).
