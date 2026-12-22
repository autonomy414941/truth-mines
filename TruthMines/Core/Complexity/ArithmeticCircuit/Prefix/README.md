# Forward parallel prefix products

[Ladner and Fischer, *Parallel Prefix Computation*, J. ACM 27 (1980),
§2](https://doi.org/10.1145/322217.322232) construct a single graph for the
ordered products of all nonempty prefixes of a supplied sequence. For
every width `n > 0`, the shared binary product circuit proved here has
**fewer than 4n gates** and physical depth **exactly ⌈log₂ n⌉**.

**Use the result.** [`evaluate_together`](Evaluation.lean) supplies one circuit
with both the polynomial and arbitrary-semigroup specifications, retaining
its ordered words and scalar-free guarantee. This is the track’s
forward-evaluation interface for sharing ordered intermediate products
across output ports instead of duplicating an expression tree per output.

[`parallelPrefixEvaluation`](Theorem.lean) returns an
existing `MultiCircuit K (Fin n) (Fin n)`, chosen before any input values.
The ordered word read from output `i` is precisely the first `i+1` names.
No constants, padding inputs, copies of subcircuits or idle timing layers
are hidden in the count. [`evaluate_semigroup`](Evaluation.lean) evaluates
every real gate on supplied elements of any semigroup, without assuming
an identity or commutativity; `WithOne` is used only in stating the
comparison to the list product. The existing commutative polynomial
evaluator specializes to the same prefix products via
[`evaluate_supplied`](Theorem.lean).

**How the bounds are met.** The tight construction scans a ceiling left
half in relaxed mode and a floor right half in tight mode. The last left
port reaches its tight deadline, so one further level suffices to prepend
it to every right prefix. The relaxed construction scans consecutive
pairs, carrying an odd final singleton unchanged, then fills the missing
ports. Its last output is passed through from the grouped scan. Earlier
ports in both constructions are lifted along the real shared DAG rather
than recomputed.

* [Bounds](Bounds.lean) proves simultaneous upper work budgets for the two
  modes at every width. These are upper bounds, not an assertion that an
  existential network has exactly that many gates.
* [Batch](Batch.lean) and [Layer](Layer.lean) preserve the absolute physical
  clocks and ordered words on every real port, including pass-throughs.
* [SourceLists](SourceLists.lean), [Construction](Construction.lean) and
  [Reconstruction](Reconstruction.lean) prove the split and fill
  identities. [Networks](Networks.lean) proves the two modes together
  over arbitrary nonempty lists of live input wires. The lower bound on
  this graph's actual depth follows just from its last word of length
  `n` and binary growth along real paths; the proof does not use a
  processor schedule to manufacture equality.
* [Regression](Regression.lean) checks the actual fill requests, their
  words, and the last pass-through at widths 1, 2, 3, 5 and 8.

This formalizes a published forward-evaluation theorem. It does not
address optimal sizes, fan-out restrictions, layout or transducer simulation.
