# Collapsed Boolean Hierarchy Below PH (Oracle Separation)

Formalization of an oracle where the Boolean hierarchy over `NP` collapses to `P^{NP}` and `Difference UP`, remains strictly contained in the polynomial hierarchy (`PH`), and admits an explicit tally witness in `PH` (with unambiguous projections for both the language and its complement) outside both the Boolean closure of `NP` and `BPP^{NP}`, as well as defeating any prescribed countable family of polynomial-time coherent (quantum) query algorithms.

## Public Claims

- `TruthMines.Results.BooleanOracle.Claim.world` / `TruthMines.Results.BooleanOracle.world` ([Statement.lean](Statement.lean), [Solution.lean](Solution.lean)): existence of an oracle `A` satisfying `Oracle.Stack.World A`.
- `TruthMines.Results.BooleanOracle.Claim.quantum_world` / `TruthMines.Results.BooleanOracle.quantum_world` ([Statement.lean](Statement.lean), [Solution.lean](Solution.lean)): for every countable family `C : ℕ → Oracle.Stack.CircuitFamily`, existence of an oracle `A` satisfying `Oracle.Stack.World A ∧ Oracle.Stack.HardFor A C (5 / 12)`.

## Documentation

See the companion [manuscript](Proof.md) (solution to [Fortnow, Problem 5.4](https://lance.fortnow.com/papers/files/open-oracle-survey.pdf)) and [supplement](Details.md) (program model and direct approximation bound).

## Machine verification

The public interface is [Statement.lean](Statement.lean) (`Claim.world`, `Claim.quantum_world`) and the proof entrypoint is [Solution.lean](Solution.lean) (`world`, `quantum_world`, delegating to [World.lean](World.lean)). `world` holds without hypotheses. Its conclusion includes a single table, recovery from ordinary binary membership queries, the collapse, a strict separation witnessed by a tally language and a lower bound against every clocked randomized program. The construction uses choice. We make no claim about the computability of the table.

The Lean proof is organized as follows.

* [Endpoint](Endpoint.lean) proves the linear coefficient bound from a finite grid using Lagrange interpolation.
* [Selection](Selection.lean) proves the relevant identities and degree bound for averaging over independent selectors.
* [Exchange](Exchange.lean) proves that replacement on any fixed union of the adaptively chosen sets preserves uniform measure. The map exchanges two independent copies and need not be an involution.
* [Stability](Stability.lean) gives `simultaneous_resampling`. It quantifies over a finite family of tests and varying masking rules. The hypothesis is an explicit aggregate approximation budget. The conclusion chooses one assignment for all tests. The bound for a test is conditional on its overlap at that assignment.
* [Queries](Queries.lean) compares computations using a short positive certificate with those having a short certificate on both answers.
* [Slots](Slots.lean) proves the two-slot coding, hiding, and error estimates. This includes the exact hitting probability of a fresh word.
* [Frame](Frame.lean) advances the triangularity, dependency and error invariants through one layer. It compares a fixed variant with the reference at resampled words.
* [Network](Network.lean) proves that every final variant has exactly its designated missing row, marks are unique and the final answers decode from the two slots.
* [Propagation](Propagation.lean) advances the bounds on overlap and the number of changes per address.
* [Finite](Finite.lean) gives `finite_coding`. Every short existential query and direct address agrees with the same reference for all but a bounded number of possible erased rows. The set of exceptional rows can depend on the address or query.
* [Randomized](Randomized.lean) proves `Close.accepts_mass`. Averaging the fixed-transcript bound over random tapes bounds the sum of absolute acceptance changes.
* [Coherent](Coherent.lean) proves `Machine.probability_mass` by a hybrid argument. The query is an address-controlled bit flip. The interleaved maps preserve Euclidean length and distance. The sum of squared acceptance changes is at most 16 times the square of the query count times the per-address exception bound.

The hypothesis `Fits` in `finite_coding` concerns approximation of the reference functions alone. The modules below discharge that hypothesis and prove a uniform lower bound for the two kinds of acceptance maps.

## Low-degree approximation

The following modules give a direct proof for the networks needed here. The finite budget no longer relies on an externally assumed approximation theorem.

* [Restriction](Restriction.lean), [Packet](Packet.lean) and [Compression](Compression.lean) record a branch through the first live positive certificates, then prove recoverability of the original restriction.
* [Weight](Weight.lean) and [Switching](Switching.lean) prove a quantitative switching bound. A positive certificate of width at most w on each yes-input suffices. With all variables outside one random color fixed, the probability of failing to have width w certificates for **both** answers is at most 2⁻ʷ for a polynomial number of colors. The number of colors can be larger than in sharp switching lemmas.
* [Local](Local.lean) turns two-sided certificates into a sum of local functions, with degree bounded by the product of the two certificate widths.
* [Walsh](Walsh.lean) gives inversion, Parseval and vanishing of high-degree coefficients for local functions. [Buckets](Buckets.lean) bounds the spectral tail of a function by the sum of the expected tails on the buckets of **any** partition of its input bits.
* [Spectral](Spectral.lean), [Depth](Depth.lean) and [Approximation](Approximation.lean) handle layered positive tests and arbitrary input substitutions with short two-sided certificates. Truncation gives the mean absolute error estimate, and the local degree bound is preserved when grouping bits into words.
* [Wires](Wires.lean) and [Reference](Reference.lean) implement the complete family of probes as layered tests. Location comparisons are carried separately. Every intermediate board is covered, including tests of headers not yet written.
* [Budget](Budget.lean) proves `short_fits`. It discharges `Fits` for arbitrary short queries and headers on a bit-word alphabet, subject only to a numerical inequality on the dimensions and parameters.

## Parameters and the finite theorem

* [Rates](Rates.lean) and [Growth](Growth.lean) derive a polynomial degree and a polynomial bound on the exceptional sets. For fixed depth and polynomial clock, the number of tests and addresses may be exponential in any polynomial.
* [Profile](Profile.lean) proves `feasible_eventually`. The dimension inequalities hold simultaneously for all sufficiently large n. The accuracy parameter depends on the dimensions, before any choice of checks, headers or outer machine. `Feasible.coding` has no approximation hypothesis.
* [Outer](Outer.lean) proves `Feasible.defeat`. On some legal assignment the error of the given outer machine exceeds 5/12. Its hypothesis `Controlled` on the acceptance map holds for both the randomized and coherent models, including after a rewiring of the input addresses.

## From finite boards to one oracle

* [Alphabet](Alphabet.lean) defines binary keys, lengths, the two types of addresses and the `Library` of bounded query and header families. The admissible families need not be computable. [Extend](Extend.lean) proves default extension of a legal prefix.
* [Window](Window.lean) bounds the numbers of active keys. [Paint](Paint.lean) installs a local board by replacing all positions of each represented row or slot.
* [Wiring](Wiring.lean) proves that bounded direct and inner queries, including reads inside an inner query, give the same answers after translation. [Stage](Stage.lean) proves the prefix-extension lemma `extend_defeating`.
* [Diagonal](Diagonal.lean) proves `Oracle.diagonal`. For every such library and every countable list of observers with polynomially bounded access and the stated squared-change bound, there is one valid infinite table. Each observer makes error greater than 5/12 on arbitrarily long inputs, measured against the first bit of the unique missing row.

## Collapse and strict separation

Here the languages are sets of ordinary finite binary words. The class definitions use reductions to complete languages. The two parameters are any library of bounded positive and deterministic tests and any countable family of maps with polynomial output-length bounds. They need not satisfy any closure, universality or hardness assumptions.

* [Tags](Tags.lean), [Requests](Requests.lean) and [Tagged](Tagged.lean) construct two languages from a library. Their fixed tags include occupancy, row tests and Boolean operations. Parsing has explicit length guards. The original families remain accessible by a one-bit tag.
* [Tally](Tally.lean) proves the uniqueness of the suffix witnessing the correct answer, the absence of a suffix for the wrong bit, and unambiguity of the inner row test. This includes nonunary inputs.
* [Reductions](Reductions.lean) closes the seed maps under fixed encodings. The grammar has a total enumeration and polynomial output lengths.
* [Boolean](Boolean.lean) proves that, on every valid table, the full Boolean closure of the inner reductions equals their differences, their complemented differences, differences of slot tests, and the header reductions. The same statement about differences holds for any class between the slots and the inner reductions.
* [Hierarchy](Hierarchy.lean) adds bounded projections with a fixed integer exponent to the Boolean operations. The tally language and its complement require just one projection each. The observer enumeration includes every header reduction.
* [Separation](Separation.lean) proves `Oracle.separation` for every choice of parameters. On a single table, the collapse holds, the Boolean closure is strictly contained in the hierarchy with projections, and every header reduction disagrees with the tally witness infinitely often. Other prescribed observers fail on arbitrarily long inputs too.

## Binary machine specialization

The public entrypoint is [Solution](Solution.lean) (with public claims in [Statement](Statement.lean) and implementation in [World](World.lean)). In particular, `world` asserts existence without any parameters or hypotheses.

* [Binary](Binary.lean) interprets membership in a binary language. Each valid location is reachable by a query of exactly the advertised length. The slot and raw occupancy tests have at most one accepting binary location on valid tables.
* [Stack](Stack.lean) defines binary programs with numbered lines, stacks, jumps, one guess or coin bit per step, and direct and inner membership queries. [Transcript](Transcript.lean) proves the length bound and the certificate bound for an actual adaptive execution.
* [Universal](Universal.lean) supplies the two bounded problems and the reductions. For every program and exponent, wrapping the input with the program and clock reduces nondeterministic and deterministic acceptance to the corresponding tagged language. Every clocked transducer is among the seed maps.
* [Paths](Paths.lean) sets unused choices to zero without affecting any configuration. This gives a single string per computation path. [Unambiguous](Unambiguous.lean) proves that the difference of two languages with unique accepting certificates suffices. The witness and its complement each have an unambiguous projection of a negative answer to an unambiguous test.
* [Experiments](Experiments.lean) handles every randomized program and exponent. It also translates finite coherent algorithms with addresses labelled by binary queries into observers. [World](World.lean) combines the results, and [Solution](Solution.lean) exports `world` and `quantum_world`, where `quantum_world` adds an arbitrary countable list of such circuit families.

The [supplement](Details.md) gives the paper arguments identifying the complete-language presentations with ordinary polynomial-time classes and explaining how the uniform BQP model fits the countable-list theorem. Those identifications are outside the Lean proof.
