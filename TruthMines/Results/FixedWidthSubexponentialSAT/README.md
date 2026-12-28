# Native fixed-width SAT with zero infimal exponential rate

## Statement

`Statement.lean` specifies the binary-input/output version of the
fixed-width zero-exponential-rate theorem. For each natural number
`k` and each real `ε > 0`, one deterministic finite-alphabet Mathlib
`Turing.FinTM2` decides **all** binary words for the canonical
width-at-most-`k` CNF language, in actual symbol-step time bounded by

`C * (inputLength + 1)^d * exp (ε * distinctVariableCount)`.

The variable count is the number of distinct variables of the
original formula, not the maximum variable name, the number of
occurrences, or the formula's byte length. Malformed/noncanonical
encodings and clauses wider than `k` are rejected and have variable
count zero in the statement. Empty formulas and empty clauses are
included. The specification is unchanged.

The result is a zero *infimal* exponential rate, with the machine
allowed to depend on `k` and `ε`. It is not a claim of practical small
constants or a single uniform algorithm for growing clause width.

## Proof

The only theorem in `Solution.lean` is
`fixedWidthZeroExponentialRate : Claim.fixedWidthZeroExponentialRate`.
The proof uses the following components:

1. The actual binary parser, dense-name pass, canonical family
   representation and reduction tree preserve the complete canonical
   CNF language and the original distinct-variable count.
2. The IPZ reduction is replayed by a fixed-width sparse mask iterator,
   with the exact bounded-weight count and width/occurrence estimates.
   No search through all masks or oracle for a chosen leaf is used.
3. On each genuine sparse leaf, the machine either enumerates the
   bounded-support fallback or searches the entire finite balanced
   seed space and uses the separated grouped polynomial evaluation.
   The evaluator computes the integer label/rank tables, Hasse jet
   table, triangular interpolation, prime trial division and modular
   zero test. The analytic count is linked to these real executed
   commands.
4. Both the per-leaf rate and the sparse replay count have arbitrarily
   small exponential rate. All other sizes and costs are polynomial
   witnesses for fixed parameters. The witnesses are not inputs to
   the machine. The combined program preserves the immutable root,
   executes a separated array/register bank for each leaf, and
   accumulates the Boolean decision over the actual visited masks.
5. `CompleteRun.lean` combines parsing, rejection branches, actual
   initialization, replay and a one-bit output over the full binary
   language. `CompiledMachine.lean` lowers every execution to a
   genuine finite-alphabet TM2 and bounds binary input conversion,
   output conversion and final cleanup by the input and actual
   execution costs.

The native finite-register, scalar arithmetic and array macros use
ordinary finite-stack operations. There is no hypothetical unit-cost
SAT oracle, unproved integer arithmetic primitive, or additional
axiom.

## Closest prior work and scope

This is an independently written native machine-model formalization
of the fixed-width zero exponential rate result, **not a claim of
new mathematical priority** over the previously announced result.
For the sparsification component see Impagliazzo, Paturi and Zane,
*Which Problems Have Strongly Exponential Complexity?* (JCSS 2001),
especially the sparsification theorem,
[primary paper](https://shivakintali.github.io/papers/ETH.pdf).
The closest verified public formalization is the
[ETH package at commit 6bb031d7ecd6f25331359cd20e5d4333f389da9b](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/eth).
Its README reports checked proofs of `MainResults.ethIsFalse` and
`MainResults.mainTheorem`, depending only on the three standard Lean
axioms, as well as an independent-kernel comparator check. Its
counting theorem uses a genuine Mathlib finite-stack Turing machine
and is stronger than a fixed-width SAT decision result. Its standard
encoded-input formulation is promise-form on a canonically encoded
formula with a unary variable-count header, every variable occurring,
no repeated clauses, and explicit lower size bounds. The native
statement here instead uses compact binary variable names, width in
literal occurrences, repeated clauses, degenerate inputs, and total
classification of malformed or over-width words. These are
model/encoding differences, not a claim of new exponential-rate
asymptotics or new priority for refuting ETH.

The [announced problem 378](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/378.md)
and its pinned
[comparator statement](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/SubexponentialSAT.lean)
are also relevant reference material. The latter is a statement file
with an admitted proof and a different primitive-machine model; it
is not the checked proof of the theorem in this package. None of these
external Lean files is imported or copied. The comparison was checked
at the stated pins on 2026-12-28, including the public README and
challenge-statement descriptions. The previously published verified
theorem rules out treating this independent formalization as a new
external result.

Verification of the complete package, rather than any individual
stage, is the relevant acceptance condition.
