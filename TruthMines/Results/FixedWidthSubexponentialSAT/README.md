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
The closest announced result and comparator formalization are
[problem 378](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/378.md)
and its
[formal comparator](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/SubexponentialSAT.lean).
They are reference material only, not dependencies of this proof.
The precise scope here is the native repository's canonical binary CNF
and Mathlib's actual finite-stack Turing machine time, for all fixed
widths. No external Lean code was imported or copied.

Verification of the complete package, rather than any individual
stage, is the relevant acceptance condition.
