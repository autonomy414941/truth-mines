# Parallel evaluation of field expressions

[Brent, *The Parallel Evaluation of General Arithmetic Expressions*, J. ACM 21
(1974), §4, Corollary 1](https://maths-people.anu.edu.au/~brent/pd/rpb022.pdf)
gives the evaluation time **4 log₂ n + 10(n−1)/p** for an expression with
`n` atom occurrences on `p ≥ 1` processors. Each arithmetic operation takes
one tick. This formalizes the published forward-evaluation theorem; it does
not make a numerical-stability claim.

## What the theorem computes

[`finiteProcessorRationalEvaluation`](Theorem.lean) constructs one shared
addition/multiplication circuit with numerator and denominator outputs.
The circuit is chosen before the input values **and** before the processor
count. Its wires are previous gates, fixed zero/one literals, or syntactic
source variables. The sum of the number of gates and the final readout is at
most **10(n−1)**. All gates fit a real wire-respecting processor schedule. A
single atom returns its input without a readout operation; every other
expression pays for one division after the scheduled gates finish.

[`evaluate_supplied`](Theorem.lean) connects both formal polynomial outputs
to Mathlib's ordinary `FirstOrder.Language.Term.realize` on the original
defined inputs. The source operations are +, × and /. Values of named
constant atoms (including signed constants) may be supplied like any other
input. Names may repeat; `n` counts occurrences, not distinct names.

The guard is necessary: `1/(1/0)` is undefined but its homogeneous output
is `(0,1)`. A test of the **final** denominator would accept that input.
The theorem guarantees agreement where the original term is defined. It
does not claim the circuit itself checks the source domain or charge the
parallel evaluator for parsing, compilation, communications or bit operations.

## How the construction meets the bound

* [Semantics](Semantics.lean) proves original-domain soundness of homogeneous
  coordinates; [Target](Target.lean) uses the actual `Term.restrictVar`,
  `MultiCircuit` and `CircuitDag.ProcessorSchedule` interfaces.
* [Projective](Projective.lean) distinguishes left from right division.
  [Decomposition](Decomposition.lean) cuts and reconstructs the **actual
  ordered syntax** at a chosen occurrence, not at every occurrence of a name.
* [Registers](Registers.lean), [Templates](Templates.lean) and
  [Packing](Packing.lean) reuse the division-free circuit's clock-preserving
  prefix extension. They count the new gates on one array, lift old wires
  and fold only known zero/one literals, never unknown input values.
* [MatrixAssembly](MatrixAssembly.lean) compiles all four entries of
  `outer × node × inner`. Both context matrices can arrive four ticks
  before the output; the sibling only needs to arrive two ticks before it.
  The [stencil work table](Stencils.lean) bounds the generic case by 28 gates;
  one elementary context needs at most 12, one identity at most 8, and two
  identities **zero**. At any size, the [actual one-frame branch in
  `assemble_large_context`](Compile.lean) bypasses the matrix stencils
  altogether: [`oneFrame_ext`](SynthesisPorts.lean) transfers the sibling's
  size and depth using literal equality of the entire prefix. This includes
  a four-atom sibling in the five-atom identity/identity boundary case.
* [ValueAssembly](ValueAssembly.lean) compiles both coordinates of a binary
  node and both rows of the matrix/vector action. [SmallBases](SmallBases.lean)
  realizes the sharpened one- to four-leaf bases. [Compile](Compile.lean)
  combines the ordinary and marked [joins](SynthesisJoins.lean) at all sizes.
  Its gates satisfy the separate work recurrences max(0,10n−19) and
  max(0,10n−29) and the integer time reserves in [Budget](Budget.lean).
* The [same layer scheduler](../LayerScheduling.lean) as the
  [division-free evaluator](../Brent.lean) assigns every gate an actual
  processor and tick. [Theorem](Theorem.lean) then pays for the readout
  and connects the result to the original partial semantics.
