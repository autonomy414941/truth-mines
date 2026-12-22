# Carry-free addition in generalized signed-digit representations

This is [Track 7, `circuit-and-proof-complexity`, item 2](../../../FOUNDATIONS.md#7-complexity-classes-circuits--lower-bound-tools-circuit-and-proof-complexity).
The theorem formalizes two-stage addition of two **supplied** words in
[B. Parhami, IEEE Transactions on Computers 39 (1990), §III,
Algorithm 1 and Theorem 1](https://ccdc.ece.ucsb.edu/Faculty/Parhami/pubs_folder/parh90-ieeetc-gsd-red-numb.pdf#page=4)
([DOI 10.1109/12.46283](https://doi.org/10.1109/12.46283),
[alternate scan](https://userpages.cs.umbc.edu/phatak/645/supl/parhami-GSD-article-1990.pdf#page=4)).
It claims no new arithmetic algorithm or external open-problem result.

## Exact applicability and complete numerical result

[Classification](Classification.lean) proves the published exact
applicability on the entire digit interval `[-a,b]`. With a radix r≥2,
nonnegative a and b, and positive redundancy ρ=a+b+1−r, the algorithm
is applicable iff r>2 and ρ≥2, with ρ≥3 required when a=1 or b=1.
This necessity applies only to the specified two stages: choose the
outgoing transfer from the supplied position sum alone, then absorb
the full allowed incoming interval without another transfer.
It is not a limitation on arbitrary ways to add.

The paper's equations (1), (3) and (4) give the absorbed digit, transfer
interval and interim margins. [Transfer](Transfer.lean) implements those
inequalities by a clipped integer quotient, a specific valid choice
rather than a claim that the paper fixes a unique rule. The interval
of position sums is exactly the set obtained by adding two allowed
digits, as shown in [Words](Words.lean). Both endpoint digit conditions
are proved, and keeping the high position gives the **untruncated**
ordinary integer sum, including negative inputs and sums.

## The same actual circuit provides every position

[Theorem](Theorem.lean) proves `parhamiSuppliedDigits`,
`canonicalAdderBound` and the end-to-end `canonicalAdderSum`. For a fixed digit
alphabet of size A, one existing `MultiCircuit ℤ` works on every input
pair of a given width n. It has at most **(5A²+1)n+1** arithmetic
operations and physical horizon at most **5A²+1**, independent of n.
These are certified upper bounds, not claims of optimal resource use.

* [Basis](Basis.lean) multiplies the two supplied one-hot digit
  coordinate vectors pairwise. Only the product for the original
  supplied pair evaluates to one. Both digit coordinates read these
  same actual product wires through the existing weighted
  input-combination circuit. Each position uses A² pair products
  and two weighted sums, which account for 5A² binary operations.
* [Batch and timing](Batch.lean) use the existing physical
  [`spliceDag`](../Composition.lean), whose [clock bound](Timing.lean)
  measures every gate. All initial encodings start at tick zero,
  so the global horizon is bounded by the maximum local horizon,
  regardless of the number of declared lanes.
* [Readout](Readout.lean) adds each interim digit to its previous, less significant neighbor's
  outgoing transfer, in physical time at most one additional tick.
  The first incoming and the last interim digits are zero. No
  readout gate is an operand of another readout gate.

The input encoding supplies the usual one-hot coordinates; outputs
are **only the n+1 integer-valued digits**, not one-hot outputs or a
separate scalar sum. The full sum is their mathematically interpreted
radix value, not another wire on the circuit. The theorem does not
charge, supply or analyze an encoding conversion or re-encoding for
another circuit. The resource bounds are for the existing binary
integer arithmetic gates and permitted scalar leaves of that model,
not bit-level gates or a VLSI timing model. The separately proved
ordinary binary adder is not modified.

```lean
import TruthMines.Core.Complexity.ArithmeticCircuit.SignedDigitAddition.Theorem
open TruthMines.Core.Complexity.DivisionFree.SignedDigitAddition
#check parhamiSuppliedDigits
#check canonicalAdderSum
```
