# Forward addition of two supplied binary words

The [proved theorem `suppliedBinaryAdder`](Theorem.lean) realizes
[Ladner and Fischer, *Parallel Prefix Computation* (J. ACM 27, 1980), §4,
observation (1)](https://doi.org/10.1145/322217.322232). For **every n > 0**,
one circuit independent of its two supplied `BitVec n` operands computes
all n low bits of their sum and the final carry, with zero incoming carry.
It uses at most **14n binary XOR/AND gates** and physical depth at most
**2⌈log₂ n⌉+2**. This is an upper bound for the actual shared array,
not an exact count, a lower bound, a bound on compilation, or an assertion
about translating the result to a different gate basis.

The [target](Target.lean) uses the existing
[arithmetic DAG](../README.md) over `ZMod 2`: a single addition is XOR
and a single multiplication is AND. All operands and outputs are primary
inputs or earlier gate indices; there are no hidden scalar inputs.
`BitVec.getLsbD_add` and `BitVec.carry` specify ordinary numerical
addition independently of the network. We use XOR rather than the paper's
OR for the generate coordinate: generate and propagate are disjoint for
the given binary digits. The [carry proof](Carry.lean) establishes the
ordered composition directly against the native carry; OR and XOR need
not coincide on arbitrary pairs of Booleans.

## Where the physical bounds come from

1. The [input layer](Inputs.lean) uses at most 2n gates. A digit's
   unmodified XOR is saved. The first propagate is structurally absent
   because the incoming carry is zero, independent of either operand.
2. Translate the actual [ordered prefix DAG](../Prefix/README.md).
   A [packet of real wires](Signal.lean) records an ordered group, the
   generate wire and, optionally, its propagate wire. Absence means
   exactly that this group's *source positions* contain digit zero;
   an ordinary propagate wire can still evaluate to false.
   [Combining groups](Combine.lean) for a present right propagate costs
   one AND and one XOR for the generate coordinate and one more AND only
   if both propagates exist. If the right propagate is absent, reuse its
   generate wire and add no gate. The [actual-array induction](Compile.lean)
   bounds the time of every translated original wire by twice its
   original arrival plus one; old gate outputs are lifted, not copied.
3. [At least n−1 distinct source gates](Marked.lean) contain the first
   digit. The [work account](Budget.lean) saves at least one gate at
   each. [Readout](Readout.lean) adds no XOR for digit zero and at most
   n−1 final XORs overall. For a source with c gates and horizon d,
   [`assemble`](Theorem.lean) gives target size plus the number of marked
   gates at most 2n + 3c + (n−1), and target horizon at most 2d+2.
   Combining this with c < 4n and d = ⌈log₂ n⌉ proves the headline.

```lean
import TruthMines.Core.Complexity.ArithmeticCircuit.BinaryAddition.Theorem
open TruthMines.Core.Complexity.DivisionFree.BinaryAddition
#check suppliedBinaryAdder
#check assemble
```
