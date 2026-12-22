# Wallace's forward product of two supplied unsigned words

This is [Track 7, `circuit-and-proof-complexity`, item 2](../../../FOUNDATIONS.md#7-complexity-classes-circuits--lower-bound-tools-circuit-and-proof-complexity).
[The proved `suppliedWallaceProduct` theorem](Theorem.lean) formalizes the
ordinary carry-save product from [C. S. Wallace, *A Suggestion for a Fast
Multiplier*, IEEE TC EC-13 (1964), pp. 14–15](https://www.ece.ucdavis.edu/~vojin/CLASSES/EPFL/Papers/1_Wallace_mult.pdf).
The hardware architecture is published prior art, not a new mathematical
result. This implementation uses the ordinary unrecoded shift-and-add rows
with Wallace's triple-to-pair reduction, not Booth recoding. We formalize only multiplication of the two supplied operands,
not the division portion of the article.

For every positive width n, the same scalar-free `MultiCircuit (ZMod 2)`
works for every supplied pair of `BitVec n` operands. It returns **only
the 2n binary digits** of the product, and their ordinary weighted
integer interpretation is the full unsigned product. There is no
additional scalar product wire. The graph has size at most
**12n²+28n+1** and physical depth at most **8⌈log₂(2n)⌉+3**.
These are upper bounds for this implementation in the XOR/AND basis,
not exact gates, a bound on encoding/conversion, or a claim of
optimal circuit design.

## Numerical and physical invariants

* [Partial products](Partial.lean) are the original pairwise bit
  products at their shifted positions. Their weighted sum is exactly
  the product before any compression. [Initial](Initial.lean) builds
  them on one actual array; padded positions share the same one-gate
  zero wire. At width one, the sole row is paired with that shared
  zero row. This adds no gate beyond that already counted zero.
* A [physical cell](Cell.lean) takes three supplied row bits, reuses
  their intermediate XOR, and produces both parity and outgoing
  carry in five gates and at most three layers. The Boolean truth
  table in [Numerical](Numerical.lean) proves the weighted equality.
  A triple's total fits because it is nonnegative and at most the
  value of the entire array, which is the original product and fits
  in 2n bits. The top carry is therefore not silently dropped.
* [Each round](Rounds.lean) compresses disjoint triples and leaves
  all other rows numerically unchanged. Every triple still reads
  the availability of its original inputs, even when appended
  after a different triple's gates. This is a bound on true
  physical depths, not the length of the gate declaration array.
  [RowCount](RowCount.lean) gives the halving of excess over two
  in two rounds, with a total of at most 2⌈log₂(2n)⌉ rounds.
* [FinalAdder](FinalAdder.lean) splices the already proved
  [parallel binary adder](../BinaryAddition/README.md) and uses
  the [existing physical splice clock](../SignedDigitAddition/Timing.lean).
  Its 2n low outputs are the full product. The proof also checks
  that splicing preserves the scalar-free instruction set.

The first layer uses at most 2n²+1 gates. Each removed row costs
at most 5·2n gates, and there are at most n removed rows. The final
adder costs at most 28n gates, including any allocated intermediate
gates. Its physical horizon is at most 2⌈log₂(2n)⌉+2; the first layer
and the three ticks per compression round give the stated total.

```lean
import TruthMines.Core.Complexity.ArithmeticCircuit.WallaceProduct.Theorem
open TruthMines.Core.Complexity.DivisionFree.WallaceProduct
#check suppliedWallaceProduct
```
