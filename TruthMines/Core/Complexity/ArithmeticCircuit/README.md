# Division-free arithmetic gate DAGs

This is the circuit representation already used by the
[tetrahedron tensor package](../../../Results/TetrahedronCircuitExponent/README.md),
now available without importing that application. The namespace is
`TruthMines.Core.Complexity.DivisionFree`.

* [Basic.lean](Basic.lean) defines the topologically ordered gate DAG, wires, formal multivariate-polynomial semantics, and single- and multiple-output circuits over the same DAG. A wire may be reused; evaluating the formal polynomial is stronger than comparing it as a function on the base ring.
* [Composition.lean](Composition.lean) gives the original splice, pairing, finite combination and output-reindexing operations with their formal values and gate counts.
* [Accumulation.lean](Accumulation.lean) supplies the two recurrences already used by the four accumulator programs: append a gate for the sum or scaled product, or append a multiply/add pair for the weighted sum or dot product. A weighted linear form over any finite variable type is obtained from the same multiply/add program. The previous gate order, wires and output are preserved, not just the final polynomial.

Over a commutative ring `K`, evaluate a shared single-output circuit `c` at supplied inputs `v : V → K` with Mathlib's `MvPolynomial.eval v c.eval`. For ordinary Boolean and-inverter graphs, Lean's [`Std.Sat.AIG.denote assignment entry`](https://github.com/leanprover/lean4/blob/v4.35.0/src/Std/Sat/AIG/Basic.lean) already provides evaluation. The [existing bit encoding](../../Probability/ProbabilisticPolynomials.lean) sends a supplied Boolean AND value to multiplication of the input bits; no graph or evaluator is redefined.

This module does not define the [different notion of a circuit in an algebraic matroid](../../Algebra/Polynomial/Circuit.lean).

## Brent's finite-processor theorem

[Brent.lean](Brent.lean) proves the division-free theorem in
[R. P. Brent, J. ACM 21 (1974), §5, Theorem 2](https://maths-people.anu.edu.au/~brent/pd/rpb022.pdf).
For any addition/multiplication expression with `n` atom occurrences over a
commutative ring, one shared circuit with at most **2(n−1) gates** can be
evaluated on every **p ≥ 1 processors** in at most **4 log₂ n + 2(n−1)/p ticks**.
The input values and processor count do not change the circuit.

* `Brent.finiteProcessorEvaluation` proves [the exact specification](BrentEvaluation.lean):
  the circuit computes the same formal polynomial and can use only the names occurring
  **syntactically** in the source, even when ring cancellation erases an input.
  [Atom reindexing](BrentEvaluation.lean) preserves all gate indices, wires and timings.
* `Brent.evaluate_supplied` connects the same circuit and schedules to the original
  standard Lean `Expr.denote` on every supplied context. The cost is arithmetic
  evaluation, not parsing, compilation, communication or bit complexity.
* [Processor schedules](ProcessorSchedule.lean) check both actual predecessor wires
  and distinct processor slots. [Layer batching](LayerScheduling.lean) proves
  `u p ≤ m + (p−1)t` for `m` gates in `t` unrestricted layers.
* The construction follows [Brent 1973, Theorems 2.1 and 4.1](https://maths-people.anu.edu.au/~brent/pd/rpb018i.pdf):
  [value and marked-path cuts](BrentDecomposition.lean), [integer timing margins](BrentTimeBudget.lean),
  [clock-preserving gate extensions](BrentProgram.lean), [tagged affine coefficients and shared composition](BrentCoefficients.lean), and
  [the base cases and bounded induction steps](BrentBalancedSteps.lean). The outer multiplier
  times the side value is one gate wire used by both outputs; zero and one coefficients
  are tags, not free external scalar inputs.

```lean
import TruthMines.Core.Complexity.ArithmeticCircuit.Brent

open TruthMines.Core.Complexity.DivisionFree.Brent
#check finiteProcessorEvaluation
#check evaluate_supplied
```

## Migration from the tensor application

Formerly the declarations were under `TruthMines.TetrahedronCircuitExponent` after importing
`TruthMines.TetrahedronCircuitExponent.Circuit`. To use the same wire, DAG, evaluation,
and composition APIs, change that import and namespace:

```lean
import TruthMines.Core.Complexity.ArithmeticCircuit.Composition

open TruthMines.Core.Complexity.DivisionFree
#check MultiCircuit.eval_splice
```

The existing [Kronecker vector circuit](../../../Results/TetrahedronCircuitExponent/KroneckerVectorCircuit.lean) uses this smaller interface directly; importing its program and formal evaluation proof no longer imports any tensor-rank or tensor-exponent theorem. It uses Mathlib's `Fin.consEquiv` directly rather than maintaining a second copy. The existing [rectangular matrix multiplication module](../../../Results/TetrahedronCircuitExponent/RectangularMatMul.lean) imports the shared circuit layer for weighted forms and composition; it no longer depends on the application file that also defines the asymptotic circuit exponent.

## Field expressions with division

[Brent's 1974 §4, Corollary 1](FieldExpression/README.md) gives the companion
bound **4 log₂ n + 10(n−1)/p** for evaluating +/×/÷ expressions on their
original defined inputs. Two polynomial outputs share a single gate array;
for a non-atomic term the last division is charged, and one atom costs zero.
See [the proved finite-processor and supplied-input statements](FieldExpression/Theorem.lean).

## Ordered parallel prefix products

The [Ladner–Fischer ordered prefix evaluator](Prefix/README.md) uses one existing
product DAG to produce all prefixes of a supplied semigroup sequence, in strictly
fewer than 4n gates and depth exactly ⌈log₂ n⌉, with no scalar padding.

## Parallel binary addition

The [Ladner–Fischer adder](BinaryAddition/README.md) realizes the native sum
of two supplied binary words and the final carry, on one scalar-free graph
with ≤14n real XOR/AND gates and physical depth ≤2⌈log₂ n⌉+2.

## Carry-free addition of supplied signed digits

[Parhami's two-stage rule](SignedDigitAddition/README.md) has an exact
applicability criterion on every generalized signed-digit alphabet.
The shared integer arithmetic DAG uses linear work and width-independent
physical depth to add two supplied one-hot digit words. It outputs bounded
integer digits whose radix value equals the full, untruncated sum. The scalar
value is an interpretation of the digit outputs, not an extra circuit wire.

## Carry-save binary multiplication

[Wallace's multiplier](WallaceProduct/README.md) builds a shared scalar-free
XOR/AND circuit for the given unsigned product. It outputs the 2n product bits,
whose weighted interpretation is the exact integer product. The actual array
uses at most 12n²+28n+1 gates and has depth at most 8⌈log₂(2n)⌉+3, using the
existing parallel binary adder as its final stage.

## Paterson–Stockmeyer matrix polynomials

[Blocked Horner evaluation](MatrixPolynomial/README.md) applies the same
division-free DAG to supplied real coefficients and a supplied square
matrix. Shared powers give at most 2⌊√d⌋ matrix products
and linear total arithmetic operations at degree bound `d`. The
[Lean entry point](MatrixPolynomial/Theorem.lean) agrees with native Mathlib
matrix-polynomial evaluation.
