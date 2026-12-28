# Universal arithmetic circuits and Valiant's classes

The headline is the algebraic specialization and size/degree portion of
the degree-controlled universal circuit theorem in Forbes, Shpilka and Volk,
*Succinct Hitting Sets and Barriers to Proving Lower Bounds for Algebraic
Circuits*, Theory of Computing 14 (2018), Theorem 3.1
([article](https://theoryofcomputing.org/articles/v014a018/)).
They attribute the construction to Bürgisser (2000), §5.6, and Raz (2010).
Raz, *Elusive Functions and Lower Bounds for Arithmetic Circuits*,
Theory of Computing 6 (2010), Proposition 2.8
([article](https://theoryofcomputing.org/articles/v006a007/)), is a related
homogeneous multi-output statement with a different node bound; that
normal form and bound are not asserted here. The uniform polynomial-time
constructibility clause of the cited results is not formalized.
It applies to every field, including finite fields and characteristic two,
and to division-free circuits with subtraction. The class definitions use
Valiant, *Completeness Classes in Algebra*, STOC 1979.

## The native construction

Import `TruthMines.Core.Complexity.ArithmeticCircuit.Universal.Theorem`.
The main declaration `boundedDegreeUniversal` combines the quantified
scalar-specialization property and both degree bounds with the explicit
parameter and native gate counts.

The input is the existing formal-polynomial `DivisionFree.ArithmeticCircuit`,
not a formula or a polynomial-function proxy. For `n` input variables,
a gate budget `s`, and degree budget `d`, use `t = n+s+1` slots (variables,
gates and final output). The universal circuit stores a table of all
homogeneous components through degree `d`.

* `HomogeneousSpan.lean`: the native graded-ring convolution and the
  positive homogeneous slice span invariant along the actual DAG.
* `Construction.lean`: one shared gate array, building degree-one linear
  forms and each higher slice from products of strictly smaller positive
  complementary degree. Old outputs are forwarded, not recomputed. The
  `circuit_size` bound is at most
  `d * (t*(d+1)) * (2*n + 4*(d+1)*t^2) + (d+1)` internal binary gates.
* `Specialization.lean`: `specializes` proves every supplied native circuit
  of size at most `s` with output total degree at most `d` is reproduced
  identically by assigning scalars to the universal parameters. This is
  simultaneous for every slot and component; the circuit may have
  arbitrarily high-degree intermediate computations. Unused slots and
  invalid degree splits contribute zero.
* `Degree.lean`: `circuit_inputDegree`, `circuit_parameterDegree`,
  and `circuit_totalDegree` prove input degree at most `d`, parameter
  degree at most `max(1,2d-1)`, and combined degree at most `3d+1`.
  The number of parameters is
  `t + t*n + (d+1)*t*(d+1)*t*t`. This is one fixed graph with explicit
  polynomial size and degree bounds, independent of the target circuit.
  A native size counts binary gates; the corresponding explicit wire
  and leaf-occurrence count is at most linear in that size (two operands
  per gate plus the output). The theorem does not assert a uniform
  bit-level construction algorithm.

## Valiant completeness

`../Valiant.lean` defines finite polynomial families, `VP`, `VNP`,
and standard polynomial projections via the existing native circuit and
Mathlib formal polynomial substitution. `PolyBound.iff_polynomial` compares
the resource bound with ordinary polynomials over the naturals.
`PProjects.refl` and `PProjects.trans` give reflexivity and transitivity;
`VP.inVNP`, `VP.of_projection`, and `VNP.of_projection` give inclusion
and closure under polynomial projections into families with polynomially
bounded variable counts. The verifier's variable bound already bounds
its witness count.
`Complete.lean` proves:

* `universalVPFamily_isComplete`: before summing witnesses, the universal
  verifier family is VP-complete;
* `universalFamily_mem`: one explicit polynomial family is in VNP;
* `universalFamily_isComplete` and `universalFamily_complete`: membership
  and every-VNP-family polynomial-projection hardness;
* `equality_iff_universal_VP`: equality of VP and VNP is equivalent to
  polynomial-size circuits for the universal VNP family.

The universal family is the Boolean sum of the universal circuit, with
the ordinary variables and coefficient parameters remaining formal. Its
single index is the standard polynomial pairing of the four resource
budgets (input variables, witness variables, gates, and degree). This
keeps the witness count exact, including zero, and avoids any division
by powers of two. The degree and gate bounds are polynomial in this
single index. No proof of the later circuit lower bound, nor any claim
of a new external class separation, is made. The cited degree-controlled
universal circuit is the main Foundation theorem; Boolean-sum completeness
and class equality equivalence are applications to the standard classes.

The construction is original Lean code built directly on
`ArithmeticCircuit.Basic`, `Composition`, `Accumulation`, and
Mathlib's graded decomposition and module spans. There is no external
proof dependency.
