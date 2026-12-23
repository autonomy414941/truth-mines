# Preserved work toward the natural mirabolic derivative filtration

This is a research-branch handoff, not a pull request or a claim of
the full theorem. The goal is the actual all-rank stable filtration
and all graded terms in Bernstein–Zelevinsky I, §3.5, at finite
completions of number fields. The adopted one-step exact sequence is
[Truth Mines PR 1269](https://github.com/tomato414941/truth-mines/pull/1269),
main 538c3f9965fa5718a56de7c410a7e21d8864c357.

- LocalSection.lean.txt is the author-checked isolated proof that
  any prescribed stabilizer coefficient at a row-chart point lifts
  to a compactly supported section on a compact clopen chart
  neighborhood. It uses actual matrix representatives. It is not
  independently verified or adopted into main.
- TwistedFiberQuotientWIP.lean.txt contains the ongoing quotient
  proof and is **not** a passing file. Its right-column action and
  local vanishing argument are separated from the unfinished
  twisted evaluation quotient. The latest trial reaches type
  elaboration conflicts for the nested induction carrier in
  Coinvariants and in the comparison of kernels. The generic
  relation-shift invariant was tested in the isolated development,
  but the combined statement has not passed. Reproduce either file
  individually by copying it to a scratch Lean file at the checkout
  root and elaborating it with the repository toolchain. The files
  are deliberately not registered project modules.

The central mathematical reduction: at row r, evaluation is
covariant under the column character psi(r·b). If f evaluates to
zero, the quotient orbit charts give an open neighborhood of r
on which all evaluations vanish. Choose a compact column lattice
whose character fiber around r lies in that neighborhood. Apply the
same compact character cut with product coefficients consisting of
point evaluation and the actual twisted quotient. The cut vector
has every point evaluation zero and the same twisted class as f,
so the twisted class vanishes. Conversely, evaluation kills the
defining relations. Finish the actual kernel equality first, then
apply the native quotient-by-kernel isomorphism rather than adding
a second quotient. Evaluation at the identity row is the special
character of Bernstein–Zelevinsky. For the ordinary quotient of
compact induction the same cut uses the zero row, outside the
compact nonzero row support. Inflation has trivial column action.

After these identities, prove exactness of compact induction by
compact chartwise lifting or finite double cosets with compact
stabilizer averaging. Iterate the adopted short sequence on the
true lower mirabolic to identify all graded terms. The finite
local Haar modulus uses the residue cardinality, not the absolute
value scaling normalized only to extend the rational absolute
value; compare GodementJacquet/MatrixHaar.lean on main for the
existing determinant scaling. No normalized derivative or
filtration statement has yet been proved in this branch.
