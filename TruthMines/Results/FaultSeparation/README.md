# Surviving masks in a single-sink circuit

2026-12-30 · [Statement](Statement.lean) · [Lean proof](Solution.lean) · [Main argument](../../../papers/fault-separation/README.md) · [Row construction](../../../papers/fault-separation/rank.md) · [Checks](../../../papers/fault-separation/check.py)

The [paper proof](../../../papers/fault-separation/README.md) constructs a family of full-degree circuits with fewer than 1.21N AND gates and more than $2^{1.001N}$ nonzero all-wire quadratic sums. Distinct surviving polar forms persist in large numbers even on low-codimension partitions. This is a barrier to enumerating the terms on the given presentation. It leaves implicit aggregation and new circuit presentations open.

## Checked in Lean

* **distribution** identifies the two counting polynomials with the actual finite lists of legal markings of ordered complete trees, by root and selected-leaf count. A marked vertex allows either type of child. An unmarked one forces both marked.
* **patternCount** certifies that the height-10 selected-root class with 721 marked leaves has cardinal C satisfying $C^{16}>2^{23151}$. The kernel computes the inequality on a packed integer. Digit extraction follows from a proof for an arbitrary polynomial with nonnegative integer coefficients.
* **survival** characterizes nonvanishing for a product of two-bit signs after any uniform parametrization. **separate** distinguishes all the corresponding linear shifts, even up to a scalar.
* **polar** bounds the rank of a pulled-back form after another common restriction. **classes** bounds the number of occupied classes across a partition from a bound on class size. **orthogonal** handles arbitrary primary cells with the whole wire cube retained, given the residual permutation on each input.

The implementation of the DAG, residual bijection, construction by the probabilistic method, affine independence and degree proofs, Hamming-ball volume and final asymptotic application are mathematical arguments outside these statements. In particular no large row matrix is asserted to have passed an explicit search.

## Finite checks

The script compares 2,050 packed coefficients to convolution and 32,906 markings to the recurrence. On five small circuits it tests 310 masks selecting the sink and tree root against literal integer sums over all wire assignments. It also checks 840 realized gate lists, 69,892 paired row maps and 139,784 restrictions. A repeated pair leaves just one of four shifts nonzero. This verifies that the independence hypothesis cannot be omitted.
