# Verification record

The argument that the full diffeomorphism component has a section exactly under the stated integral criterion is a paper proof. The executable checks the algebra used in the proof and several examples where the choice of obstruction group matters.

Run `python3 -E -B -O verify.py` in this directory. It uses the Python standard library and raises an exception on a failed check.

- The virtual Chern-class calculation is checked after clearing its unit denominator. All coefficients have partial degree at most two in each of four formal roots, so exact agreement on the 81-point product grid proves equality of the integral polynomials. Changing the coefficient of the sphere generator, reversing the contribution of the line root, and dropping the quaternionic contribution are each detected.
- A second 81-point grid checks invariance under changing the unitary lift and the line used to build the virtual bundle. Leaving the correcting class fixed under a scalar twist fails a control.
- For cyclic top cohomology of orders 1 through 64 and vanishing degree-two cohomology, direct enumeration distinguishes classes killed by two from classes divisible by two. A cyclic group has an obstructed class exactly when its order is congruent to two modulo four. The odd-square and inverse-line controls test the roles of an integral correction and a splitting.
- The integral top cellular differential of the mapping torus is checked on the 15 diagonal sign changes of four coordinates having a fixed unit vector. The identity gives zero and quaternion conjugation gives two.

The [opening search](prior-work-opening.md) and [final search](prior-work.md) preserve the uncached registry output. All twelve venues responded in both searches. The final search uses the default result limit. The comparison with the relevant papers is in [Primary sources](sources.md).

## Manuscript referee

One independent Gemini manuscript review returned **REVISE**. The referee checked both directions of the bundle criterion, including torsion, the mapping-torus example, and the spherical obstruction. The requested revisions concerned the scope of the two minimum dimensions, the homotopy-group citation, the comparison with turning obstructions and bundle realization, and details of smoothing and orientations. The revised manuscript specifies the ambient framing in its opening statement, supplies equivariant parametric loop smoothing and a Stiefel-manifold approximation, quotes the appropriate sphere dimensions, and gives a standalone bibliography. The homotopy-group computation was checked in Hatcher, §4.J, pp. 474–475. This record describes one review of the preceding draft.
