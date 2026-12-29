# Givens factorization and arithmetic density of SO(n)

These modules develop the classical rotation factorization and density
theorems for arbitrary finite dimension, using the native special
orthogonal groups over the reals and rationals. They also give exact finite dense generating sets from copies of the
3-4-5 plane rotation in the coordinate planes.

* **Plane**: a coordinate rotation is the identity on the complement
  of its designated two axes and has the actual two-by-two rotation
  block on the plane. Its determinant is proved by a genuine
  finite-index equivalence with the block decomposition. The
  algebraic identities hold over arbitrary commutative rings, and
  the definition is compatible with entrywise ring homomorphisms.
* **Generation**: `exists_planeRotation_factorization` proves the
  full finite product factorization of a real determinant-one
  orthogonal matrix of dimension n, with at most n(n-1)/2 rotations.
  This is not a closure-only or fixed-dimension result: it produces an
  actual list of rotation matrices and its length bound. The proof is
  the Givens QR elimination, preserving prior columns, eliminating
  each row with its true matrix operation, and using the determinant
  for the final sign.
* **CircleDensity**: `circle_pow_ne_one_of_nonintegral_rat_trace`
  gives a general algebraic-integer obstruction to finite order of a
  unit circle element. In particular the exact 3/5 + 4i/5 element has
  infinite order, since its sum with its inverse is the nonintegral
  rational 6/5. The native irrational-rotation theorem gives density
  of the integer powers.
* **Density**: `generatedPlaneGroup_topologicalClosure` and
  `dense_generatedPlaneGroup` show that placing one infinite-order
  circle element in every coordinate plane generates a dense
  subgroup of SO(n). The group and its generated subgroup are native
  group types; matrix multiplication and transpose inversion give the
  topological group structure without a measure-theory dependency.
  The generators take only the increasing orientation of each plane.
* **RationalDensity**: `denseRange_rationalSOToReal` proves density of
  the genuine entrywise embedding of SO(n,Q) into SO(n,R), in every
  dimension. Each Pythagorean rotation is already defined over Q, so
  the products stay in the actual rational special orthogonal group,
  rather than merely being approximations to orthogonal matrices.
  In particular the exact rational coordinate-plane rotations
  generate a dense subgroup of SO(4) by the direct application
  `dense_generatedPlaneGroup (n := 4) pythagoreanCircle
    pythagoreanCircle_pow_ne_one`. Continuous equality on a dense
  subgroup into a Hausdorff codomain extends to the whole group
  via Mathlib's general `Continuous.ext_on`.

## Sources and scope

* G. H. Golub and C. F. Van Loan, *Matrix Computations*, third edition,
  Algorithm 5.2.2 (Givens QR); W. Givens, *Computation of Plane
  Unitary Rotations Transforming a General Matrix to Triangular
  Form*, SIAM 6 (1958), 26–50,
  [DOI:10.1137/0106004](https://doi.org/10.1137/0106004).
  The special orthogonal case and the exact list-length bound are
  `exists_planeRotation_factorization`.
* A. Sawicki, *Universality of beamsplitters*,
  [arXiv:1507.08255v3](https://arxiv.org/abs/1507.08255v3),
  Theorem 4: the infinite-order-angle case of the coordinate-plane
  universality theorem is `generatedPlaneGroup_topologicalClosure`.
  We do not claim the broader finite-order nonexceptional-angle case
  of that source. Mathlib's circle-density theorem
  `AddCircle.denseRange_zsmul_iff` is used directly.
* D. Ž. Đoković, S. Severini and F. Szöllősi, *Rational orthogonal
  versus real orthogonal*, Electronic Journal of Linear Algebra
  18 (2009), 649–673, Proposition 4.1 (density of SO(n,Q) in SO(n,R)):
  [published paper, p. 662](https://journals.uwyo.edu/index.php/ela/article/download/673/673/673#page=14);
  also [arXiv:0903.2853v1](https://arxiv.org/abs/0903.2853v1), Proposition 8.
  `denseRange_rationalSOToReal` gives this classical arithmetic
  density theorem via exact Pythagorean generators rather than the
  Cayley-transform proof in that source.

This is a foundation formalization, not a claim of new mathematical
results. The explicit 3-4-5 integrality argument also appears in
Tripodo, [Hexagon 2612.08968v1](https://hexagonmath.org/2612.08968v1),
§13. The present package proves native arbitrary-dimensional group
factorization and generation rather than relying on an assumed
density condition for any physical application.
