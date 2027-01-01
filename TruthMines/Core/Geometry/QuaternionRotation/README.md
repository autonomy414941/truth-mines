# Quaternionic universal covering and simplicity of SO(3)

This extension of [QuaternionRotation](../QuaternionRotation.lean) proves
the classical unit-quaternion covering onto the **native full matrix**
special orthogonal group in dimension three. Its domain is the existing
native matrix special unitary group in dimension two. No resolution of a
gauge-theory limit or mass-gap problem is assumed or asserted.

References:

- Brian C. Hall, *Lie Groups, Lie Algebras, and Representations: An
  Elementary Introduction*, 2nd ed., Springer GTM 222 (2015),
  [DOI](https://doi.org/10.1007/978-3-319-13467-3), Propositions 1.15 and
  1.19, Chapter 1 Exercise 5, and Definition 13.1 (simple connectedness
  via the unit-sphere model, the double cover, and the topological
  universal-cover definition); see also Example 5.15 for the Lie-group
  universal cover.
- J. J. Duistermaat and J. A. C. Kolk, *Lie Groups*, Springer, Section
  1.2, p. 12, the unit-quaternion adjoint matrix in (1.2.24), and
  the rotation vector in (1.2.25).
- John Stillwell, *Mathematics and Its History*, 3rd ed., Springer
  (2010), Section 23.4, pp. 505–507 (direct proof of abstract simplicity
  of SO(3)); see also *Naive Lie Theory* (2008), Section 2.3, pp. 33–34.
- Karl H. Hofmann and Sidney A. Morris, *The Structure of Compact Groups*,
  3rd revised ed., De Gruyter (2013), Theorem 9.90 (general distinction
  between topological and abstract simplicity of compact groups; this
  package proves the explicit SO(3) case, not the general theorem).
- Alistair Savage, *Introduction to Lie Groups*, Proposition 1.5.10 and Corollary 5.14.7
  ([author's lecture notes](https://alistairsavage.ca/mat4144/notes/MAT4144-5158-LieGroups.pdf)):
  the simplicity of SO(3).

| Module | Main declarations and content |
|---|---|
| [SU2QuaternionCoordinates](../../MeasureTheory/GaugeTheory/SU2QuaternionCoordinates.lean) | Existing SU(2) quaternion matrix entries and sphere coordinates, shared with the midpoint/Haar and balanced-tube constructions. |
| [SU2QuaternionGroup](SU2QuaternionGroup.lean) | Actual multiplicative conversion `qToSU2`, inverse `qOfSU2`, `su2HomeomorphSphere`, `sun2_connected`, `sun2_conj_of_re_eq`, and `sun2_normal_eq_top_or_subset`. |
| [SU2SO3](SU2SO3.lean) | Actual monoid homomorphism `su2ToSO3`, its equality with the existing rotation action `rotMatOfQuat_mulVec` and `su2ToSO3_conjugation`, `continuous_su2ToSO3`, `su2ToSO3_surjective`, exact kernel and two-point fibres, `su2ToSO3_isQuotientCoveringMap`, `sun2_simplyConnected`, `su2ToSO3_universalCover`, and `so3_isSimpleGroup` (all normal subgroups, not just closed ones). |

The existing midpoint convention maps a Hamilton quaternion to matrices
in reverse multiplication order. We use its composition with quaternion
conjugation, prove the resulting homomorphism law from the existing
coordinate identity, and keep the original midpoint convention unchanged.
Quaternion conjugation acts on purely imaginary quaternions by the
existing `quatRotMap`. The new matrix representation is proved to act by
that same map, and the public quaternion and matrix conjugation
identities identify that action directly. Relative to the quaternion
coordinates used by WilsonWeakCoupling/Chord.lean (scalar and
imaginary components a,b,c,d in Mathlib's quaternion convention),
the Hamilton coordinates here are (a,-d,-c,-b): an oriented signed
permutation of the imaginary coordinates. WilsonSlabOverlap/Rotation.lean
uses conjugation in the former convention. The two existing Result
packages are not changed or imported by Core. The unit-quaternion proof
of surjectivity first aligns a unit third column and then lifts a plane
rotation fixing that column.

Compact-to-Hausdorff quotient topology and Mathlib's discrete-kernel
quotient-covering theorem give an actual covering, rather than only a
count of fibres; native sphere simple connectedness follows from the
existing Seifert--van Kampen theorem. For abstract simplicity, an SU(2)
normal subgroup containing a nonscalar matrix has all the conjugates of
a commutator curve. Continuity and connectedness give an interval of
real parts, hence a neighborhood of the identity in that subgroup by
conjugacy. An open subgroup in a connected group is the whole group.
Otherwise the subgroup lies in the two scalar matrices. Pulling a
normal subgroup of SO(3) back to SU(2) proves simplicity without a
closedness hypothesis.

The proof uses the exact existing Hamilton quaternion operations, the
native matrix subgroup and topological-group structures, and
Mathlib's native quotient and covering APIs. The quotient identification
as a multiplicative equivalence is algebraic; the quotient-covering
theorem separately certifies the topology. It does not assert a new
classification of compact simple Lie groups, a smooth-category
universal property, nor any unformalized Yang--Mills crossover.
