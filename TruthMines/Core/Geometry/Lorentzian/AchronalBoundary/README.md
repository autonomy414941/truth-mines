# Achronal boundaries as actual hypersurfaces

The smooth-spacetime case of [Minguzzi, *Lorentzian causality theory* (2019),
Theorem 2.87(iii) and Proposition 2.136](https://doi.org/10.1007/s41114-019-0019-x)
is proved using the native metric, time orientation, tangent curve and
chronological relations. A future set contains its chronological future
(and a past set contains its chronological past); neither is assumed open.

* [FutureSets](FutureSets.lean): interior and closure of a future set agree
  with those of its chronological future. The frontier is achronal,
  separates the open chronological sides (every continuous path crossing
  them meets the frontier, hence the no-edge property), and admits at most
  one hit by a smooth future timelike curve on an arbitrary open interval.
  Two chronologically ordered points cannot both lie on an achronal
  frontier, so the same at-most-one conclusion holds for concatenations
  of the existing timelike pieces.
* [SteepChart](SteepChart.lean): the strict native timelike cone contains a
  uniform family of sufficiently steep straight chart chords.
* [AxisCoordinates](AxisCoordinates.lean): the actual chart composed
  with Mathlib's continuous linear equivalence determined by a right inverse
  of a normalized continuous covector. Mathlib supplies normalization and
  the kernel dimension identity at the main theorem.
* [GraphBox](GraphBox.lean): opposite-side endpoints and connectedness give
  each vertical boundary crossing; achronality forces uniqueness and the
  steep chord criterion bounds the crossing-height function Lipschitzly.
  The graph describes the entire frontier in an open box.
* [Hypersurface](Hypersurface.lean): every boundary point has this true
  local chart, with a transverse ball homeomorphic to the actual frontier
  portion and explicit graph formula for that homeomorphism. Includes
  future/past sets and chronological futures/pasts of arbitrary subsets.

There is no global chart, compactness, causality or global-hyperbolicity
hypothesis. These are topological locally Lipschitz hypersurfaces, not
necessarily smooth or spacelike. The established piecewise smooth
chronology is reused, without asserting equivalence to a lower-regularity
curve convention.
