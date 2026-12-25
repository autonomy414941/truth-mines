# Separable maximal subfields and the period–index theorem

This package establishes the classical index characterization and
Brauer period–index theorem for every native Brauer class over any
field. Reference: Gille–Szamuely, *Central Simple Algebras and
Galois Cohomology*, first edition,
[Proposition 4.5.4 (separable maximal subfields)](https://www.math.ens.psl.eu/~benoist/refs/Gille-Szamuely.pdf#page=116),
[Proposition 4.5.8 and Corollary 4.5.9 (splitting degrees)](https://www.math.ens.psl.eu/~benoist/refs/Gille-Szamuely.pdf#page=117),
[Proposition 4.5.13 and Lemma 4.5.14 (period and index)](https://www.math.ens.psl.eu/~benoist/refs/Gille-Szamuely.pdf#page=118).

## The actual separable maximal subfield

A commutative subalgebra of a finite division algebra is a genuine
field by the finite-dimensional domain theorem. For a separable
element, the singly generated commutative subfield is separable,
and a nonscalar element generates a field of degree at least two.
A separable commutative subalgebra of largest degree exists by the
finite dimension bound.

In `SeparableSubfieldGrowth.lean`, the native Jacobson–Noether
theorem gives a separable nonscalar element when a central division
algebra over an embedded separable extension is larger than its
center. Adjoining it yields an actual larger separable subfield of
the ambient division algebra, by transitivity of separability.
In `SeparableMaximalSubfield.lean`, apply this to the actual
centralizer of a degree-maximal separable subfield, using the
established native field-centralizer algebra. Its center is the
subfield, and it is division since it lies in a division algebra.
Maximality forces the centralizer to equal its center; the actual
double-centralizer dimension theorem gives the square dimension.
The main declaration `exists_separable_maximal_subfield` supplies the
actual subfield, separability, square degree and self-centralizer
property. The existing full-degree embedding theorem then splits
the actual division algebra over this subfield.

## Index of a native Brauer class

`DivisionRepresentative.lean` uses actual Artin–Wedderburn
decomposition and the center of a matrix algebra to show that every
class has a central division representative. The existing division
splitting degree theorem, with the exact matrix-size dimension,
gives divisibility by that representative's degree.

`IndexSplitDegree.lean` defines `brauerIndex` intrinsically as the
least degree of a finite separable splitting field of the actual
class. Such a degree exists by the adopted finite Galois splitting
theorem. In `IndexCharacterization.lean`, the separable maximal
subfield realizes the division representative's degree, and the
splitting degree divisibility theorem proves it is precisely the
intrinsic index.

The main declarations are `brauerIndex_sq_divisionCSA`,
`exists_centralDivisionRepresentative_index`,
`brauerIndex_dvd_of_split`, and `brauerIndex_gcd_characterization`:
the actual index is the degree of its division representative,
is attained by a finite separable splitting field, divides *every*
finite splitting degree (even inseparable ones), and is the
greatest common divisor of separable splitting degrees. The
standard period divides the index by the adopted degree-annihilation
theorem for finite separable splitting fields
(`brauerPeriod_dvd_index`).

## Prime factors of period and index

In `SylowSplitting.lean`, take any finite Galois splitting field
and the fixed field E of a Sylow p-subgroup. Its degree over the
base is prime to p, whereas the upper extension degree is a p-power.
The image of the class in the native relative Brauer group over E
is annihilated by this p-power. It is also annihilated by its original
period. If that period is prime to p, the actual scalar-extended
class is trivial. This proves
`brauerGroup_exists_primeToSplittingDegree`. Since the index divides
each splitting degree, no prime absent from the period can divide
the index. Together with period divisibility, this gives
`brauerIndex_prime_dvd_iff`: period and index have exactly the same
prime factors.

These assertions are over arbitrary fields, including imperfect
fields and positive characteristic. They do not identify period
and index in general; that stronger statement is false.
