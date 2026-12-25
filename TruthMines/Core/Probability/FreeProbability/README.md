# Free cumulants and free independence

**Primary reference:** A. Nica and R. Speicher, *Lectures on the
Combinatorics of Free Probability*, London Mathematical Society Lecture
Note Series 335, Cambridge University Press (2006),
[authors' complete edition](https://rolandspeicher.com/wp-content/uploads/2020/06/nica-speicher-book.pdf).
The moment–cumulant relation (11.7), Proposition 11.15, Theorem 11.16
(p. 183), the adjacent-pair case of Theorem 11.12 (products as
arguments), and Proposition 12.3 (addition of free cumulants) are
formalized here.

The ambient space is a genuine complex unital algebra with a complex
linear normalized expectation `φ` (the assumption `φ 1 = 1`).
No positivity or trace hypothesis is imposed. A family of unital
subalgebras is freely independent when every nonempty ordinary alternating
word of centered elements has vanishing expectation.

Noncrossing partitions are actual Mathlib `Finpartition`s of finite
linearly ordered sets with the usual no-alternating-crossing condition.
We use the native refinement order, block restriction and bind, finite
incidence algebra and its Möbius function. The moments of a partition
are products, over its actual blocks, of the expectation of each ordered
(noncommutative) product. The cumulants are **defined** by the genuine
Möbius inversion on this poset, rather than assumed to satisfy a
moment–cumulant relation. The order-zero empty-partition value is a
convenient empty product; the usual free cumulants are the positive-order
ones.

## Main results

* `cumulantPart_factor`, `momentPart_sum`: the actual partition
  cumulants factor over their blocks and invert the partition moments.
  The proof uses the refinement–block partition equivalence and
  Mathlib's exact incidence algebra inversion.
* `freeCum_update_add`, `freeCum_update_smul`, `freeCumulantML`:
  actual cumulants are multilinear; `freeCum_unit` proves that a unit
  argument annihilates every order at least two and `freeCum_centered`
  proves simultaneous centering invariance.
* `cumulantPart_adjacent_product`, `freeCum_adjacent_product`: exact
  adjacent-pair multiplication formula, summing over genuine noncrossing
  partitions whose contraction is the chosen partition of the shorter
  word.
* `freelyIndependent_iff_mixedCumulantsVanish` (Theorem 11.16):
  for arbitrary families of unital subalgebras, ordinary free independence
  is equivalent to the vanishing of **every** mixed cumulant. The statement
  uses all positive orders and the usual finite ordinal coordinates, with
  no centering or alternation restriction on the mixed cumulant. The more
  general forward and reverse lemmas transport canonically to any finite
  linearly ordered index set.
* `freeCum_add_free`: the cumulants of a sum of free elements are the
  sums of their respective cumulants at every positive order. This is the
  coefficientwise addition law (Prop. 12.3), without an assertion of
  analytic convergence of an R-transform.

The forward implication of Theorem 11.16 uses induction on order. In
the alternating case, center the entries and use an interval block of
each noncrossing partition, forcing a singleton in the monochromatic
case. In the nonalternating case, contract an adjacent same-color pair
and apply the exact adjacent-product formula. The smaller merged
cumulant still has mixed colors; every proper partition in its
contraction fiber contains a mixed block. All terms except the top
cumulant therefore vanish by induction. Conversely, expand any centered
alternating moment using genuine block cumulants. Mixed blocks vanish
by hypothesis and monochromatic partitions have a centered singleton.
Order-preserving reindexing is proved through a map/preimage
equivalence of actual partitions, so the ordinary all-orders condition
applies to every block.

| Module | Contents |
|---|---|
| `Noncrossing` | Native finite partitions, noncrossing predicate, interval block, finite refinement intervals |
| `AdjacentContraction`, `Refinement` | Adjacent contraction/expansion adjunction; native block refinement equivalence |
| `Cumulants`, `OrderedWord` | Möbius definition, exact moment inversion and factorization, ordinary ordered products |
| `CumulantLinearity`, `Singleton`, `Centering` | Multilinearity, singleton removal, unit and centering laws |
| `AdjacentProduct` | Exact contraction-fiber formula for an adjacent product argument |
| `AlternatingWords`, `Relabel` | Genuine alternating words, monochromatic singleton, order-preserving coordinate invariance |
| `MixedCumulants`, `AdditiveCumulants` | Both directions of Theorem 11.16, native multilinear map, cumulant addition |

This is classical algebraic free probability, complementary to the
already established deterministic Haar-rotation asymptotic freeness.
It does not assert a continuum gauge-theory construction, mass gap,
or new external result.
