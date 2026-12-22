# Primary elliptic Selmer comparison

This package uses actual Mathlib Weierstrass points and native continuous
Galois cohomology over Core number fields and every finite and infinite
completion. The local and global group maps use the algebraic closure maps
chosen in the construction. No ordinary-reduction assumption, finite
set of places, or assumption on the order of the Tate–Shafarevich group
is made.

For a prime p, the package identifies continuous H¹ with geometric
p-primary point coefficients with the filtered direct limit of the
finite p-power H¹ groups, as additive groups. It identifies the all-place p-primary Selmer
group with the finite-level Selmer direct limit and proves the short
exact sequence with target Sha[p∞]. The left term is presented by the
standard direct limit of the actual rational point quotients E(F)/p^r E(F),
with transition multiplication by p^{s-r} from r to s. The Lean theorem
uses this presentation and does not require a separate identification
with a tensor-product presentation.

The key compactness step uses the Krull topology: a locally constant
geometric-point cocycle has finite image, so one power of p kills all of
its values. Conversely, any coboundary that vanishes in the p-primary
cohomology has a single p-primary primitive, so it vanishes at some
later finite level. The comparison carries the genuine local conditions
because the projection to full local point H¹ is the same at every
level. The Kummer compatibility on rational points uses naturality for
multiplication sequences with identity on the middle geometric module.

- `ellipticNativePrimaryH1Comparison` is the comparison on native H¹.
- `primarySelmerLimitEquiv` is the all-place Selmer comparison.
- `pointPrimarySelmer_shortExact` is the rational Kummer/Selmer/Sha exact sequence.

The finite [n] layer follows [Silverman, The Arithmetic of Elliptic Curves,
X.4.2(a)](https://www.pdmi.ras.ru/~lowdimma/BSD/Silverman-Arithmetic_of_EC.pdf#page=346).
For the finite/infinite-level classical Selmer sequences see
[Section 2 of Iwasawa theory for elliptic curves over imaginary quadratic
fields](https://www.numdam.org/item/JTNB_2001__13_1_1_0.pdf#page=4).
[Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/cd41bffcb343151b3e58c89392e206b11fe78c1c/TauCeti/AlgebraicGeometry/EllipticCurve/GaloisCohomology/Selmer/Basic.lean)
already implements the finite-level Kummer/Selmer/Sha exact sequence.
The finite layer here is integrated directly with the existing Core
point Kummer maps as part of the p-primary comparison, not a mathematical
novelty or an independent finite-level submission. No dependency change,
finiteness of Sha, or Cassels–Tate pairing is claimed.
