# Local automorphic foundations for GL(n)

This package implements the local structures for the maintainer-approved
`gln-automorphic` track. It reuses Mathlib's matrix general linear group,
valuations and representation invariants and Core's existing finite places
and adele ring.

- `LocalGL.lean` defines the upper triangular Borel, the embedded integral
  subgroup, the Iwasawa decomposition statement and the adelic evaluation map.
- `Spherical.lean` defines finite-place fixed vectors and the multiset
  convention for Satake eigenvalue data and its inverse Euler polynomial.
  The existence of Satake parameters for unramified representations and the
  Satake isomorphism are not part of this initial interface.

- `Iwasawa.lean` proves Iwasawa decomposition for all matrix ranks over an
  arbitrary valuation subring, and specializes it to each Core finite place.
  The proof follows the first-column induction of
  [Satake, §8.2](https://www.numdam.org/item/PMIHES_1963__18__5_0.pdf)
  for the local-field case, using a valuation-maximal pivot instead of a
  chosen uniformizer.
- `RankOne.lean` identifies the inverse Euler factor of the resulting
  rank-one parameter convention with the existing unramified
  `CFT.Hecke.eulerDen` from Core's Tate thesis modules.

Downstream coefficient formulas can use
`parameter.eigenvalues.map (fun z : ℂˣ => (z : ℂ))`; they do not need
an independent Satake type.
