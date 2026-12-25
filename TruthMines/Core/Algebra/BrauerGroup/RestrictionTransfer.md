# Restriction, transfer, and separable splitting-field degrees

This package proves the finite-relative Brauer/cohomology restriction
naturality, the associated transfer identity, and annihilation by a
finite separable splitting-field degree. It uses the actual native
Brauer class and scalar extension, not an auxiliary quotient or a
condition on an assumed comparison map.

References: Gille–Szamuely, *Central Simple Algebras and Galois
Cohomology*, first edition,
[Theorem 4.4.7 (p. 99)](https://www.math.ens.psl.eu/~benoist/refs/Gille-Szamuely.pdf#page=113),
[Proposition 4.2.10 (p. 88), specializing to ordinary finite groups](https://www.math.ens.psl.eu/~benoist/refs/Gille-Szamuely.pdf#page=102),
[Corollary 4.4.8](https://www.math.ens.psl.eu/~benoist/refs/Gille-Szamuely.pdf#page=114).
The degree annihilation is also the restriction–corestriction step
in [Proposition 4.5.13](https://www.math.ens.psl.eu/~benoist/refs/Gille-Szamuely.pdf#page=119).

## Actual algebra matrix theorem

For a finite field E embedded in a central simple K-algebra A, equip
the native ambient centralizer C of E with its genuine E-algebra
structure. In `FieldCentralizer.lean` it is central simple over E,
by the existing two mutual centralizers' center theorem and the
dimension product formula. In `FieldCentralizerMatrix.lean`, make
A a right C-module by actual multiplication. As a module over the
simple Artinian algebra Cᵒᵖ it has the same K-dimension as [E:K]
copies of C, hence is isomorphic to that free module by the existing
simple Artinian module comparison. The commuting left A-action and
right E-action identify the actual E ⊗ A with its matrix
endomorphism algebra, by simplicity and dimensions.

`fieldCentralizerMatrixEquiv` is this actual matrix isomorphism
of size [E:K]; `fieldCentralizer_brauerClass` gives its equality
of native Brauer classes. This part needs no separability.

## The finite-relative naturality square

For a finite Galois extension L/K and any intermediate field E,
`CrossedProduct.restrictFactorSet` is ordinary native cohomology
restriction using the actual inclusion Gal(L/E) → Gal(L/K) and
the identity on field units. The Galois field and the homogeneous
basis units for automorphisms fixing E lie in the actual centralizer.
The dimension formula and the existing full-degree crossed-product
presentation identify that centralizer with the genuine crossed
product of the restricted factor set.

The main declarations are `exists_restrictedCrossedCentralizerEquiv`,
`exists_restrictedCrossedMatrixEquiv`, and
`relativeBrauerH2Equiv_restriction`. In particular the cohomological
comparison intertwines actual Brauer scalar extension and ordinary
H² restriction, not merely their kernels. E/K need not be normal.

## Transfer and annihilation

`FiniteCorestriction.lean` transports the existing native continuous
open-subgroup corestriction through the established canonical
continuous/ordinary comparison on discrete groups. This yields
the actual ordinary finite-group corestriction in every degree
for arbitrary coefficient representations, with
`finiteCorestriction_restriction` equal to multiplication by
the subgroup index.

`RelativeCorestriction.lean` identifies the actual subgroup of
automorphisms fixing E with Gal(L/E), with index [E:K]. Its
coefficient map is exactly the identity on field units. Transporting
the finite transfer through the native relative H² isomorphism gives
`relativeBrauerCorestriction_restriction`: transfer after scalar
extension takes the degree power, for every finite Galois splitting
tower, including nonnormal intermediate fields. Thus classes in
the kernel of the restriction are killed by the degree; every finite
relative group is killed by the entire Galois extension degree.

`SplittingAnnihilation.lean` embeds an arbitrary finite separable
splitting field in the native separable closure and uses its finite
Galois normal closure. The annihilating degree is the original
extension degree, not the larger normal-closure degree.
`brauerGroup_pow_of_separable_split`,
`brauerGroup_order_dvd_of_separable_split`, and
`brauerGroup_isOfFinOrder` are the degree-power, period-divisibility,
and absolute torsion results.

The proofs do not assume the field perfect or characteristic zero.
The index's realization by a separable maximal subfield and the
period–index prime-factor theorem are not asserted here.
