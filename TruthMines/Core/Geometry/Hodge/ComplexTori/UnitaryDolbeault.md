# Unitary character line bundles and Dolbeault vanishing

**Theorem.** For a complex finite-dimensional normed vector space `E`,
a discrete full lattice `L ⊆ E`, and a nontrivial unitary
character `χ : L → U(1)`, the smooth Dolbeault complex of the
associated holomorphic line bundle over `E/L` has zero cohomology in every
bidegree. The full lattice hypothesis is essential; a nontrivial character
on a noncompact quotient does not imply vanishing. Nontriviality is also
essential, since the trivial character admits constant sections.

This is the compact unitary case of Kasuya,
[*Techniques of computations of Dolbeault cohomology of solvmanifolds*](https://arxiv.org/abs/1107.4761),
Proposition 2.4 (p. 3). Lemma 2.3 in that reference describes the relation
to holomorphic nontriviality; that characterization is not proved here.
For the general compact complex torus, Birkenhake–Lange, *Complex
Abelian Varieties* (2nd ed.), §3.5, Theorem 3.5.5, p. 64, gives the
cohomology formula: for a topologically trivial bundle the Hermitian
form is zero and the connected kernel is the full torus, so a
nontrivial character line has no cohomology. The holomorphic cotangent
bundle of a complex torus is trivial, so its holomorphic exterior
powers give the same vanishing in all holomorphic degrees. Mumford,
*Abelian Varieties*, §8(vii), p. 76, is the classical algebraic
Picard-zero case. The statement concerns the
actual smooth Dolbeault complex, not a finite-dimensional proxy, and does
not assert classification of all holomorphic line bundles or sheaf/derived
cohomology comparison.

## Main declarations

- `TorusUnitaryBundle.bundleCore` and `line_isHolomorphic`: the actual
  Mathlib holomorphic vector bundle of the unitary character, with constant
  character transitions in the existing Appell–Humbert covering atlas.
- `coverLift_ofCover`, `ofCover_coverLift`,
  `coverLift_smooth_iff`: mutually inverse equivariant covering and bundle
  descent, with the genuine local trivialization smoothness test.
- `unitaryTypeSections`, `SmoothTypeForm`,
  `differential`, `coverLift_differential`,
  `dbarCover_eq_local`: smooth line-valued forms of actual Hodge type, the
  typed antiholomorphic differential, and its equality to the usual local
  operator as a single complex-linear map. `dbarCover_squared` uses
  the existing untwisted Dolbeault complex on the zero lattice (the
  covering space itself), and `differential_squared` derives the
  complex identity for every discrete lattice and every character,
  without compactness.
  `trivialCharacterFormsEquiv` identifies the actual trivial-character
  section complex with the existing smooth torus Dolbeault complex.
- `phaseCoordinates_matches`, `phaseCoordinates_nonresonant`: the
  character is exactly recovered on the entire lattice by a real phase
  constructed from any integral basis. If the character is nontrivial,
  one phase coordinate is not an integer.
- `dbarCover_gauge`: the actual bundle differential, in the smooth
  periodic gauge, equals the ordinary Dolbeault differential plus
  wedge by the antiholomorphic logarithmic phase. No flat-connection
  comparison theorem is assumed.
- `unitaryDolbeaultAcyclic`: the original all-bidegree vanishing target,
  with explicit full lattice, finite-dimensionality and nontrivial-character
  hypotheses. In antiholomorphic degree zero the closed section is
  identically zero; in each positive degree it is the differential of a
  smooth section of the preceding type, as an equality on the actual
  complex-linear section maps. `UnitaryDolbeaultCohomology` is the
  native quotient of the kernel by the image for every discrete lattice;
  `unitaryDolbeaultCohomology_subsingleton` proves its vanishing in
  every bidegree under the compact full-lattice and nontrivial
  character hypotheses.

## Proof structure

Choose phase coordinates `α_j = arg χ(b_j)/(2π)` in a lattice
basis `b`. The real logarithmic phase extends the lattice character
because both maps are group homomorphisms and agree on that basis.
Its exponential `g` is nonzero and smooth. Multiplication by `g⁻¹`
makes every equivariant covering coefficient periodic, and multiplication
by `g` gives the original line-valued coefficient. The ordinary
Leibniz rule for exterior differentiation is used on the covering space;
the spectral Hodge projection gives the exact antiholomorphic logarithmic
derivative.

The periodic Fourier differential then acts at mode `m ∈ ℤⁿ`
by left wedge with the antiholomorphic part of the logarithmic covector of
`m + α`. Choose a coordinate where `α_j` is not integral. The
squared coordinate norm of **every** shifted frequency, including `m = 0`,
has a strictly positive lower bound. The normalized Koszul insertion
has a uniform operator bound, using this lower bound and the imaginary
part of the covector evaluated in its real basis direction. Thus it
preserves rapid decay. The existing Fourier synthesis and generic
alternating-form identities give actual smooth primitives in all
positive antiholomorphic degrees. At total degree zero use the
degree-zero Koszul identity; at positive holomorphic degree and
antiholomorphic degree zero the antiholomorphic insertion of a pure
holomorphic form is zero, so the same identity proves that the closed
form vanishes. The genuine differential squares to zero locally, independently of
compactness. The translated pure-weight operator also squares to zero
by exterior multiplication by the same one-form twice.

The real-frequency coordinate map is the common generalization of the
existing integral Fourier frequency, not a second periodic Fourier
implementation. The shared real-frequency definitions specialize to the integer
ones. The exposed identity `etaMode_eq_real` identifies the
antiholomorphic symbol at integral frequencies. The generic normalized insertion, basis norm, Fourier
rapid-decay, pure synthesis, and Koszul identities are reused from
`FourierSynthesis`, `DolbeaultSymbols`, and `DolbeaultHomotopy`.
The constant wedge term is evaluated directly by the existing
bounded-linear-map Fourier coefficient theorem; there is no second
synthesis proof for that term.
The genuinely shifted operator and its vanishing are in
`ShiftedDolbeault`; the line-bundle gauge and final theorem are in
`UnitaryDolbeaultVanishing`.
