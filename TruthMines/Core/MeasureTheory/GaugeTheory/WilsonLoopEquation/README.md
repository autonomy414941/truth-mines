# Finite-N special-unitary master loop equation

**Classical result.** The finite periodic four-dimensional version of the
SU(N) Makeenko–Migdal master loop equation is proved in
`MasterEquation.lean`, declaration
`TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopEquation.master_loop_equation`.
The source is H. Shen, S. A. Smith and R. Zhu, *A new derivation of the finite N
master loop equation for lattice Yang–Mills*, Electron. J. Probab. 29 (2024),
article 29, [DOI 10.1214/24-EJP1090](https://doi.org/10.1214/24-EJP1090),
Theorem 1.1 equation (1.6), operations (O1), (O3)–(O5), and contractions
(4.2)–(4.3). See also J. Jafarov,
[arXiv:1610.03821](https://arxiv.org/abs/1610.03821), Theorem 4.2, and
Yu. M. Makeenko and A. A. Migdal, *Exact equation for the loop average in
multicolor QCD*, Phys. Lett. B 88 (1979), 135–137.

## Statement and conventions

The configuration is the existing finite periodic `GaugeConfig N L`,
equipped with its native product Haar measure and original Wilson action.
For every N ≥ 2, all positive periods, and every real coupling β, set
τ(w) = Tr(U_w)/N, φ(s) = E[∏_{w∈s} τ(w)].
The word holonomy U_w is precisely `FreeGroup.lift U (FreeGroup.mk w)`.
No auxiliary probabilistic model or independent-trace approximation is
introduced. The proof works for any finite signed word family, and hence in
particular arbitrary (also winding and repeated-edge) lattice loop families.
There is no boundary-distance requirement on the periodic lattice.
The model is finite-dimensional; no continuum, thermodynamic, large-N,
factorization, confinement or mass-gap conclusion is claimed.

For the first mark c, let ε_c be its orientation (+1 or −1), and let r
contain the remaining words. A second mark d contributes only when its
underlying link equals that of c. The outer sum runs over each ordered first
mark, with factor ε_c. In each inner sum the second mark has its own sign.
All counts are counts of occurrences, including coincident links on thin
tori. Write S, M, I for the resulting signed split, merge and interaction
sums. Then

    (N |s| - ℓ(s)/N) φ(s) = -N S - M/N + β I/(2N),

where ℓ(s) is the sum, over native links, of the square of the total signed
occurrence count. The source density has coefficient N β_source on the
unnormalized real plaquette trace; our native coefficient is β/N.
Thus β_source = β/N² and β/(2N) = N β_source/2.

The right-action convention is as follows. Insert a generator after a
positive link or before a negative link (with a minus sign), with insertion
gap L|R. Rotate to RL. For a second mark in this rotated word, cut it into
its actual two gap lists, excluding the distinguished mark. For a mark in
another word, concatenate the two rotated words and remove that other
word from the family. Relative to (O1) and (O3), equal signs have negative
coefficient and opposite signs have positive coefficient. For instance, a
same-sign split of a e b e c gives the two cyclic words b e and c a e; an
opposite-sign split of a e b e⁻¹ c gives b and e⁻¹ c a e, whose cyclic
reduction is c a. Merging a e b with c e d gives b a e d c e; merging it
with c e⁻¹ d gives b a e e⁻¹ d c, with the indicated free cancellation.
Cyclic trace invariance and the actual free-group evaluation preserve
the source operations' moment values.

For a plaquette mark d, both orientations are represented by its rotation
P and `FreeGroup.invRev P`. The inner interaction is

    ε_d [φ(deform by P⁻¹) - φ(deform by P)
         + φ(expand by P) - φ(expand by P⁻¹)].

After multiplication by ε_c, deformation of opposite orientations has
positive coefficient and same orientations negative. In (O5), the source
calls adding a same-orientation plaquette a **negative** expansion; it
has positive coefficient, exactly as in (1.6). There are no SU(N) twists.
The sums are written on literal words with multiplicity, rather than
reducing and collecting equal transformed loop classes, which leaves
their values unchanged. Length and signed charge are taken on the given
representative, so the displayed identity also holds before reduction.

## Proof structure

* `Frame.lean`: projection of the existing Hermitian orthonormal basis onto
  traceless matrices, skew generators, entrywise and trace completeness
  identities. The projection has N² frame elements, not an asserted
  orthonormal basis of dimension N²−1.
* `Words.lean`: ordered occurrence lists and charge preservation under
  cyclic rotation; the marked positive plaquette is exactly the native
  plaquette holonomy.
* `Derivative.lean`: actual single-link right translation by existing
  `sunExp`, and the full matrix and character product rules.
* `HaarIBP.lean`: use actual product Haar right invariance with dominated
  differentiation on a compact time/configuration product.
* `Operations.lean` / `Contractions.lean`: normalized trace contractions,
  every proper split and cross-word merge, both orientations of deformation
  and expansion, and the signed correction. The single distinguished
  diagonal is separated from proper splits.
* `MarkedEquation.lean`: integration by parts for a generator-marked trace
  times all the other traces and passage to genuine Wilson expectations.
* `MasterEquation.lean`: sum over every distinguished occurrence and prove
  that the correction is exactly ℓ(s), without dropping repeated pairs.
