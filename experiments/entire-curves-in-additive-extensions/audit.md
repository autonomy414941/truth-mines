# Independent checks

Three separate Claude Opus 5.5 sessions supplied a blind mathematical derivation, an independent exact verifier, and a manuscript review. The derivation and verifier sessions received their respective problem specifications and had no access to the manuscript, the author's implementation, or one another's answers.

## Blind derivation

The mathematical reviewer independently obtained the rank-one dichotomy, the generically finite vector-extension theorem and the classification of connected commutative groups. The reviewer was supplied the statements of the Nevanlinna and finite-cover inputs. The primary texts and their hypotheses were checked separately in [sources](sources.md).

The reviewer first quotiented by the connected stabilizer of the curve closure, leaving a closure with finite stabilizer. On the abelian variety obtained by Stein factorization, a positive-dimensional connected stabilizer of the pole divisor would lift to a subgroup stabilizing the rational graph. Its image in the original normalized problem would still have positive dimension, since the pullback of the group maps finitely to the original group. The pole divisor must therefore be ample in this reduction, unless the closure is already a point. Truncated divisor counting and the codimension-two estimate then exclude the generically finite alternative with finite stabilizer and positive-dimensional base. This gives the same classification as the manuscript's descent of the pole divisor and the indeterminacy set together.

Only the rederivation of the stated results is used here. An incidental assertion in the blind response identifying every non-split one-dimensional additive extension over a simple abelian variety of dimension \(g\) analytically with \((\mathbb C^*)^{2g}\) is false for \(g>1\) by dimension. No such identification enters either argument.

## Exact replay

The author verifier checks the elliptic differential through degree 48, residues of 67 global forms, 343 chart changes and 36 pairs on the test curves. The independently written verifier reconstructs the elliptic function basis by pole order, computes residues at the origin and the other pole of a rational differential, and tests the change of affine coordinates using divisorial valuations and 124 formal arcs. Its controls include a noninvertible change of fiber coordinate that destroys an indeterminacy, a principal part of a global function giving a split torsor, and translated principal-part spaces for non-split classes. Both standard-library programs passed under `python3 -E -B -O`. These checks concern the algebraic examples and local identities. The results for arbitrary entire curves use the geometric proof and the cited analytic theorems.

## Manuscript review

The separate referee initially requested minor revisions concerning the definitions of the exceptional loci and the hypotheses of Morrow–Vojta's theorems. The revision gives the distinction between their algebraic Theorems A and B and their analytic Theorem D, specifies the positive-dimensional integral case for pseudo-Brody hyperbolicity, identifies the origin of the étale cover, and explains why the quotient used for counting has positive dimension. The referee checked the revised manuscript against the relevant primary-source TeX excerpts and returned **ACCEPT**. The result concerns complex entire curves. The arithmetic height inequality remains open.
