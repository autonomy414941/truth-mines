# Verification record

The theorem for arbitrarily many pseudohyperplanes follows by induction. Its numerical base in dimension four uses Theorem 4.2 of Hernández-Ortiz et al., which covers all 9,276,595 uniform types of rank five on nine elements. We take that published theorem as input. [Primary source](https://arxiv.org/pdf/2303.14212)

## Finite replay

`python3 -E -B -O verify.py` runs offline with the Python standard library. Each check raises an exception on failure, including under optimization.

- On nine moment-curve configurations, the verifier obtains circuits from determinant signs and enumerates all sign vectors orthogonal to the circuits. It compares the resulting tope sets with the sign-change description, counts complete cells, and checks the deletion and contraction fibers for each label.
- On four independently permuted and reoriented configurations it recovers the common circle from deletion inseparability graphs, then recovers the chirotope up to element signs and overall sign.
- Moving one integer matrix entry first to a vanishing minor and then across it gives four proper specializations and four uniform single-basis mutations. All eight strictly decrease the number of complete topes. The verifier also checks the determinant pattern, the strict inclusion of tope sets for specializations, and failure of the circle criterion for mutations.
- An exhaustive sign-word check covers 4,064 nonempty words of lengths at most the corresponding rank, for ranks three through ten. At each rank an alternating word one position too long supplies a negative control.

The optional `python3 -E -B -O verify.py --catalog` also reads the three public Finschi catalogs listed in [sources.md](sources.md). It reconstructs circuits from their signed bases and counts complete cells up to antipodes. In rank three on six elements, three types have zero complete cells and one has a single projective complete cell. In rank four on seven elements the frequencies were 6 classes with 4 cells, 4 with 5 cells and 1 with 7 cells. In rank five on eight elements the frequencies were 48 classes with 25 cells, 58 with 26, 19 with 27, 9 with 28 and 1 with 31. In all three catalogs the unique maximizing entry has the all-positive increasing-basis chirotope.

The rank-six test at eleven elements checks that the alternating arrangement has 176 projective complete cells. An upper bound over all eleven-element arrangements in dimension five remains open.

## Manuscript review

One external paper referee returned **REVISE**. It checked the deletion–contraction count, the entire recognition and sign-gluing argument, the strict-loss lemma and the equality induction, and requested tighter treatment of the geometric dictionary and finite inputs. The revision proves the facet/coordinate-flip correspondence for distinct pseudohyperplanes using covector composition and elimination, gives the passage between projective arrangement types and reorientation classes, makes the lower-dimensional and perturbation hypotheses explicit, and cites the stable count directly. The rank-three induction now starts at six using the four-entry uniform catalog. The finite-input table separates the two published rank-five theorems from the other base cases. The revised verifier replayed all three public catalogs. The revision received no second external review.
