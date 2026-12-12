---
status: active
summary: Existing cut reductions reach cyclically 5-edge-connected snarks. Petersen cover uniqueness and triangle lifting are known.
---

# Berge–Fulkerson conjecture

## Verified obstructions

[Máčajová and Mazzuoccolo, *Reduction of the Berge-Fulkerson conjecture to cyclically 5-edge-connected snarks*](https://iris.univr.it/retrieve/e14ff6e5-5cce-0209-e053-6605fe0ad24c/macajova_mazzuoccolo_r.pdf#page=3)
already give the three-edge gluing argument in the proof of Proposition 2.2.
Cap each shore with a new vertex. Each cap partitions the six matching
indices into three pairs, one per incident edge. A permutation aligns the
corresponding pairs. The paper goes further and excludes cycle-separating
four-edge cuts in a smallest counterexample.

[Miao, Wang and Zhang, *Unique Fulkerson coloring of Petersen minor-free cubic graphs*](https://doi.org/10.1016/j.ejc.2014.08.021)
record preservation of the number of covers under triangle expansion and
contraction in Section 2. Section 6 identifies the unique Petersen cover
as all six perfect matchings. Ordering these matchings gives uniqueness
up to permutation.

## Surviving leads

For a proposed cut reduction, check which cyclically 5-edge-connected
snarks it eliminates. At a five-edge cut each matching crosses an odd
number of times. The six counts sum to ten, so the sorted possibilities
are (1,1,1,1,1,5) and (1,1,1,1,3,3). Even in the latter case, permuting
matching indices preserves the intersection size of the two triples.
A gluing argument must address compatibility of the actual boundary sets.
