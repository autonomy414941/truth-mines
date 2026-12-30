# Local cut records

[Graph and arithmetic applications](../../../papers/local-carving/README.md) · [Cut proof](../../../papers/local-carving/cuts.md) · [Finite tests](../../../papers/local-carving/check.py)

The three closed declarations in [Statement.lean](Statement.lean) are proved in [Solution.lean](Solution.lean). The cut problem uses an arbitrary finite family of involutions. Fixed points represent absent edges. The palette must be selected before the graph, and a single labelling works for all small subsets. No graph isomorphism or external certificate is assumed.

* **resolution** replaces a subset by genuine cuts of equal total size and no larger total boundary than the projected imbalance. [Orbit](Orbit.lean) gives a finite colouring and all the records. [Representatives](Representatives.lean) realizes all reversed pairs. [Transport](Transport.lean) and [Coarea](Coarea.lean) bound the level cuts.
* **approximation** uses an explicit palette bound at logarithmic radius. [Layers](Layers.lean) removes thin neighbourhood layers and realizes the remaining pieces. [Approximation](Approximation.lean) charges lost vertices and gives the claimed bound.
* **uncrossing** shows that permitting overlapping child supports cannot lower carving width for any submodular and posimodular integer cut function vanishing at the empty set. [Uncrossing](Uncrossing.lean) selects a minimizing separator of the two children and trims the subtrees.

The centre-of-tree refinement and path sharpness example are paper results. Computational checks include 30 path obstructions, 32,768 pairs of graphs and vertex sets, all 4,096 subsets of a multigraph with parallel edges and repeated components, 120 approximate trials, 16,584 overlapping splits, 7,565 grid tests and a check that separate port choices would overcount assignments.

The [classification argument](../../../papers/local-carving/classification.md) and [quantitative circuit bounds](../../../papers/local-carving/expansion.md) are separate mathematical deductions, using external results on prices and transfer. They are outside the scope of these Lean claims.
