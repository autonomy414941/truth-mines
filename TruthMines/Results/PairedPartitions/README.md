# Partition expansion for a family of shear actions

[Application to read-once formulas](../../../papers/paired-partitions/README.md) · [Mathematical proof](../../../papers/paired-partitions/partitions.md) · [Exact checks](../../../papers/paired-partitions/check.py)

The [three closed declarations](Statement.lean) have [proofs](Solution.lean) with the usual axioms of Lean. The field in this package pertains to the partition construction. It need not have any relation to the field of an arithmetic computation.

* **criterion** characterizes the two-tag angle bound exactly over every finite extension of the field of five elements. [Averages](Averages.lean), [Heisenberg](Heisenberg.lean) and [Triangle](Triangle.lean) prove the dimension-independent estimate via a pair identity, completion of squares and rank-nullity. [Shears](Shears.lean) supplies the actual permutations, [Generation](Generation.lean) the forward orbit argument and [Obstruction](Obstruction.lean) the converse using a proper subfield.
* **family** gives the sharp packing number for these tags at every prime extension degree. [PrimeDegree](PrimeDegree.lean) handles the exceptional slopes and the quadratic case. [Packing](Packing.lean) proves optimality and existence.
* **expansion** counts the fifteen elements of each nonzero fibre and proves an edge boundary of at least one quarter of every set of at most half the slots, in the union of two systems of cliques with multiplicity. [Fibres](Fibres.lean) gives the finite inner product bounds and [Expansion](Expansion.lean) the cut inequality.

The slots at the origin are excluded. The angle statement includes them in sums with the value zero, so the ambient vector space can use all triples. The [word construction](../../../papers/paired-partitions/partitions.md) and [circuit estimates](../../../papers/paired-partitions/circuits.md) are paper deductions outside this package.
