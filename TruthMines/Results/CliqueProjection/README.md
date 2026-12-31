# CliqueProjection

The [paper](../../../papers/clique-projection/README.md) gives the parameters and [tests](../../../papers/clique-projection/check.py). The [specification](Statement.lean) separates four finite claims. All positions used for the lower bound are counted with both orientations.

* `equalityBound` applies to equality of two words through a k-clique on an arbitrary finite vertex type. Positions read one side only. For d equal to one, the accepting set on that side can be arbitrary. Larger d requires a bound on the number of fixed coordinates of each accepted subcube. Weights proves the integer counting bound. Coordinates and Equality account for the positions at unmarked vertices and mix two words sharing a signature.
* `batchBound` proves the incidence alternative for t lists of p records. A record has one tag and h further bits. The tag is an ordinary input. Incidence and Batch choose a record of low incidence and either find a separate partner or charge all partners to joint tests.
* `packing` proves an exact half-degree construction for arbitrary block width and padding. Grid and Decode prove that all rows of a side select the same record, and that all columns read the same list. Packing joins extra vertices and uses the finite regularization from RegularClique.
* `transfer` checks the one-bit specialization over arbitrary binary gates with unrestricted reuse, incurring at most one additional gate. Packing uses the circuit substitution from RegularClique.

The quantitative use of the published simultaneous-list lower bound, circuit cost of the whole-record tests, asymptotic optimization and extension to all interior degrees are outside these claims. The proof imports the earlier regular clique package on the same branch.
