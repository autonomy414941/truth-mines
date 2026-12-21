# An 86-part Borsuk partition in eight dimensions

Every bounded set in Euclidean eight-space of positive diameter $D$ admits a partition into at most 86 sets, each of squared diameter at most $(599677/600000)D^2$. Since the factor is strictly below one, each nonempty part has smaller diameter than the original set. [Experiment and manuscript](../../experiments/borsuk-eight-dimensional-cover/README.md)

The theorem `borsuk_partition` uses Mathlib's `EuclideanSpace ℝ (Fin 8)` and `Metric.diam`. It gives 86 pairwise disjoint sets whose union is the original set. Some may be empty. The hypothesis permits infinite and nonclosed sets. Importing `TruthMines.BorsukEightDimensionalCover.Questions` registers the bound with `#frontier`. [Partition theorem](Partition.lean) · [Frontier statement](Questions.lean)

## Proof

Normalize to diameter one. Jung's theorem supplies an enclosing ball of radius $2/3$. A farthest point in the closure gives a second enclosing ball of radius one. Aligning this point with the last coordinate puts the set in a lens cut at height $81/200$. [Jung's theorem](../Core/Geometry/Jung.lean) · [Lens reduction](Lens.lean)

| Layer | Horizontal colors | Lower bound on the inner product of unit directions |
| --- | ---: | ---: |
| Lower | 14 signed axes and 64 even sign vectors | $-61/1000$ |
| Upper | 8 simplex sectors | $-7/9$ |

For the lower layer, choose a coordinate of greatest absolute value. A bound on the remaining six coordinates places the vector in an axis region. Otherwise an even signing makes all coordinates nonnegative except possibly one of smallest absolute value. In a sign region, normalize the coordinate sum to one. When two vectors have negative entries at different indices, a bilinear inequality on four rectangles bounds their inner product. Reflection in the all-ones line then gives the angular bound. [Region selection](SectorMembership.lean) · [Axis estimate](AxisAngle.lean) · [Sign estimate](SignCone.lean)

For the upper layer, identify horizontal space with the sum-zero hyperplane in eight coordinates and color by a greatest coordinate. The two angular estimates bound pointwise squared distances within each layer. Pulling back the color classes and taking diameters gives the result. [Simplex sectors](Upper.lean) · [Layer estimates](Layers.lean) · [Lens coloring](Cover.lean)

## Verification

```sh
LEAN_NUM_THREADS=2 lake build TruthMines.BorsukEightDimensionalCover.Questions
python3 tools/verify_lean.py --compiled --jobs 2 --timeout 900 --json TruthMines/BorsukEightDimensionalCover/*.lean
```
