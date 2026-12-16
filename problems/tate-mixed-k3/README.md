Status: open

# Mixed Tate for K3 surfaces over finite fields

Goal: prove Tate surjectivity for mixed products. [Draft PR 569](https://github.com/tomato414941/truth-mines/pull/569) gives minimum-dimension and projection-degree results.

## Latest checkpoint

The exceptional rank-eight cube case is no longer missing a projection-degree lower bound. For rank eight with dimension minimum eight, a single irreducible cycle that gives a numerically nonzero correspondence and projects separably to a minimum target has degree at least four. The non-cube targets retain the stronger degree-eight lower bound. For signed-cube realizations in general the edge argument gives the bound 2^(n-2).

If the rank-eight projected weights fill the 16 cube vertices, the actual signed vertex representation decomposes into the odd Walsh degrees one and three. Both components are irreducible. The sum of two vertices representing one axial root has a nonzero degree-three component before quotienting. Thus degree three must vanish in the actual weight space: the actual weights are the cube half-sums, not merely projected cube weights.

For each directed axis, the corresponding W subspace is the direct sum of 2^(n-2) disjoint wedge lines from complementary vertex pairs on its facet. Across all axes the lines form a single Galois orbit, and the algebraic diagonal edge projectors descend to a number field. A numerically nonzero correspondence has nonzero image in each line after extending coefficients. An isotropic axis vector therefore maps to a two-form whose 2^(n-2)-th power is nonzero. If the cover had fewer sheets, expansion of the same power after pulling back to a splitting alteration would repeat a sheet in every term and vanish. This proves the bound.

Draft PR 569 was updated and the static gate passed. No actual nonzero correspondence has been constructed.
