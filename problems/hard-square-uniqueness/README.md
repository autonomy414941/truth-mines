# Strong spatial mixing and uniqueness of the square-lattice hard-core gas

Status: open

## Target

Certify a substantially larger interval of uniqueness in the nearest-neighbor hard-core gas on the square lattice. The critical activity is believed to be about 3.796. Sinclair, Srivastava, Štefankovič and Yin give 2.538. The December 11 preprint of [Eriksson](https://airr.science/papers/ARR-2026-5JPRDT07FR81ETEV/) claims strong spatial mixing to 2.580. Aim to go beyond both, treating the whole interval at once.

## Central gap

The Weitz recursion writes the occupation ratio at a vertex as the activity times the product of successive neighbor vacancy probabilities in smaller graphs. A proof using only the number of children loses all the short-cycle information. Even bounds on the growth rate of the tree lose the dependence of a child's sensitivity on its local geometry and marginal.

## Ruled out

- Argument: an endpoint-only proof of uniqueness is insufficient for the threshold, since monotonicity of uniqueness in uniform activity is open. The recent numerical work involving Peierls contours addresses the coexistence side.

## Next

Track deleted neighbors in a moving lattice window and optimize a concave sensitivity function of each type's marginal. Try to close the continuum of child marginals with exact tangent inequalities. Test adaptive neighbor orderings. If strong spatial mixing remains out of reach, consider bounds exploiting the absence of holes for weak spatial mixing.

## Branch / PR

square-lattice-spatial-mixing, in progress.
