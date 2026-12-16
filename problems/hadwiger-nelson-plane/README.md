Status: open

# Hadwiger–Nelson problem in the plane

**Open.** Decide whether the Euclidean unit-distance graph has chromatic number six or seven.

[Truth Mines draft PR #518](https://github.com/tomato414941/truth-mines/pull/518) records probabilistic formulations and restricted variants, not a solution. The exact unit-distance problem is distinct from the interval-forbidden graph.

Current side investigation: seek a finite five-chromatic annulus graph with strict edge lengths in (1,b) below the threshold in [Coloring distance graphs on the plane, Theorem 3.2(ii)](https://arxiv.org/abs/2201.04499). Together with the three reserved colors in their reduction, such a witness would improve an eight-color lower bound for interval-forbidden graphs, not resolve the unit-distance problem. Next: optimize against entire surviving four-colorings rather than sample geometric perturbations indiscriminately.
