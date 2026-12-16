Status: open

# Hadwiger–Nelson problem in the plane

**Open.** Decide whether the Euclidean unit-distance graph has chromatic number six or seven.

[Truth Mines draft PR #518](https://github.com/tomato414941/truth-mines/pull/518) records probabilistic formulations and restricted variants, not a solution.

Side investigation: the exact radius-independent cutoff in the annulus is sqrt(2) for four colors and 2 cos(pi/k) for k>=5. Above the cutoff, any proper k-coloring must differ between the two boundary circles on a positive fraction of directions. This follows even without measurability using finite angular meshes. None of these bounds is an unrestricted chromatic lower bound.

Prior art: [Chybowska-Sokol, Junosza-Szaniawski and Wesek](https://arxiv.org/abs/2201.04499), Proposition 4.1, supplies the radial constructions for k=4 through 8. [Parts](https://arxiv.org/abs/2303.14722), Section 3 and Table 5, considers nonradial tilings; Table 1 reports a general eight-color lower threshold about 1.387777. Do not confuse that global statement with the older five-chromatic annulus witness at b>1.47145.
