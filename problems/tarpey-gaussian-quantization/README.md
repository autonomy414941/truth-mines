# Tarpey’s conjecture on optimal Gaussian quantization

Status: open

For the standard Gaussian in dimension p, do the p+1 vertices of a suitably scaled regular simplex minimize expected squared distance to the nearest codeword among arbitrary p+1 points? This also controls the first noise-stability variation for balanced (p+1)-cell partitions in Plurality Is Stablest.

* Literature. [Gou and Long](https://arxiv.org/abs/2611.36858) treat three points. [Jandhyala](https://hexagonmath.org/abs/2612.02577v1) claims the tetrahedron. The centered equal-radius case follows from stochastic simplex domination ([Mulgund](https://arxiv.org/abs/2609.28452), [Jin et al.](https://arxiv.org/abs/2612.06442)).
* Argument to investigate. The Euclidean tensor price of a shared label is Gaussian mean width. For arbitrary codeword norms the corresponding optimization includes a shift and a quadratic penalty. Seek a global inequality by putting both effects into the same Hilbert placement or narrowing the possibilities for nonregular stationary configurations.
