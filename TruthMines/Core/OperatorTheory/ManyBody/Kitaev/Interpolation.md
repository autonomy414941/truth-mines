# Global spectral gap of the physical unary-clock interpolation

[Aharonov, van Dam, Kempe, Landau, Lloyd, and Regev](https://arxiv.org/abs/quant-ph/0405098)
define the five-local interpolation. [Deift, Ruskai, and Spitzer, equation (4)
and Theorem 2](https://arxiv.org/abs/quant-ph/0605156) sharpen the spectral gap to
inverse-square order. This development concerns the resulting whole-register
spectral statement, not adiabatic time evolution, computational equivalence, or
a complexity-hardness theorem.

The initial Hamiltonian is the sum of the existing clock and input penalties
and a projector penalizing the first clock bit being one. Interpolation.lean
defines the convex combination of this matrix and the history-state endpoint
in EndpointSpectrum.lean for a real parameter s in the closed unit interval.

## Lean result

Import `TruthMines.Core.OperatorTheory.ManyBody.Kitaev.InterpolationGap`.
`Kitaev.uniformInterpolation` gives the positive five-local term decomposition
and the gap between the simple least eigenvalue and every other eigenvalue.

## Proof

Write N = T + 1 for the number of clock times. On the hyperplane orthogonal
to the all-zero word, the diagonal initial Hamiltonian has Rayleigh gap at
least one. For the final Hamiltonian, the same hyperplane forces the all-zero
input coordinate at time zero to vanish. In the moving circuit frame, bound
each coordinate path by telescoping from a zero value inserted before time
zero. The squared legal-clock mass is at most N² times the sum of the initial
off-input mass and all squared propagation differences. The clock penalties
control the illegal-clock mass separately. Thus the final endpoint has a
Rayleigh lower bound g = 1/(2N²) on this same hyperplane.

Convex combination gives a lower bound m = 1 − s + sg on that hyperplane.
Two independent eigenvectors strictly below m would have a nonzero linear
combination in it. The normalized history is a trial state for the least
eigenvalue, with energy (1 − s)(1 − 1/N), because only the first-clock-bit
penalty contributes. The resulting gap is at least (1 − s)/N + sg, and hence
at least g. This proves simplicity of the least eigenvalue on the whole
physical register and does not assert an optimal numerical constant.

## Prior formalizations

[Cslib Frontier's KitaevSpectral](https://www.cslib.io/cslib-frontier/CslibFrontier/Foundations/Quantum/KitaevSpectral.html)
addresses an abstract legal-time path and endpoint projector inequality,
not this physical interpolation. Truth Mines already proves the final endpoint
on the full register; this result uses it directly and covers every parameter.
