# Smooth two-end harmonic Dirichlet problem

This chapter treats the classical two-end Dirichlet problem on
`[0, τ] × ℝ`, with angular period `2π`, horizontal scale `μ > 0`,
and length `τ > 0`. For arbitrary real, smooth, odd, periodic data
`f, g` at the two ends it constructs actual functions `u, η : ℝ × ℝ → ℝ`
with

* `η(0,y)=f(y)` and `η(τ,y)=g(y)`;
* `u` even and `η` odd in the angular variable, both periodic, so in
  particular `η(x,0)=η(x,π)=0`;
* the physical Cauchy–Riemann equations
  `μ⁻¹ ∂ₓu = ∂ᵧη` and `∂ᵧu = −μ⁻¹ ∂ₓη`, and the harmonic equation
  `μ⁻² ∂ₓ²η + ∂ᵧ²η = 0`, at **every point of the closed strip**;
* both functions globally `ContDiff ℝ ∞` on the ambient plane, with
  an arbitrary specified value of `u(0,0)`.

The final declaration is
`TruthMines.Core.Analysis.HarmonicStrip.exists_harmonic_conjugate_strip`
in [Dirichlet.lean](Dirichlet.lean). All derivatives in its conclusion
are actual ambient Mathlib Fréchet derivatives. In particular, this
constructs a smooth solution up to the corners of `[0,τ] × [0,π]`,
rather than only a smooth solution on the open rectangle.

## Construction and source

The standard separated-variable solution uses the sine–hyperbolic-sine
ratios
`sinh(m μ(τ−x)) / sinh(m μτ)` and
`sinh(m μx) / sinh(m μτ)` for positive frequencies `m`.
See Victor Ivrii, *Partial Differential Equations*, Chapter 6,
[§6.2.4, equation (6.2.36)](https://www.math.toronto.edu/courses/apm346h1/20159/PDE-textbook/Chapter6/S6.2.html).
The real harmonic conjugate is obtained by taking the real part of the
same complex Fourier modes. Smooth odd periodic data satisfy the
endpoint compatibility conditions for all derivatives in the angular
direction.

The Lean proof uses both signs of the integer Fourier index without
reindexing; `frequency n = max 1 n.natAbs` (the original Fourier
coefficient used in the zero sine mode is zero). With
`q = exp(−m μτ)`, each pair of sine coefficients `a,b` determines
two complex decaying mode coefficients
`A=(q b−a)/(1−q²)`, `B=(b−q a)/(1−q²)`.
The imaginary part of
`A exp(−m μx−im y) + B exp(−m μ(τ−x)+im y)`
is the usual pair of sine–hyperbolic-sine ratios. The denominator is
uniformly bounded away from zero for fixed positive `μ,τ).
The factor `exp(−t)` is smoothly continued outside `t ≥ 0` by
multiplying by `Real.smoothTransition (t+1)`; it agrees exactly with the
exponential on the physical half-strip. Since this extension is made
before rescaling by frequency, all derivatives grow only polynomially
in frequency. Rapid summability then controls the entire ambient
smooth series. No harmonicity outside the physical strip is asserted.

| Module | Main content |
| --- | --- |
| [SineData.lean](SineData.lean) | `exists_sine_expansion`: actual AddCircle Fourier coefficients, all polynomial weights summable by repeated integration by parts, and pointwise sine inversion |
| [SmoothModes.lean](SmoothModes.lean) | Scaled cutoff and phase; `wave_smooth`, pointwise absolutely convergent synthesis, and actual derivative series |
| [CauchyRiemann.lean](CauchyRiemann.lean) | `wave_cr` and `reflectedWave_cr` for every point of each closed half-strip |
| [Dirichlet.lean](Dirichlet.lean) | Exact two-end system, parity and period, real Cauchy–Riemann equations, harmonicity from mixed derivative symmetry and continuity on the closure |

## Relation to the existing library

Mathlib's `Analysis.Fourier.AddCircle` supplies Fourier inversion and
integration by parts; `Analysis.Calculus.SmoothSeries` proves convergence
of Fréchet derivative series under summable uniform bounds.
`TruthMines.Core.Analysis.FourierWeights` supplies the summable inverse
square frequency weight. The new construction is the two-boundary
harmonic Dirichlet solution with its conjugate and smooth closed-strip
regularity; these are not provided by the existing circle Fourier
inversion or the maximum-principle/uniqueness results in
`Core.Analysis.EllipticPDE`. The physical scaled operator is written
explicitly using the two directions in the product normed space
`ℝ × ℝ`. This is not a new general Laplacian definition, nor is it a
claim of existence with arbitrary nonsymmetric rectangle boundary data.

All new Lean files are MIT licensed.
