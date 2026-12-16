# Walsh coefficient growth under random projections

This research branch proves a bound for all complex Walsh polynomials on
the Boolean cube. The degree dependence is weaker than that announced
in a [November 18 draft by Ivanisvili](https://paatai.github.io/ai-proofs/bohnenblust-hille-degree-three-halves/bohnenblust-hille-degree-three-halves.pdf),
which gives order `d^(3/2)` by transporting bands of levels. The
[November 6 draft](https://paatai.github.io/ai-proofs/boolean-bohnenblust-hille/boolean-bohnenblust-hille.pdf)
also gives a better logarithmic factor at exponent two. This branch is
for reuse in further research.

## Statement

`TruthMines.WalshGrowth.boolean_bohnenblust_hille` in
[Main.lean](Main.lean) gives an absolute positive constant C. If d ≥ 1,
the coefficients a(S) vanish for |S| > d and the polynomial
∑ a(S) ∏_{i ∈ S} xᵢ is bounded in modulus by M on all sign vectors,
then

    ‖a‖_{2d/(d+1)} ≤ C d² (1 + log d)² M.

All dimensions are allowed, including zero. The normalization is the
one in which the characters have squared norm one for uniform measure.

## Proof

* At level two, test the coefficients across a cut against a matrix
  of entrywise fourth moment one. Orient each entry according to the
  row and column fourth moments. This reduces the problem to rows
  with Euclidean norm at most one. Bound large entries with an
  exponential moment estimate. For small entries, take an odd
  combination of product tests at two imaginary dilations to cancel
  the cubic error. Sum the remaining errors using fourth moments.
  The bound is of order d √(1 + log d) for the 4/3 norm.
* At higher levels, work with the single potential
  ∑_{|S|≥2} (r+1) (|a(S)|/Vᵣ)^(2r/(r+1)), where r = |S|,
  Vᵣ = r^(3/2 + 100/L) exp(−200/r) and L is about 1000 (1 + log d).
  Independently color the coordinates with L colors. Fixing the
  coordinates of one color at random signs gives a smaller cube
  unless that class is empty. The two-point noise estimate and a
  weighted logarithmic inequality control the change in potential.
  The entropy terms cancel in the needed direction by the entropy
  inequality for the L complements.
* Retain sets of size at least three for which no color appears more
  than half the time. A third moment bound pays for the exceptional
  colorings. A strict gain for the retained sets absorbs the quadratic
  term in an induction over the dimension. The factor r+1 saves
  a square root when passing from the potential to the final norm.
  Split complex coefficients into their real and imaginary parts.

The proof uses finite sums throughout. For context on the partition
approach see [Slote, Tseng and Volberg](https://arxiv.org/abs/2609.21144)
and [Barbosa et al.](https://arxiv.org/abs/2610.15363).
