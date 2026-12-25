# The Lee–Yang Theorem and the Ising Model in a Magnetic Field

## Scope and track alignment

This directory covers a part of Target 2 (*DLR Gibbs measures & cluster expansions*) of the approved
`lattice-statmech-critical` foundation track in [`FOUNDATIONS.md`](../../../FOUNDATIONS.md), under
the namespace `TruthMines.Core.Probability.StatMech`: the theorem of Lee and Yang on the zeros of the
partition function, and the uniqueness of the Gibbs measure of the ferromagnetic Ising model in a
magnetic field `h ≠ 0`.

## Setting

The spins have the values `±1`, represented by `Bool` (`isingSpin`). For a locally finite graph `G`,
a finite set `Λ` of vertices and a boundary condition `η`, `isingMeasure G Λ β h η` is the law of a
configuration which agrees with `η` off `Λ`, with the weight `exp (β ∑ σ x σ y + h ∑ σ x)`. The first
sum is over the edges which meet `Λ`, and the second one over the vertices in `Λ`. The field `h` is
`β` times the field in the energy. Gibbs measures are those of
[`Gibbs/Specification.lean`](../Gibbs/Specification.lean).

## Results

1. **The theorem of Lee and Yang** (`lee_yang`, `lee_yang_circle`). Consider finitely many spins with
   ferromagnetic pair interactions, which may depend on the pair. If the magnetic field has a
   positive real part at every site, the partition function is not zero. In a homogeneous complex
   field, all its zeros are purely imaginary.
2. **A bound for the second difference** (`log_freePartition_add_log_freePartition_le`). For real
   `h ≠ 0`, the quantity `log Z (h + t) + log Z (h - t) - 2 log Z h` is at most the number of sites
   times a function of `h` and `t` which is of the order `t ^ 2`, for all these interactions.
3. **The criterion of Lebowitz and Martin-Löf** (`existsUnique_isGibbsMeasure_ising_iff`). Let the
   graph be countable and `β ≥ 0`. There is exactly one Gibbs measure if and only if the
   magnetizations for the boundary conditions `+` and `-` agree at every vertex. They are the limits
   of the mean spins as the volume increases (`tendsto_isingMagnetization`).
4. **Uniqueness in a magnetic field** (`existsUnique_isGibbsMeasure_ising`). If the graph is also
   vertex-transitive and amenable, there is exactly one Gibbs measure for all `β ≥ 0` and `h ≠ 0`.
   This applies to `ℤ^d` for every `d` (`integerLattice_existsUnique_isGibbsMeasure_ising`).
5. **The phase diagram on `ℤ^d`** for `d ≥ 2`, off the critical point
   (`integerLattice_existsUnique_isGibbsMeasure_ising_iff`). For `β ≥ 0` with `β ≠ β_c`, there is more
   than one Gibbs measure if and only if `h = 0` and `β > β_c`. On `ℤ²`, `β_c = log (1 + √2) / 2`
   (`integerLattice_two_existsUnique_isGibbsMeasure_ising_iff`). For `h = 0` this uses the results on
   the Potts model in [`Potts/`](../Potts/GibbsMeasures.lean).

## Modules

- [`LeeYang.lean`](LeeYang.lean): the theorem of Lee and Yang, and the bound for the second
  difference.
- [`Measure.lean`](Measure.lean): the Ising measures in finite volume, their specification, and the
  monotonicity in the boundary condition.
- [`Magnetization.lean`](Magnetization.lean): the magnetizations in infinite volume, and the
  criterion for uniqueness.
- [`Uniqueness.lean`](Uniqueness.lean): uniqueness in a magnetic field.
- [`PhaseDiagram.lean`](PhaseDiagram.lean): the phase diagram on `ℤ^d`.

The Ising and the Potts measures are both cases of `weightMeasure` in
[`Gibbs/FiniteSpins.lean`](../Gibbs/FiniteSpins.lean).

## Proof

The theorem of Lee and Yang is proved by induction over the edges, with the method of Asano. If the
fugacities at the two endpoints of a new edge get a common factor `t`, the partition function is a
quadratic polynomial in `t` without zeros in the closed unit disc. The new interaction replaces it by
a combination of its coefficients, which is not zero.

The zeros in the fugacity `exp (-2 h)` lie on the unit circle. So the square of the partition
function in a real field is a product of the factors `2 (cosh (2 h) - x)` with `|x| ≤ 1`, one for each
site, which gives the bound for the second difference.

For uniqueness, compare the partition functions with the boundary conditions `+` and `-`. The
logarithm of a partition function is convex in `h`, and its derivative is the total magnetization. So
the difference of the magnetizations per site is at most the second difference with step `t`, divided
by `t` and by the volume, plus a boundary term. In an amenable graph the boundary term can be made
arbitrarily small for fixed `t`. Then `t` tends to `0`. The proof uses only bounds in finite volume.
The existence of the pressure is not needed.

## Not treated here

The pressure in infinite volume and its analyticity for `h ≠ 0`, the point `h = 0`, `β = β_c`, the
decay of correlations, quasi-transitive graphs, and the graphs which are not amenable, where
uniqueness can fail for some `h ≠ 0`.

## Related formalizations

- [`phasetr/ising-model`](https://github.com/phasetr/ising-model) (Lean 4) also contains the theorem
  of Lee and Yang. According to its documentation, it covers the analyticity of the free energy in
  infinite volume, correlation inequalities, and the uniqueness of the state at high temperature by
  Dobrushin's method, which are not treated here. We did not find the uniqueness of the
  Gibbs measure for `h ≠ 0` in its documentation. No code is taken from it.

## References

- T. D. Lee, C. N. Yang, *Statistical theory of equations of state and phase transitions. II. Lattice
  gas and Ising model*, Phys. Rev. 87 (1952) 410–419.
- T. Asano, *Theorems on the partition functions of the Heisenberg ferromagnets*, J. Phys. Soc. Japan
  29 (1970) 350–359.
- D. Ruelle, *Extension of the Lee–Yang circle theorem*, Phys. Rev. Lett. 26 (1971) 303–304.
- J. L. Lebowitz, A. Martin-Löf, *On the uniqueness of the equilibrium state for Ising spin systems*,
  Comm. Math. Phys. 25 (1972) 276–282.
- J. Jonasson, J. E. Steif, *Amenability and phase transition in the Ising model*, J. Theoret. Probab.
  12 (1999) 549–559.
- S. Friedli, Y. Velenik, *Statistical Mechanics of Lattice Systems: A Concrete Mathematical
  Introduction*, Cambridge University Press, 2017, Chapter 3.
