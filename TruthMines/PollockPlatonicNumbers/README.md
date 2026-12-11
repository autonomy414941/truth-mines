# Pollock's Platonic Polyhedral Numbers Conjectures (1850)

This package (`TruthMines.PollockPlatonicNumbers`) formalizes the arithmetic and geometric theory
of Sir Frederick Pollock's 1850 additive-basis conjectures for the figurate numbers of the Platonic
solids, focusing on the two remaining open conjectures — **Pollock's Octahedral Numbers Conjecture**
(`g(O) = 7` for `O_n = n(2n^2 + 1)/3`) and **Pollock's Tetrahedral Numbers Conjecture** (`g(T) = 5`
for `T_n = n(n + 1)(n + 2)/6`) — together with pure-kernel refutations of Pollock's original
icosahedral (`13`) and dodecahedral (`21`) bounds and Watson–Brady quadratic pair-descent
reductions and `p`-adic single-fiber barriers.

## Main Machine-Checked Results

1. **Platonic Polyhedral `h*`-Vector Decompositions and Sharp Lower-Bound Thresholds
   (`GeometricIdentitiesAndSharpThresholds.lean`)**:
   * **Polyhedral decompositions**: `dodecahedralNumber_eq_tetrahedralNumber` (`D_n = T_{3n - 2}`),
     `octahedralNumber_eq_pyramidal_pair` (`O_n = P_n + P_{n - 1}`),
     `octahedralNumber_add_four_tetrahedral_eq` (`O_n + 4 T_{n - 1} = T_{2n - 1}`), and the exact
     Ehrhart-style `h*`-vector decompositions `O_n = T_n + 2 T_{n - 1} + T_{n - 2}` (`4` terms),
     `n^3 = T_n + 4 T_{n - 1} + T_{n - 2}` (`6` terms), and
     `I_n = T_n + 8 T_{n - 1} + 6 T_{n - 2}` (`15` terms), inducing general representation
     transfers (`IsSumOfDodecahedral s N → IsSumOfTetrahedral s N` and
     `IsSumOfOctahedral s N → IsSumOfTetrahedral (4 * s) N`).
   * **Sharp lower bounds and exact refutations (zero `native_decide`)**:
     * Tetrahedral: `17` and `27` require `5` tetrahedral numbers (`g(T) ≥ 5`).
     * Octahedral: `17` (minimal exception) and `309` (conjectural largest six-summand exception,
       `309 = O_7 + 4 O_3 + 2 O_1`) require `7` octahedral numbers (`g(O) ≥ 7`).
     * Icosahedral and dodecahedral: `95` requires `15` icosahedral numbers (refuting Pollock's
       `13` and `14`), and `79` requires `22` dodecahedral numbers (refuting Pollock's `21`).

2. **Watson–Brady Quadratic Pair Descent, Cubic-Band Theorems, and Single-Fiber vs. Anisotropic
   Multi-Fiber Barriers (`QuadraticDescentAndSingleFiberBarriers.lean`, `Questions.lean`)**:
   * **Centered and twisted cubic equivalences**: `IsSumOfTetrahedral s N` reduces equivalently to
     `6 N + ∑ m_i = ∑ m_i^3` (`m_i ≥ 1`), and `IsSumOfOctahedral s N` reduces equivalently to
     `3 N = 2 ∑ x_i^3 + ∑ x_i`.
   * **Watson (1952) and Brady (2016) quadratic/triangular pair identities and unconditional
     `8`-summand cubic bands**: proves both even-sum quadratic and odd-sum triangular pair
     identities for `T_n` and `O_n` (including the `6`-tetrahedral divisibility cancellation
     `∑ (T(a + b_i) + T(a - 1 - b_i)) = (2a + 1)(Δ_a + Δ_{b_1} + Δ_{b_2} + Δ_{b_3})`), and combines
     them with `Nat.sum_four_squares` to establish unconditional `8`-tetrahedral and `8`-octahedral
     representations across entire cubic bands with automatic nonnegativity (`b_i ≤ a`).
   * **Single-fiber local obstructions vs. anisotropic multi-fiber escapes**: proves that any
     two-pair `5`-tetrahedral single-fiber ansatz is obstructed at `M ≡ 3 (mod 4)` (even channel
     `b_1^2 + b_2^2`) or `M ≡ 5, 8 (mod 9)` (odd channel `Δ_{b_1} + Δ_{b_2}`), and any equal-fiber
     `7`-octahedral ansatz `O_c + 6 O_a + 4 a(b_1^2 + b_2^2 + b_3^2)` is obstructed at
     `M ≡ 7 (mod 8)`, whereas Brady's anisotropic `(a, a, 2a)` and `(a, a, 3a)` three-fiber
     couplings surject modulo `8` and modulo `16` respectively (relocating anisotropy to
     `14 mod 16` and `6 mod 9`).

## References

* F. Pollock, *On the extension of the principle of Fermat's theorem on the polygonal numbers to
  the higher order of series whose ultimate differences are constant*, Abstracts of the Papers
  Communicated to the Royal Society of London 5 (1850), 922–924.
* G. L. Watson, *Sums of eight values of a cubic polynomial*, J. London Math. Soc. 27 (1952),
  217–224.
* H. E. Salzer and N. Levine, *Table of integers not exceeding `1000000` that are not expressible
  as the sum of four tetrahedral numbers*, Math. Tables Aids Comput. 12 (1958), 141–144.
* Z. Brady, *Sums of seven octahedral numbers*, J. London Math. Soc. 93 (2016), 244–272
  (`https://arxiv.org/abs/1509.04316`).
* D. Basak, J. Saettone, A. Vatwani, and A. Zaharescu, *Representations as sums of icosahedral and
  dodecahedral numbers: proof of Pollock's conjectures* (`https://arxiv.org/abs/2608.08019`, 2026).
