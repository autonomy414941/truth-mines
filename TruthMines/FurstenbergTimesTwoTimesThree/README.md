# Non-Weakening Sublattice Reductions and Spectral/Infinitesimal Barriers for Furstenberg's `×2, ×3` Conjecture

Hillel Furstenberg (*Math. Systems Theory* 1 (1967), 1–49) proved that the only infinite closed subset of $\mathbb{T} = \mathbb{R} / \mathbb{Z}$ simultaneously invariant under $\times 2$ and $\times 3$ is $\mathbb{T}$ itself, and posed the measure-theoretic **Furstenberg $\times 2, \times 3$ Conjecture**: every atomless (`NullSingletonClass`) Borel probability measure $\mu$ on `AddCircle (1 : ℝ)` that is jointly invariant and ergodic under $x \mapsto 2x$ and $x \mapsto 3x$ equals normalized Haar/Lebesgue measure `AddCircle.haarAddCircle`. Following the positive-entropy theorem of Rudolph (*Invent. Math.* 1990) and Johnson (*Israel J. Math.* 1992), the open frontier is the zero-entropy singular non-Rajchman regime.

This package formalizes the unmodified conjecture on `MeasureTheory.Measure (AddCircle (1 : ℝ))` in pure-kernel Lean 4 (`0` `sorry`, `0` `native_decide`, standard axioms only) and proves two non-weakening harmonic/arithmetic reductions alongside three machine-checked literature obstructions.

## Main Results

1. **Fourier Uniqueness, Rajchman Rigidity Collapse, and Arbitrary-Modulus Sublattice Equivalence (`FourierSublatticeReduction.lean`)**:
   - Proves Fourier uniqueness on `AddCircle (1 : ℝ)` (`measure_eq_of_measureFourierCoeff_eq`), $\times m$-invariance of `AddCircle.haarAddCircle` for all $m \ge 1$, and **Rajchman rigidity** (`eq_haarAddCircle_of_isTimesInvariant_of_rajchman`): any $\times p$-invariant ($p \ge 2$) Rajchman Borel probability measure on `AddCircle (1 : ℝ)` equals Haar measure, confining putative counterexamples strictly to non-Rajchman singular measures.
   - Establishes the quantitative lacunary Van der Corput / Bessel bound (`norm_sq_measureFourierCoeff_le_lacunary_avg`) along $B = p^t$ and combines Euler's congruence $2^{|(\mathbb{Z}/d_0\mathbb{Z})^\times|} \equiv 1 \pmod{d_0}$ with $\{2, 3\}$-smooth ray constancy to prove a **strict, non-weakening equivalence** (`furstenbergTimesTwoTimesThree_iff_arbitrarySublattice`):
     `FurstenbergTimesTwoTimesThreeConjecture` holds if and only if for every atomless jointly $(\times 2, \times 3)$-ergodic probability measure $\mu$, *there exists at least one* modulus $D \ge 1$ (allowed to depend on $\mu$) such that $\widehat{\mu}(D m) = 0$ for all positive integers $m$ coprime to $6$.

2. **The $\{2, 3\}$-Smooth Wiener–Cesàro Spectral Barrier & $7$-Divisible Arrowhead Herglotz–Bochner Collapse (`KloecknerAndWienerBarriers.lean`)**:
   - Proves (`smoothRaySeq_wiener_cesaro_barrier`) that the $\{2, 3\}$-smooth indicator sequence $c_k = \mathbf{1}_{k = 0 \lor |k| = 2^a 3^b}$ satisfies $c_0 = 1$, $c_{-k} = \overline{c_k}$, $|c_k| \le 1$, exact $(\times 2, \times 3)$ invariance ($c_{2k} = c_k$, $c_{3k} = c_k$), and Wiener's exact atomlessness $L^2$-Cesàro limit $\lim_{N \to \infty} \frac{1}{2N+1} \sum_{|k| \le N} |c_k|^2 = 0$, while $c_1 = 1 \ne 0$.
   - Proves (`no_probability_measure_perturbation_along_smoothRay`) using $7 \mid (8^{i+1} - 8^{j+1})$ that for *every* nonzero amplitude $\varepsilon \in \mathbb{C} \setminus \{0\}$, no Borel probability measure on `AddCircle (1 : ℝ)` can realize $\widehat{\mu}(k) = \varepsilon \cdot \mathbf{1}_{|k| \in \{2^a 3^b\}}$ ($k \ne 0$), separating $L^2$-Wiener spectral hypotheses from Herglotz–Bochner positivity.

3. **Benoît Kloeckner's (2015) Infinitesimal / Preimage-Sum Obstruction (`KloecknerAndWienerBarriers.lean`)**:
   - Constructs Kloeckner's uniformly convergent continuous Kubo primitive
     $$U(x) = \sum_{a=0}^{\infty} 2^{-a} \sum_{b=0}^{\infty} 3^{-b}\,\operatorname{fourier}(2^a 3^b)(x)$$
     on `AddCircle (1 : ℝ)`, proving continuity (`kloecknerPrimitive_continuous`), zero Haar mean (`kloecknerPrimitive_integral_zero`), non-triviality (`kloecknerPrimitive_fourier_one`), and simultaneous exact invariance under both the $2$-fold and $3$-fold preimage-sum Kubo operators (`kloecknerPrimitive_two_preimage_sum`, `kloecknerPrimitive_three_preimage_sum`), ruling out first-order linearized Wasserstein-$1$ tangent proofs around Haar measure.

4. **Quadratic Logarithmic $(\times p, \times q)$-Torsion Orbit Lower Bound vs. Mersenne $(\times 2, \times 4)$ Separation (`TorsionOrbitGrowth.lean`)**:
   - Proves (`quadratic_log_torsion_orbit_lower_bound`, `six_pow_torsion_orbit_lower_bound`) that for any multiplicatively independent $p, q \ge 2$ and any modulus $r \ge (pq)^L$ coprime to $pq$, every $(\times p, \times q)$-invariant subset $H \subseteq \mathbb{Z}/r\mathbb{Z}$ containing a unit has cardinality $|H| > L^2$, whereas for the multiplicatively dependent pair $(2, 4)$, every Mersenne modulus $r = 2^L - 1$ ($L \ge 2$) admits a $(\times 2, \times 4)$-invariant unit orbit of exact linear size $L < L^2$ (`mersenne_two_four_orbit_card_eq`).

## Module Layout

| Module | Contents |
| --- | --- |
| `Basic.lean` | `circleMulMap`, `IsTimesInvariant`, `IsJointlyTimesErgodic`, `MultiplicativelyIndependent`, `FurstenbergTimesTwoTimesThreeConjecture`, `FurstenbergTimesPTimesQConjecture`, atomlessness of `haarAddCircle`, and atomic Dirac witness `not_furstenberg_without_nullSingletonClass` |
| `TorsionOrbitGrowth.lean` | Quadratic logarithmic torsion-orbit lower bound (`quadratic_log_torsion_orbit_lower_bound`, `six_pow_torsion_orbit_lower_bound`) and Mersenne `(×2, ×4)` linear ceiling (`mersenne_two_four_orbit_card_eq`) |
| `FourierSublatticeReduction.lean` | Fourier uniqueness on `AddCircle (1 : ℝ)`, `isTimesInvariant_haarAddCircle`, Rajchman rigidity (`eq_haarAddCircle_of_isTimesInvariant_of_rajchman`), lacunary Van der Corput bound, and non-weakening arbitrary-sublattice equivalence (`furstenbergTimesTwoTimesThree_iff_arbitrarySublattice`) |
| `KloecknerAndWienerBarriers.lean` | `{2, 3}`-smooth Wiener–Cesàro barrier (`smoothRaySeq_wiener_cesaro_barrier`), `7`-divisible `8^i` Herglotz–Bochner collapse (`no_probability_measure_perturbation_along_smoothRay`), and Kloeckner's continuous simultaneous `(2, 3)`-preimage-sum primitive (`kloecknerPrimitive`) |
| `Questions.lean` | `@[open_question]` frontier registration for the open `×2, ×3` and `×p, ×q` conjectures and five settled reductions and obstructions |

## References

* H. Furstenberg (1967), *Disjointness in ergodic theory, minimal sets, and a problem in Diophantine approximation*, Math. Systems Theory 1, 1–49.
* R. Lyons (1988), *On measures simultaneously invariant under $\times p$ and $\times q$*, Israel J. Math. 61, 219–224.
* D. J. Rudolph (1990), *$\times 2$ and $\times 3$ invariant measures and entropy*, Invent. Math. 99, 455–487.
* A. S. A. Johnson (1992), *Measures on the circle invariant under multiplication by a nonlacunary subsemigroup of the integers*, Israel J. Math. 80, 285–310.
* B. R. Kloeckner (2017 / online 2015), *Counter-examples to an infinitesimal version of the Furstenberg conjecture*, Ergodic Theory Dynam. Systems 37, 1910–1923.
