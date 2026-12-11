# `TruthMines.PiPlusEAndHermiteLindemann`

Pure-kernel Lean 4 formalization of the **Hermite–Lindemann Theorem** (rank-one Schanuel's Conjecture), **Hermite's Theorem** ($e$ is transcendental), **Lindemann's Theorem** ($\pi$ is transcendental), unconditional symmetric disjunctions and single-exception algebraic pencil bounds for $\pi + e$ and $\pi \cdot e$, the exact non-weakening equivalence between rank-two Schanuel's Conjecture at $(1, i\pi)$ and the algebraic independence of $(e, \pi)$, and two structural method barriers explaining why unary transcendence, $\mathbb{Q}$-linear independence, and rank-one exponential/logarithm methods cannot resolve the irrationality of $\pi + e$ or $\pi \cdot e$.

## Module Structure

1. **`Defs.lean`**:
   - Foundational definitions (`eulerNumber`, `complexEulerNumber`, `piPlusE`, `piTimesE`, `piMinusE`, `piDivE`, `eToThePi`, `piToTheE`, `piToThePi`), base-ring (`ℤ` vs. `ℚ`) and real-to-complex algebraicity/transcendence equivalences, field closure of algebraic numbers via `algebraicClosure`, and the rank-stratified formulation of Schanuel's Conjecture (`SchanuelClauseAt`, `SchanuelRankClause`, `SchanuelConjecture`, `SchanuelEulerPiClause`, `AlgebraicIndependentEulerPi`).
2. **`SymmetricExponentialForms.lean`**:
   - Bridges Mathlib's analytical Padé–Hermite remainder estimate (`Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart`) with prime-modulus factorial integrality and the fundamental theorem of symmetric polynomials to prove `symmetric_exponential_form_ne_zero`: for any nonconstant separable $P \in \mathbb{Z}[X]$ with $P(0) \neq 0$ and any $m \ge 1$ nonzero integer weights, any root-symmetric exponential linear form $\sum_j c_j \exp(\beta_j)$ with nonzero exponents is strictly nonzero.
3. **`HermiteLindemannAndTranscendence.lean`**:
   - Completes the algebraic half of Hermite–Lindemann without Galois-splitting casework via a formal-adjoint sum-of-squares exponential form $\Phi(x) = \sum_{k=0}^n c_k x^k$ paired with $\Psi(x) = \sum_{j=0}^n c_j x^{-j}$ so that $\Phi(e^\alpha)\Psi(e^\alpha)$ isolates the positive constant term $\sum_{k=0}^n c_k^2 > 0$ against a symmetric nonzero-exponent remainder:
     - `hermite_lindemann_complex` / `hermite_lindemann_real`: $\forall \alpha \neq 0,\ \mathrm{IsAlgebraic}\ \mathbb{Q}\ \alpha \implies \mathrm{Transcendental}\ \mathbb{Q}\ (\exp \alpha)$.
     - `transcendental_eulerNumber` / `transcendental_eulerNumber_int`: Hermite's theorem (1873), $e = \exp(1)$ is transcendental over $\mathbb{Q}$ and $\mathbb{Z}$ (filling a gap in Mathlib v4.35.0).
     - `transcendental_pi` / `transcendental_pi_int`: Lindemann's theorem (1882), $\pi$ is transcendental over $\mathbb{Q}$ and $\mathbb{Z}$.
     - `schanuelRankClause_zero` and `schanuelRankClause_one`: unconditional proof of Schanuel's Conjecture in ranks $0$ and $1$.
4. **`PiPlusEDisjunctionsAndPencils.lean`**:
   - All-$n$ elementary symmetric transcendence disjunction (`exists_transcendental_coeff_prod_X_sub_C`), complete pairwise transcendence and irrationality disjunction matrix (`(π + e, π · e)`, `(π - e, π · e)`, `(π + e, π - e)`, `(π · e, π / e)`, `(π + e, π / e)`, `(π + e, π² + e²)`), sharp single-exception pencil bounds across **all** real algebraic numbers $\alpha \in \overline{\mathbb{Q}} \cap \mathbb{R}$ (`subsingleton_algebraic_linear_pencil` for $\pi + \alpha e$, `card_transcendental_linear_pencil_ge`, and `subsingleton_algebraic_exp_scaled_pi` for $\pi e^\alpha$), and universal bivariate polynomial transcendence `transcendental_aeval_of_algebraicIndependentEulerPi` ($1 \le \deg P \implies \mathrm{Transcendental}\ \mathbb{Q}\ P(e, \pi)$).
5. **`MethodBarriers.lean`**:
   - **Exact Rank-Two Schanuel Equivalence**: `trdeg_eulerPiComplexSubalgebra_eq_schanuelSubalgebra`, `one_le_trdeg_schanuelSubalgebra_eulerPiTuple`, `trdeg_schanuelSubalgebra_eulerPiTuple_le_two`, and `schanuelEulerPiClause_iff_algebraicIndependentEulerPi` (`SchanuelEulerPiClause ↔ AlgebraicIndependentEulerPi`).
   - **Method Barrier I (Transcendence-Degree-One Curve Realizations)**: `additive_transcendence_degree_one_curve_barrier` and `multiplicative_transcendence_degree_one_curve_barrier`, realizing $(u, v) \in \mathbb{R}^2$ with $\mathrm{trdeg}_{\mathbb{Q}} \mathbb{Q}[u, v] = 1$, $u, v$ transcendental, $\mathbb{Q}$-linear independence (including full affine independence of $\{1, u, v\}$ in the multiplicative case), and all complementary combinations transcendental, yet $u + v = q \in \mathbb{Q}$ (resp. $u \cdot v = q \in \mathbb{Q}$).
   - **Method Barrier II (Hermite–Lindemann / Baker Locus Separation & Sheared Exponential Homomorphism Model)**: `bakerLogarithmLocus_inter_algebraic_eq_singleton_zero`, `algebraicExponentialLocus_disjoint_algebraic`, `euler_and_pi_exponential_locus_separation`, and `rank_one_schanuel_exponential_model_barrier` (global homomorphism $E_\varpi : (\mathbb{C}, +) \to (\mathbb{C}^\times, \cdot)$ with $\varpi = q - e > 0$, $E_\varpi(1) = e$, $E_\varpi(i\varpi) = -1$, and the full rank-one Hermite–Lindemann / root-of-unity trichotomy on $\mathrm{span}_{\mathbb{Q}}\{1, i\varpi\}$, yet $\varpi + e = q \in \mathbb{Q}$ and $\mathrm{trdeg}_{\mathbb{Q}} \mathbb{Q}[1, i\varpi, E_\varpi(1), E_\varpi(i\varpi)] = 1$).
6. **`Questions.lean`**:
   - Registers the settled theorems and open frontier problems (`PiPlusEIrrational`, `PiTimesEIrrational`, `PiPlusETranscendental`, `EulerAndPiAlgebraicallyIndependent`, `PiToTheEIrrational`, `FullSchanuelConjecture`) in `#frontier`.

## References

- C. Hermite, *Sur la fonction exponentielle*, C. R. Acad. Sci. Paris **77** (1873), 18–24, 74–79, 226–233, 285–293.
- F. Lindemann, *Über die Zahl $\pi$*, Math. Ann. **20** (1882), 213–225.
- S. Lang, *Introduction to Transcendental Numbers*, Addison-Wesley, 1966, pp. 30–31 (Schanuel's Conjecture).
- A. Baker, *Transcendental Number Theory*, Cambridge University Press, 1975.
- Yu. V. Nesterenko, *Modular functions and transcendence questions*, Sb. Math. **187** (1996), 1319–1348.
- M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren Math. Wiss. **326**, Springer, 2000.
