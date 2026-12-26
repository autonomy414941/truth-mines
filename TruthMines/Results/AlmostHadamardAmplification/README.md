# AlmostHadamardAmplification

Lean 4 formalization of the universal order-four Hadamard characterization of flat unitary matrices,
minimality of order four for arbitrary phase selection, cyclic Fourier amplification with explicit
order-16 cutoff, and the orthogonal Hessian splitting and inertia formulas for real flat factors
from `experiments/almost-hadamard-amplification/README.md`.

## Statements

For a complex unitary matrix `W ∈ U(N)` and exponent `p > 0`, let
`entryEnergy p W = ∑ i, ∑ j, ‖W i j‖ ^ p` denote the entrywise `E_p` energy on `U(N)` with its
standard subtype topology from `Matrix (Fin N) (Fin N) ℂ`. A unitary `U ∈ U(n)` is flat (`IsFlat U`)
if `‖U i j‖ = 1 / √n` for every `i, j`.

For `z ∈ ℂ` with `‖z‖ = 1`, define the order-four complex Hadamard family indexed by `Fin 2 × Fin 2`:

`hadamard4 z (a, b) (c, d) = (1 / 2) * (-1) ^ (a c + b d) * z ^ (b c)`.

The flagship theorems in `Main.lean`, `OrderFour.lean`, `Curvature.lean`, and
`FourierAndRealFactors.lean` prove:

1. **Universal order-four Hadamard amplification** (`isFlat_iff_forall_hadamard4_isLocalMax`,
   `isFlat_iff_forall_hadamard4_isLocalMax_one`, `isFlat_iff_forall_hadamard4_isLocalMin`):
   for every `n : ℕ`, every `U ∈ U(n)`, and every `0 < p < 2` (in particular `p = 1`),
   `U` is flat if and only if `U ⊗ hadamard4 z` is a local maximizer of `E_p` on `U(4n)` for every
   `‖z‖ = 1`. For every `p > 2`, `U` is flat if and only if `U ⊗ hadamard4 z` is a local minimizer
   of `E_p` on `U(4n)` for every `‖z‖ = 1`.
   - Any unitary matrix `W ∈ U(n)` with a zero entry fails to be a local maximizer of `E_p` for
     `0 < p < 2` (`not_isLocalMaxOnUnitary_of_exists_zero`) and admits a smooth unitary curve with
     strict positive one-sided first-order `E_1` derivative
     (`exists_oneSided_firstOrder_increase_of_zero`).
   - Exact rational control witness (`controlWitnessU = [[3/5, 4/5], [-4/5, 3/5]]`,
     `controlWitnessC = [[0, i], [-i, 0]]`): tensoring with `hadamard4 (-1)` at phase `π / 2` yields
     exact `E_1` curvature `14 / 15 > 0` (`controlWitness_curvature_pi_div_two`,
     `controlWitness_not_isLocalMax_neg_one`), whereas tensoring with `hadamard4 1` at phase `0`
     yields exact `E_1` curvature `-56 / 5` (`controlWitness_curvature_zero`).
2. **Minimality of order four for arbitrary phase selection**
   (`order_four_minimal_for_arbitrary_phase_selection`, `hadamard4_realizedDoubleAngles_eq_unitCircle`):
   every flat unitary of order `1`, `2`, or `3` is monomially equivalent to its cyclic Fourier matrix
   (`flat_monomialEquiv_fourier_of_le_three`), so the union of realized double-angles across all flat
   unitaries of orders `1, 2, 3` is finite, whereas `{hadamard4 z | ‖z‖ = 1}` realizes every phase
   `θ ∈ ℝ` and covers the entire unit circle of double-angles.
3. **Cyclic Fourier amplification and explicit order-16 cutoff**
   (`isFlat_iff_eventually_fourier_isLocalMax`, `isFlat_iff_eventually_fourier_isLocalMin`,
   `fourier_not_isLocalMax_one_of_cutoff`, `order16_fourier_cutoff_368`):
   a unitary `U ∈ U(n)` is flat if and only if `U ⊗ fourierMatrix m` is a local maximizer of `E_p`
   (`0 < p < 2`) or local minimizer (`p > 2`) for all sufficiently large `m`. For `p = 1` and
   `m ≥ 3`, the Cauchy–Schwarz cutoff `(E_1(U)) ^ 2 < (1 - (π / (2m)) ^ 2) * n ^ 3` certifies that
   `U ⊗ fourierMatrix m` is not a local maximizer; in particular, every `U ∈ U(16)` with
   `E_1(U) < 63.999414` fails local maximality against `fourierMatrix m` for every `m ≥ 368`.
4. **Real flat orthogonal Hessian splitting and inertia** (`flat_entryEnergyFirstDeriv_one_eq`,
   `realFlat_entryEnergyCurvature_one_eq`, `realFlat_hessian_inertia`,
   `realFlat_hessian_inertia_order16`):
   for every zero-free `U ∈ U(n)` and real flat orthogonal factor `H ∈ O(m)` (`m ≥ 1`), the `E_1`
   first derivative on `U ⊗ H` sums over the diagonal Kronecker components, and the full `E_1`
   Hessian splits orthogonally as
   `√m * (∑_{k ≤ l} Q_{1, 0}(C_{k,l}) + ∑_{l < k} Q_{1, π/2}(C_{k,l}))`.
   Whenever `Q_{1, 0}` is negative semidefinite with complementary kernel `K₀` and negative subspace
   `N₀` and `Q_{1, π/2}` is negative definite, the full Hessian on `U ⊗ H` is negative semidefinite
   with exact nullity `(m (m + 1) / 2) * dim K₀` and negative index
   `(m (m + 1) / 2) * dim N₀ + (m (m - 1) / 2) * n ^ 2` — specializing for `n = 16`, `dim K₀ = 31`
   to `31 m (m + 1) / 2` zero and `225 m (m + 1) / 2 + 256 m (m - 1) / 2` negative directions.

`Questions.lean` registers these four settled statements for `#frontier` as
`UniversalOrderFourAmplification`, `OrderFourPhaseSelectionMinimality`,
`CyclicFourierAmplificationAndCutoff`, and `RealFlatOrthogonalHessianSplitting`.

## Definitions

All objects use faithful Mathlib definitions with no toy proxies:
- `Matrix.unitaryGroup`, `Matrix.IsHermitian`, and `Matrix.kronecker` (`⊗ₖ`) are Mathlib's
  standard unitary group, Hermitian predicate, and Kronecker product;
- `IsLocalMaxOnUnitary` and `IsLocalMinOnUnitary` are `IsLocalMaxOn` and `IsLocalMinOn` on
  `SetLike.coe (Matrix.unitaryGroup ι ℂ)` in the standard matrix topology;
- `entryEnergy`, `hadamard4`, and `fourierMatrix` use `Real.rpow` and `Complex.exp`;
- shared complex Hilbert–Schmidt inner product (`hsInner`, `hsNormSq`), Kronecker unitarity and
  Hermitian preservation, the standard orthonormal Hermitian basis `hermitianBasis`, simultaneous
  real orthonormal diagonalization of commuting real symmetric matrices, and smooth unitary
  exponential curves `unitaryExpCurve` (`W * exp (t • (I • B))`) are factored into
  `TruthMines/Core/LinearAlgebra/Unitary.lean`.

## Proof structure

1. `TruthMines/Core/LinearAlgebra/Unitary.lean`: Hilbert–Schmidt inner product and norm, Kronecker product
   identities, the orthonormal real-symmetric / purely-imaginary-skew-symmetric Hermitian basis
   `hermitianBasis` with completeness `∑ α, (E α)^2 = n • 1`, simultaneous real orthonormal
   eigenbasis of commuting real symmetric matrices, and second-order entrywise derivatives of
   `t ↦ W * exp (t • (I • B))`.
2. `Defs.lean`: `entryEnergy`, `IsFlat`, `entryPhase`, `IsLocalMaxOnUnitary`, `IsLocalMinOnUnitary`,
   `normalizedCurvature`, `RealizesPhase`, `MonomialEquiv`, `hadamard4`, `fourierMatrix`, and
   global extremality of flat unitaries via Jensen / Hölder (`flat_isGlobalMaxOnUnitary`,
   `flat_isGlobalMinOnUnitary`).
3. `OrderFour.lean`: unitarity, flatness, and universal phase-selection generator
   `hadamard4Generator` for `hadamard4 z`; finiteness of realized double-angles for any fixed flat
   unitary via characteristic-polynomial roots of `Vᵀ V`; monomial-equivalence invariance; full
   classification of flat unitaries of orders `1, 2, 3`; and order-four minimality.
4. `Curvature.lean`: exact first and second derivatives of `t ↦ entryEnergy p (W * exp(itB))`,
   Kronecker product curvature factorization `entryEnergyCurvature_kronecker_of_phase`, two-column
   Givens rotation `twoColRot` for zero entries (`0 < p < 2` and one-sided `E_1` slope), Takagi
   Hermitian tangent basis `exists_takagi_hermitianBasis` built from commuting real symmetric
   diagonalization, strict variance/covariance gaps (`strict_gap_pos_of_lt_two`,
   `strict_gap_neg_of_two_lt`), and existence of destabilizing `hadamard4 z` factors for all nonflat
   unitaries.
5. `FourierAndRealFactors.lean`: unitarity and flatness of `fourierMatrix m`, signed cyclic shift
   generators realizing the `π k / m` phase grid, eventual Fourier destabilization, Cauchy–Schwarz
   cutoff and order-16 `m ≥ 368` bound, Kronecker Hermitian basis isomorphism
   `hermitianKroneckerEquiv`, exact `E_1` first-derivative and real-flat Hessian splitting, and
   inertia dimension theorems via `Module.finrank`.
6. `Main.lean` and `Questions.lean`: bundled flagship equivalences, exact rational control witness
   (`14 / 15` vs `-56 / 5`), and `#frontier` registrations.

## Verification

From the repository root:

```bash
lake build TruthMines.Core.LinearAlgebra.Unitary TruthMines.Results.AlmostHadamardAmplification.Questions
python3 tools/verify_lean.py --compiled --jobs 2 --timeout 900 --json TruthMines/Core/LinearAlgebra/Unitary.lean TruthMines/Results/AlmostHadamardAmplification/*.lean
```

The proofs use no `sorry` and no `native_decide`, and depend only on the standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`.
