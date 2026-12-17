# LaurentLocalPerturbations

Lean 4 formalization of the counterexample to the first equality in Conjecture 7.4 of Böttcher,
Embree and Lindner (BEL), *Spectral approximation of banded Laurent matrices with localized random
perturbations*, from `experiments/laurent-local-perturbations/README.md`.

## Statement

BEL Conjecture 7.4 asserts that, if a bounded component `G` of `ℂ \ a(𝕋)` lies in the spectrum of
the locally perturbed Laurent operator `A = a(S) + K` on `ℓ²(ℤ)`, then

$$\lim_n B_G(E_n) = \lim_n B_G(\sigma(T_n(a))) = \Lambda(a) \cap \overline G,$$

where `E_n = σ(C_n(a) + P_n K P_n)` is the spectrum of the perturbed periodic section,
`B_G(X) = (X ∩ G) ∪ ∂G`, and the limits are Hausdorff limits.

`bel74_firstEquality_counterexample` (`Main.lean`) proves, for `a(z) = z + z⁻¹ / 4` and the defect
`isolatingDefect` that cuts the four bonds of site `1` and puts `9 / 8` on its diagonal:

- the component `G` of `ℂ \ a(𝕋)` containing `0` is the open interior of the ellipse with
  semiaxes `5 / 4` and `3 / 4`, and `G ⊆ σ(A)`;
- `σ(T_n(a)) → [-1, 1]` in the Hausdorff metric, so `Λ(a) = [-1, 1]`;
- `B_G(E_n) → [-1, 1] ∪ {9 / 8} ∪ ∂G` and `B_G(σ(T_n(a))) → [-1, 1] ∪ ∂G`;
- hence no set is a common Hausdorff limit of the two sequences.

`Questions.lean` registers the statement for `#frontier` as `BEL74FirstEqualityCounterexample`
with the proof `bel74FirstEqualityCounterexample_proved`.

## Definitions

All objects are concrete Mathlib objects. `Ell2` is `lp (fun _ : ℤ => ℂ) 2`, `laurentOp a` is the
bounded operator `∑ₖ aₖ Sᵏ` built from the bilateral shift, `defectOp K` places the matrix `K` on
the sites `0, …, m - 1`, `spectrum ℂ` is Mathlib's spectrum in `ℓ²(ℤ) →L[ℂ] ℓ²(ℤ)` and in
`Matrix (Fin n) (Fin n) ℂ`, and `HausdorffTendsto` is convergence in
`TopologicalSpace.NonemptyCompacts ℂ`, whose metric is the Hausdorff distance.

## Proof structure

1. `Ellipse.lean`: the symbol curve `a(𝕋)` is the ellipse, its interior is the component of
   `ℂ \ a(𝕋)` containing `0`, and `‖r‖ ≥ 1` puts `r + (4r)⁻¹` outside the interior.
2. `ToeplitzSpectrum.lean`: sine eigenvectors give `σ(T_j(a)) = {cos(kπ / (j + 1))}`, and these
   sets converge to `[-1, 1]`.
3. `RingSpectrum.lean`: removing site `1` from the ring leaves the path `2, …, N - 1, 0`, so
   `C_N(a) + P_N K P_N` is permutation similar to `T_{N-1}(a) ⊕ [9 / 8]` for `N ≥ 4`.
4. `InfiniteSpectrum.lean`: for `λ ∈ G`, both roots of `r² - λr + 1/4` lie in the unit disc, and
   the left half-line carries a square-summable eigenvector of `A` with eigenvalue `λ`.
5. `Main.lean`: the two Hausdorff limits and their difference at the interior point `9 / 8`.

The bilateral eigenvector argument uses `TruthMines.Core.mem_spectrum_of_eigenvector` from
`TruthMines/Core/OperatorTheory/Resolvent.lean`.

## Scope

The experiment also proves BEL's Conjectures 7.1 and 7.2, the Hausdorff-convergence criterion
for periodic approximation (finitely many filled components and isolated defect eigenvalues), the
assertion about BEL's equation (2) in 7.3, and the subclaim that BEL's equation (1) fails on every
filled component. These rely on logarithmic potentials, weak limits of eigenvalue counting measures
and phase-torus arguments that are not available in Mathlib, and are not formalized here.

## Verification

From the repository root:

```bash
lake build TruthMines.LaurentLocalPerturbations.Questions
python3 tools/verify_lean.py --compiled --jobs 2 --timeout 900 --json TruthMines/LaurentLocalPerturbations/*.lean
```

The proofs use no `sorry` and no `native_decide`, and depend only on the standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`.
