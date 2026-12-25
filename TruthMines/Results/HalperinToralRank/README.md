# Multigrading Obstructions for Halperin's Toral Rank Conjecture

Lean 4 formalization of Lie-algebraic and minimal-Sullivan CDGA multigrading obstruction
theorems for the Deninger–Singhof / Ames–Cagliero–Cruz Euler-polynomial approach to Halperin's
toral rank conjecture.

## Main Proved Statements

The public claim specifications are declared in `Statement.lean` (under `Claim.*`) and proved in
`Solution.lean`:

- **`amesCaglieroCruzMultigradingDeficit`**: Negative resolution of the multigrading question of
  Ames, Cagliero, and Cruz (`arXiv:1208.6588v3`, Section 1): `HalperinLie 5 15` is an
  indecomposable, positively graded 3-step nilpotent rational Lie algebra with
  $\dim_{\mathbb{Q}} Z(\mathfrak{g}) = 1085$ such that every internal Lie
  $\mathbb{Z}^r$-multigrading $G$ satisfies $\|p_G\|_1 < 2^{\dim_{\mathbb{Q}} Z(\mathfrak{g})}$.
- **`halperinLieInfiniteFamilyExponentialDeficit`**: Uniform infinite-family exponential deficit
  for positively graded, indecomposable 3-step nilpotent rational Lie algebras
  `HalperinLie (h ^ 2) (4 * h ^ 3 - h ^ 2)` ($h \ge 3$): every internal Lie
  $\mathbb{Z}^r$-multigrading $G$ satisfies $\|p_G\|_1 \le \exp(-(1/800) z)\, 2^z$ where
  $z = \dim_{\mathbb{Q}} Z(\mathfrak{g})$.
- **`halperinSullivanCDGAMultigradingObstruction`**: Complete minimal-Sullivan rational exterior
  Poincaré CDGA `HalperinCDGA s m` with odd generators in degrees $(3, 5, 7)$ and formal dimension
  $3n + 5w + 7u$, satisfying $d^2 = 0$, the graded Leibniz rule, Poincaré coboundary trace
  vanishing and pairing nondegeneracy, and the graded Euler–Poincaré cohomology Betti lower bound
  $\|p_{G_C}\|_1 \le \dim_{\mathbb{Q}} H^*(C, d)$ across all compatible
  $\mathbb{Z}^r$-multigradings; together with the strict deficit at $(5, 15)$, uniform exponential
  deficit along $(h^2, 4h^3 - h^2)$ ($h \ge 3$), and algebraic parity
  $\operatorname{Odd}(\mathrm{formalDim} - \dim_{\mathbb{Q}} Z(\mathfrak{g}))$ (excluding the
  external smooth-manifold realization theorem Proposition 2.7 of Amann and Zoller,
  `arXiv:1910.04746v2`).

## Module Structure

- `Statement/Lie.lean` — Core definitions of `HalperinLie s m`, its Lie algebra instances, natural grading, internal `ℤ^r`-multigradings, and Laurent Euler polynomial `ℓ₁` norm.
- `Statement/CDGA.lean` — Core definitions of `HalperinCDGA s m`, Koszul product, Chevalley–Eilenberg differential, cohomological grading, word filtration, Poincaré top trace, cohomology, and compatible CDGA multigradings.
- `Statement.lean` — Public `Claim.*` propositions.
- `Stabilizer.lean` — Skew-symmetric two-forms on `Fin N`, subspace $P \subseteq \Lambda^2 L$, exact dimension $\dim_{\mathbb{Q}} P = b$, and scalar stabilizer rigidity (`stabilizer_of_subspaceP_eq_scalar`).
- `LieAlgebra.lean` — Nilpotency length $3$, center dimension $w - b + u$, indecomposability, derivation rigidity, and classification of all internal $\mathbb{Z}^r$-multigradings.
- `ParsevalDeficit.lean` — Roots-of-unity Parseval / Cauchy–Schwarz upper bound on $\|p_0\|_1^2$, strict deficit at $(5, 15)$ via $N = 2711$, and uniform exponential deficit at $(h^2, 4h^3 - h^2)$ ($h \ge 3$).
- `ExteriorCDGA.lean` — Proof of $d^2 = 0$, graded Leibniz rule, simple connectivity, Poincaré duality, and formal-dimension parity.
- `SullivanMultigrading.lean` — Graded Euler–Poincaré Betti bound, dual contraction transfer to `HalperinLie s m`, and all-multigrading CDGA deficit theorems.
- `Solution.lean` — Public theorems matching `Statement.lean`.

## Verification

From a full Lake build workspace at the repository root:

```sh
lake build TruthMines.Results.HalperinToralRank.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/HalperinToralRank/*.lean TruthMines/Results/HalperinToralRank/Statement/*.lean
```
