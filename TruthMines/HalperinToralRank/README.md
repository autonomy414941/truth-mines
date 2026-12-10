# Multigrading Obstructions for Halperin's Toral Rank Conjecture

Lean 4 formalization of the Lie-algebraic and minimal-Sullivan CDGA multigrading obstruction
theorems from [`experiments/halperin-toral-rank-conjecture`](../../experiments/halperin-toral-rank-conjecture/README.md)
for the Deninger–Singhof / Ames–Cagliero–Cruz Euler-polynomial approach to Halperin's toral rank
conjecture.

## Main Proved Statements

For integers $s \ge 2$ and $m \ge 2s + 3$, writing $k = 2s$, $n = 2s + 2m$, $w = \binom{n}{2}$,
$b = \binom{2s}{2} + m + s$, and $u = \frac{k(k^2 - 1)}{3} + 2(m + s)$:

- **`stabilizer_of_subspaceP_eq_scalar`** (`Stabilizer.lean`): The infinitesimal linear stabilizer
  in $\operatorname{End}_{\mathbb{Q}}(L)$ ($L = V^*$) of the $b$-dimensional 2-form subspace
  $P \subseteq \Lambda^2 L$ consists solely of scalar endomorphisms $\lambda I_L$.
- **`HalperinLie.nilpotencyLength_eq_three`**, **`HalperinLie.finrank_center_eq`**,
  **`HalperinLie.indecomposable`**, and **`HalperinLie.lieDerivation_rigidity`** (`LieAlgebra.lean`):
  `HalperinLie s m` is an indecomposable 3-step nilpotent rational Lie algebra with
  $\dim_{\mathbb{Q}} Z(\mathfrak{g}) = w - b + u$, and every derivation acts as
  $(c I_V, 2c I_W, 3c I_U)$ modulo $W \oplus U$ and $U$.
- **`eulerPoly_norm_of_lieMultigrading`** (`LieAlgebra.lean`): Every internal Lie
  $\mathbb{Z}^r$-multigrading $G$ of `HalperinLie s m` ($r \ge 0$) has Laurent Euler polynomial
  $\ell_1$ norm equal to either $0$ (when $G$ is trivial) or $\|p_0\|_1$, where
  $p_0(T) = (1 - T)^n (1 - T^2)^w (1 - T^3)^u$.
- **`lieMultigrading_deficit_five_fifteen`** (`ParsevalDeficit.lean`): At $(s, m) = (5, 15)$
  ($\dim_{\mathbb{Q}} Z(\mathfrak{g}) = 1085$), every internal Lie $\mathbb{Z}^r$-multigrading $G$
  satisfies $\|p_G\|_1 < 2^{\dim_{\mathbb{Q}} Z(\mathfrak{g})}$, answering the multigrading
  question of Ames, Cagliero, and Cruz (`arXiv:1208.6588v3`) in the negative.
- **`infinite_family_lieMultigrading_exponential_deficit`** (`ParsevalDeficit.lean`): For every
  $h \ge 3$ at $(s, m) = (h^2, 4h^3 - h^2)$, every internal Lie $\mathbb{Z}^r$-multigrading $G$
  satisfies $\|p_G\|_1 \le \exp(-(1/800) z)\, 2^z$ where $z = \dim_{\mathbb{Q}} Z(\mathfrak{g})$.
- **`cdgaDiff_comp_cdgaDiff`**, **`cdgaDiff_mul`**, **`cdgaDeg_simply_connected`**,
  **`cdgaDiff_mem_wordFiltration`**, **`topTrace_cdgaDiff_eq_zero`**,
  **`poincarePairing_nondegenerate`**, **`odd_formalDim_sub_center_five_fifteen`**, and
  **`odd_formalDim_sub_center_infinite_family`** (`ExteriorCDGA.lean`): Complete construction of the
  simply connected minimal Sullivan rational exterior Poincaré CDGA `HalperinCDGA s m` with odd
  generators in degrees $(3, 5, 7)$ and formal dimension $3n + 5w + 7u$, including the algebraic
  parity hypothesis $\operatorname{Odd}(\mathrm{formalDim} - \dim_{\mathbb{Q}} Z(\mathfrak{g}))$
  at $(5, 15)$ and along $(h^2, 4h^3 - h^2)$ for all odd $h \ge 3$ (excluding the external
  smooth-manifold realization theorem Proposition 2.7 of Amann and Zoller, `arXiv:1910.04746v2`).
- **`cdgaEulerPoly_norm_le_finrank_cohomology`**, **`cdgaMultigrading_induces_lieMultigrading`**,
  **`cdgaMultigrading_deficit_five_fifteen`**, and
  **`infinite_family_cdgaMultigrading_exponential_deficit`** (`SullivanMultigrading.lean`): Graded
  Euler–Poincaré cohomology Betti lower bound $\|p_{G_C}\|_1 \le \dim_{\mathbb{Q}} H^*(C, d)$ and
  augmentation-filtration contraction transfer of every compatible $\mathbb{Z}^r$-multigrading on
  `HalperinCDGA s m` to a dual Lie $\mathbb{Z}^r$-multigrading on `HalperinLie s m` with identical
  Euler polynomial.
- **`Questions.lean`**: Registers `AmesCaglieroCruzMultigradingDeficit`,
  `HalperinLieInfiniteFamilyExponentialDeficit`, and `HalperinSullivanCDGAMultigradingObstruction`
  in `#frontier`.

## Module Structure

- `Stabilizer.lean` — Skew-symmetric two-forms on `Fin N`, subspace $P \subseteq \Lambda^2 L$ ($L = A \oplus B$ with $\dim A = 2s$, $\dim B = 2m$, $m$ coordinate 2-planes $B_i$, and $s$ Vandermonde-twisted graph 2-planes $E_j$), exact dimension $\dim_{\mathbb{Q}} P = b$, and scalar stabilizer rigidity.
- `LieAlgebra.lean` — 3-step nilpotent Lie algebra `HalperinLie s m`, exact nilpotency length $3$, center dimension $w - b + u$, indecomposability, derivation rigidity, and classification of all internal $\mathbb{Z}^r$-multigradings.
- `ParsevalDeficit.lean` — Roots-of-unity Parseval / Cauchy–Schwarz upper bound on $\|p_0\|_1^2$, strict deficit $\|p_0\|_1 < 2^{1085}$ at $(5, 15)$ via $N = 2711$, and uniform exponential deficit at $(h^2, 4h^3 - h^2)$ ($h \ge 3$).
- `ExteriorCDGA.lean` — Minimal Sullivan exterior CDGA `HalperinCDGA s m`, Koszul shuffle multiplication, interior contractions, Chevalley–Eilenberg differential ($d^2 = 0$ via Jacobi), Poincaré duality top trace, and formal-dimension parity.
- `SullivanMultigrading.lean` — Compatible $\mathbb{Z}^r$-multigradings `IsCDGAMultigrading`, graded Euler–Poincaré Betti bound, dual contraction transfer to `HalperinLie s m`, and all-multigrading CDGA deficit theorems.
- `Questions.lean` — `@[open_question, search_keys ...]` frontier declarations and settlement theorems.

## Verification

From a full Lake build workspace at the repository root:

```sh
lake build TruthMines.HalperinToralRank.Questions
python3 tools/verify_lean.py --compiled --json TruthMines/HalperinToralRank/*.lean
python3 -E -B -O experiments/halperin-toral-rank-conjecture/verify.py
python3 -E -B tools/check_submission.py --diff main --run-verifiers
```
