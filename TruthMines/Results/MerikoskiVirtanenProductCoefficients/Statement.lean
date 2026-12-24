module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Refutation of Merikoski and Virtanen's Product-Coefficient Conjectures `(F_m)` for All `m ≥ 4`

In *On elementary symmetric functions of the eigenvalues of the sum and product of normal
matrices*, *Czechoslovak Mathematical Journal* **42** (117) (1992), no. 2, 193–198, p. 193,
J. K. Merikoski and A. Virtanen posed the product-coefficient conjectures `(F_m)` (`1 ≤ m ≤ n`)
and their unitarily equivalent diagonal-orbit formulations `(F'_m)`: for `n × n` complex normal
matrices `A` and `B` with eigenvalues `a₁, …, aₙ` and `b₁, …, bₙ` (equivalently `A' = diag(a)`
and `U B' U*` with `B' = diag(b)` and `U ∈ U(n)`), does the `m`-th elementary symmetric function
`E_m(A' U B' U*)` of the eigenvalues of their product always lie in the real convex hull of
`{ e_m(a₁ b_{σ(1)}, …, aₙ b_{σ(n)}) | σ ∈ Sₙ }`?

Merikoski and Virtanen noted that `(F₁)` holds by Horn / de Oliveira, `(Fₙ)` holds trivially by
multiplicativity of the determinant, and proved `(F_{n-1})` in Section 6 (pp. 196–197), so `(F_m)`
holds whenever `n ∈ {m, m + 1}`. Here we prove that for every fixed order `m ≥ 4`, `(F'_m)` (and
hence `(F_m)`) is false in matrix dimension `n = 3m - 1`.
-/

@[expose] public section

namespace TruthMines.Results.MerikoskiVirtanenProductCoefficients

open Matrix Polynomial

/-- The `m`-th elementary symmetric polynomial `e_m(x₁, …, xₙ)` of `x : ι → ℂ`. -/
def esymm {ι : Type*} [Fintype ι] (m : ℕ) (x : ι → ℂ) : ℂ :=
  ∑ s ∈ (Finset.univ : Finset ι).powersetCard m, ∏ i ∈ s, x i

/-- The `m`-th elementary symmetric function `E_m(C)` of the eigenvalues of `C ∈ ℂ^{n×n}`
counted with algebraic multiplicity, defined as the coefficient of `X^{n - m}` in
`det(X I + C) = (-C).charpoly`. -/
noncomputable def elemCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) (C : Matrix ι ι ℂ) : ℂ :=
  (-C).charpoly.coeff (Fintype.card ι - m)

/-- Merikoski and Virtanen's unitary product-coefficient conjecture `(F'_m)` in matrix order `n`
(*Czechoslovak Math. J.* **42** (117) (1992), no. 2, 193–198, p. 193): for all diagonal spectra
`a, b : Fin n → ℂ` and every unitary matrix `U ∈ U(n)`, `E_m(diag(a) U diag(b) U*)` lies in the
real convex hull of `{ e_m(a₁ b_{σ(1)}, …, aₙ b_{σ(n)}) | σ ∈ Sₙ }`. -/
def ProductCoefficientConjecture (m n : ℕ) : Prop :=
  ∀ (a b : Fin n → ℂ) (U : Matrix.unitaryGroup (Fin n) ℂ),
    elemCoeff m (Matrix.diagonal a *
      ((U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal b *
        star (U : Matrix (Fin n) (Fin n) ℂ))) ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) =>
        esymm m (fun i => a i * b (σ i)))

/-- Refutation of Merikoski and Virtanen's product-coefficient conjecture `(F'_m)` for every fixed
coefficient order `m ≥ 4`, realized in matrix dimension `n = 3m - 1`. -/
def Claim.allHigherProductOrdersFail : Prop :=
  ∀ m : ℕ, 4 ≤ m → ¬ ProductCoefficientConjecture m (3 * m - 1)

end TruthMines.Results.MerikoskiVirtanenProductCoefficients
