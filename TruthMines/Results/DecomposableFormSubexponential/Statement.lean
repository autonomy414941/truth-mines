module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Norm.Defs
public import TruthMines.Core.Analysis.SubexponentialGrowth
public import TruthMines.Core.NumberTheory.NumberFieldHeightsAndSUnits

set_option autoImplicit false

/-!
# Statements: Sub-Exponential Bounds for Decomposable Forms, Tower Norm Forms, and Monogenic `S`-Orders

Public definitions and claim statements for `TruthMines.Results.DecomposableFormSubexponential`.
-/

@[expose] public section

open TruthMines.Core.Analysis.SubexponentialGrowth (subexpPsi)

namespace TruthMines.DecomposableFormSubexponential

open scoped Classical BigOperators Polynomial
open NumberField
open TruthMines.Core
open TruthMines.Core.NumberTheory

/-- Evaluate an `m`-variable linear form `ℓ : Fin m → R` at `x : Fin m → R`. -/
def evalLinearForm {R : Type*} [CommSemiring R] {m : ℕ} (ℓ : Fin m → R) (x : Fin m → R) : R :=
  ∑ u : Fin m, ℓ u * x u

/-- Evaluate a factored decomposable form `c₀ * ∏ i : Fin n, (evalLinearForm (ℒ i) x) ^ (e i)`. -/
def evalFactoredDecomposable {R : Type*} [CommSemiring R] {m n : ℕ}
    (c₀ : R) (ℒ : Fin n → Fin m → R) (e : Fin n → ℕ) (x : Fin m → R) : R :=
  c₀ * ∏ i : Fin n, (evalLinearForm (ℒ i) x) ^ (e i)

/-- **Triangle Adjacency `𝒢(ℒ)` (Győry 1978 / 2019 `arXiv:1901.11289v1`, §3)**:
Two linear forms `ℒ i` and `ℒ j` are adjacent in the triangle graph `𝒢(ℒ)` if there exist an index
`c : Fin n` and nonzero scalars `a₁, a₂, a₃ ∈ L \ {0}` such that `a₁ ℒ i + a₂ ℒ j + a₃ ℒ c = 0`.
Unlike Győry's presentation, we do not additionally require `ℒ i` and `ℒ j` to be `L`-linearly
independent: proportional nonzero forms have constant ratio and satisfy the same three-term
identity, making this hypothesis slightly weaker without affecting ratio bounds. -/
def TriangleAdj {L : Type*} [Field L] {m n : ℕ}
    (ℒ : Fin n → Fin m → L) (i j : Fin n) : Prop :=
  ∃ (c : Fin n) (a₁ a₂ a₃ : L),
    a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ a₃ ≠ 0 ∧
      ∀ u : Fin m, a₁ * ℒ i u + a₂ * ℒ j u + a₃ * ℒ c u = 0

/-- The `L`-linear subspace spanned by the `TriangleAdj`-connected component of `i : Fin n`. -/
noncomputable def triangleComponentSpan {L : Type*} [Field L] {m n : ℕ}
    (ℒ : Fin n → Fin m → L) (i : Fin n) : Submodule L (Fin m → L) :=
  Submodule.span L
    (ℒ '' ({i' : Fin n | Relation.ReflTransGen (TriangleAdj ℒ) i i'} : Set (Fin n)))

/-- **Component-Bridge Adjacency `ℋ(ℒ_{0,1}, …, ℒ_{0,k})` (Győry 2019 `arXiv:1901.11289v1`, §3)**:
Two indices `i, j : Fin n` are linked across the finite bridge set `ℬ` if some bridge linear form
`b ∈ ℬ` lies simultaneously in the `L`-linear span of `i`'s triangle component and in the
`L`-linear span of `j`'s triangle component. -/
def BridgeAdj {L : Type*} [Field L] {m n : ℕ}
    (ℒ : Fin n → Fin m → L) (ℬ : Finset (Fin m → L)) (i j : Fin n) : Prop :=
  ∃ b ∈ ℬ, b ∈ triangleComponentSpan ℒ i ∧ b ∈ triangleComponentSpan ℒ j

/-- **Győry `(𝒢, ℋ)`-Connectivity and Full Dual Rank (Conditions `(i)` and `(ii)` of
Győry 2019 `arXiv:1901.11289v1`, Theorem 3)**:
`ℒ : Fin n → Fin m → L` is nonempty, spans `(Fin m → L)` over `L` (rank `m`), and has every pair of
factors `i, j : Fin n` connected by a chain of `TriangleAdj` and `BridgeAdj` steps. When `ℬ = ∅`,
`BridgeAdj ℒ ∅` is empty and this reduces verbatim to single-component triangular connectivity
`𝒢(ℒ)` with no bridge non-vanishing side condition. -/
structure IsGyoryConnected {L : Type*} [Field L] {m n : ℕ}
    (ℒ : Fin n → Fin m → L) (ℬ : Finset (Fin m → L)) : Prop where
  nonempty_factors : Nonempty (Fin n)
  span_eq_top : Submodule.span L (Set.range ℒ) = ⊤
  connected :
    ∀ i j : Fin n,
      Relation.ReflTransGen (fun a b => TriangleAdj ℒ a b ∨ BridgeAdj ℒ ℬ a b) i j

/-- A multivariate polynomial `F ∈ K[X₁, …, Xₘ]` admits a linear factorization over `L / K` if
`F` evaluates over `L` as `c₀ * ∏ i : Fin n, (evalLinearForm (ℒ i) x) ^ (e i)` with `c₀ ≠ 0` and
positive multiplicities `1 ≤ e i`. -/
structure IsLinearFactorization (L : Type*) {K : Type*} [Field K] [Field L] [Algebra K L]
    {m n : ℕ} (F : MvPolynomial (Fin m) K) (c₀ : L)
    (ℒ : Fin n → Fin m → L) (e : Fin n → ℕ) : Prop where
  c₀_ne_zero : c₀ ≠ 0
  pos_exp : ∀ i : Fin n, 1 ≤ e i
  eval_eq :
    ∀ x : Fin m → L,
      MvPolynomial.eval₂ (algebraMap K L) x F = evalFactoredDecomposable c₀ ℒ e x

/-- The `(r + 1)`-variable `K`-linear combination
`∑_{u < r} x_u v_u + x_r θ ∈ M` associated to a `K`-basis `v : Fin r → F` and an element `θ ∈ M`
in a field tower `K ⊆ F ⊆ M`. -/
noncomputable def towerLinearComb
    {K F M : Type*} [Field K] [Field F] [Field M]
    [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M]
    {r : ℕ} (v : Module.Basis (Fin r) K F) (θ : M) (x : Fin (r + 1) → K) : M :=
  (∑ u : Fin r, algebraMap K M (x (Fin.castSucc u)) * algebraMap F M (v u)) +
    algebraMap K M (x (Fin.last r)) * θ

/-- The `(r + 1)`-variable tower norm form `N_{M/K}(∑_{u < r} x_u v_u + x_r θ) ∈ K`. -/
noncomputable def towerNormForm
    {K F M : Type*} [Field K] [Field F] [Field M]
    [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M]
    {r : ℕ} (v : Module.Basis (Fin r) K F) (θ : M) (x : Fin (r + 1) → K) : K :=
  Algebra.norm K (towerLinearComb v θ x)

/-- Element `α(x₀, x) = x₀ + ∑_{u=0}^{m-1} x_u ω_{u+1} ∈ M` parametrized by a `K`-shift `x₀ ∈ K`
and the `m` non-constant coordinates `x : Fin m → K` with respect to a `K`-basis
`ω : Fin (m + 1) → M` satisfying `ω 0 = 1`. -/
noncomputable def basisShiftedElem
    {K M : Type*} [Field K] [Field M] [Algebra K M] {m : ℕ}
    (ω : Module.Basis (Fin (m + 1)) K M) (x₀ : K) (x : Fin m → K) : M :=
  algebraMap K M x₀ + ∑ u : Fin m, algebraMap K M (x u) * ω u.succ

/-- A `K`-basis `ω : Fin (m + 1) → M` is an `S`-integral order basis if `ω 0 = 1` and all
multiplication structure constants `ω.repr (ω i * ω k) r` are `S`-integral, so that the free
`𝓞_{K, S}`-lattice `Λ_{S, ω} = ⨁_{r=0}^m 𝓞_{K, S} ω_r` forms an `𝓞_{K, S}`-subalgebra (`S`-order)
of `M`. -/
def IsSIntegralOrderBasis
    {K M : Type*} [Field K] [NumberField K] [Field M] [Algebra K M] {m : ℕ}
    (S : Finset (FinitePlace K)) (ω : Module.Basis (Fin (m + 1)) K M) : Prop :=
  ω 0 = 1 ∧ ∀ i k r : Fin (m + 1), IsSIntegral S (ω.repr (ω i * ω k) r)

/-- An element `α ∈ M` is a monogenic `𝓞_{K, S}`-algebra generator of the `S`-order
`Λ_{S, ω} = ⨁_{r=0}^m 𝓞_{K, S} ω_r` (`𝓞_{K, S}[α] = Λ_{S, ω}`) if `α ∈ Λ_{S, ω}` and every basis
element `ω r` is the evaluation at `α` of a polynomial `P ∈ K[X]` with `S`-integral coefficients. -/
def GeneratesSIntegralOrder
    {K M : Type*} [Field K] [NumberField K] [Field M] [Algebra K M] {m : ℕ}
    (S : Finset (FinitePlace K)) (ω : Module.Basis (Fin (m + 1)) K M) (α : M) : Prop :=
  (∀ r : Fin (m + 1), IsSIntegral S (ω.repr α r)) ∧
    ∀ r : Fin (m + 1),
      ∃ P : K[X], (∀ d : ℕ, IsSIntegral S (P.coeff d)) ∧ Polynomial.aeval α P = ω r

end TruthMines.DecomposableFormSubexponential

namespace TruthMines.Results.DecomposableFormSubexponential.Claim

open scoped Classical Polynomial
open NumberField
open TruthMines.Core
open TruthMines.Core.NumberTheory
open TruthMines.DecomposableFormSubexponential

/-- **Sub-Exponential Affine Height Bound for `m`-Variable `(𝒢, ℋ)`-Connected Decomposable Forms**:
For every algebraic number field `K`, splitting extension `L / K`, and `m`-variable decomposable
form `F ∈ K[X₁, …, Xₘ]` admitting a `(𝒢, ℋ)`-connected rank-`m` linear factorization over `L`
with bridge set `ℬ`, there exist `C₀, C₁ > 0` (independent of `S`, `δ`, and `x`) such that every
`S`-integral solution `x ∈ 𝓞_{K, S}ᵐ` to `F(x) = δ` (`δ ≠ 0`, `b(x) ≠ 0` on `ℬ`) satisfies
`max_u h_K(x_u) ≤ C₀ * (1 + h_K(δ)) * exp(C₁ * subexpPsi (max (siegelLogConductor S + 2 * h_K(δ)) 16))`. -/
def gyoryConnectedDecomposableFormAffineSubexponential : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {m n : ℕ} (F : MvPolynomial (Fin m) K) (c₀ : L)
    (ℒ : Fin n → Fin m → L) (e : Fin n → ℕ) (ℬ : Finset (Fin m → L)),
    IsLinearFactorization L F c₀ ℒ e →
    IsGyoryConnected ℒ ℬ →
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) {δ : K}, δ ≠ 0 →
        ∀ (x : Fin m → K),
          (∀ u : Fin m, IsSIntegral S (x u)) →
          MvPolynomial.eval x F = δ →
          (∀ b ∈ ℬ, evalLinearForm b (fun u => algebraMap K L (x u)) ≠ 0) →
          let W_δ := max (siegelLogConductor S + 2 * absoluteLogHeight δ) 16
          ∀ u : Fin m,
            absoluteLogHeight (x u) ≤
              C₀ * (1 + absoluteLogHeight δ) * Real.exp (C₁ * subexpPsi W_δ)

/-- **Sub-Exponential Projective `S`-Unit Bound for `(𝒢, ℋ)`-Connected Decomposable Forms**:
For every algebraic number field `K`, splitting extension `L / K`, and `m`-variable decomposable
form `F ∈ K[X₁, …, Xₘ]` admitting a `(𝒢, ℋ)`-connected rank-`m` linear factorization over `L`,
every `S`-integral tuple `x ∈ 𝓞_{K, S}ᵐ` with `F(x) ∈ 𝓞_{K, S}ˣ` and `b(x) ≠ 0` on `ℬ` has
normalized projective height bounded sub-exponentially in `siegelLogConductor S` alone. -/
def gyoryConnectedDecomposableFormProjectiveSUnitSubexponential : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {m n : ℕ} (F : MvPolynomial (Fin m) K) (c₀ : L)
    (ℒ : Fin n → Fin m → L) (e : Fin n → ℕ) (ℬ : Finset (Fin m → L)),
    IsLinearFactorization L F c₀ ℒ e →
    IsGyoryConnected ℒ ℬ →
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) (x : Fin m → K),
        (∀ u : Fin m, IsSIntegral S (x u)) →
        IsSUnit S (MvPolynomial.eval x F) →
        (∀ b ∈ ℬ, evalLinearForm b (fun u => algebraMap K L (x u)) ≠ 0) →
        let W₀ := max (siegelLogConductor S) 16
        Height.logHeight x / (Module.finrank ℚ K : ℝ) ≤
          C₀ * Real.exp (C₁ * subexpPsi W₀)

/-- **Sub-Exponential Height Bound for Multi-Component Tower Norm-Form Equations**:
For every tower of algebraic number fields `K ⊆ F ⊆ M` with `[F : K] = r ≥ 1`, `[M : F] ≥ 3`,
`K`-basis `v : Module.Basis (Fin r) K F`, and primitive generator `θ ∈ M` (`F(θ) = M`), all
`S`-integral solutions `x : Fin (r + 1) → K` to `N_{M/K}(∑_{u < r} x_u v_u + x_r θ) = δ ≠ 0` with
`x (Fin.last r) ≠ 0` satisfy a sub-exponential height bound in
`siegelLogConductor S + 2 * h_K(δ)`. -/
def multiComponentTowerNormFormSubexponential : Prop :=
  ∀ (K F M : Type) [Field K] [NumberField K] [Field F] [NumberField F]
    [Field M] [NumberField M] [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M]
    {r : ℕ}, 1 ≤ r → 3 ≤ Module.finrank F M →
    ∀ (v : Module.Basis (Fin r) K F) {θ : M},
      IntermediateField.adjoin F ({θ} : Set M) = ⊤ →
      ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
        ∀ (S : Finset (FinitePlace K)) {δ : K}, δ ≠ 0 →
          ∀ (x : Fin (r + 1) → K),
            (∀ w : Fin (r + 1), IsSIntegral S (x w)) →
            towerNormForm v θ x = δ →
            x (Fin.last r) ≠ 0 →
            let W_δ := max (siegelLogConductor S + 2 * absoluteLogHeight δ) 16
            ∀ w : Fin (r + 1),
              absoluteLogHeight (x w) ≤
                C₀ * (1 + absoluteLogHeight δ) * Real.exp (C₁ * subexpPsi W_δ)

/-- **Sub-Exponential Projective Bound for Monogenic `S`-Order Generators**:
For every extension of algebraic number fields `M / K` of degree `m + 1 ≥ 3` (`2 ≤ m`) and every
`K`-basis `ω : Module.Basis (Fin (m + 1)) K M` with `ω 0 = 1`, there exist `C₀, C₁ > 0` such that
whenever `ω` is an `S`-integral order basis (`IsSIntegralOrderBasis S ω`) and
`α = basisShiftedElem ω x₀ x` generates the associated `S`-order `Λ_{S, ω} = ⨁_r 𝓞_{K, S} ω_r`
over `𝓞_{K, S}` (`GeneratesSIntegralOrder S ω α`), the normalized projective height of `x` is
bounded sub-exponentially in `siegelLogConductor S` alone. -/
def monogenicSOrderDiscriminantProjectiveSubexponential : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    {m : ℕ}, 2 ≤ m →
    ∀ (ω : Module.Basis (Fin (m + 1)) K M), ω 0 = 1 →
      ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
        ∀ (S : Finset (FinitePlace K)) (x₀ : K) (x : Fin m → K),
          IsSIntegralOrderBasis S ω →
          GeneratesSIntegralOrder S ω (basisShiftedElem ω x₀ x) →
          let W₀ := max (siegelLogConductor S) 16
          Height.logHeight x / (Module.finrank ℚ K : ℝ) ≤
            C₀ * Real.exp (C₁ * subexpPsi W₀)

end TruthMines.Results.DecomposableFormSubexponential.Claim
