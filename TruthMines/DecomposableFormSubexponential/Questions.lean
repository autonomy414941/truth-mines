/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.Frontier
import TruthMines.DecomposableFormSubexponential.TowerNormFormsAndMonogenicOrders

/-!
# Named Questions and Frontier for Sub-Exponential Decomposable-Form Bounds

This module registers the settled Diophantine theorems and remaining open frontier questions of
`TruthMines.DecomposableFormSubexponential`: sub-exponential height bounds in the Siegel logarithmic
conductor `siegelLogConductor S` for `m`-variable `(𝒢, ℋ)`-connected decomposable form equations,
multi-component tower norm-form equations, and monogenic `S`-order / relative discriminant-form
equations over arbitrary algebraic number fields `K`, derived by combining Győry's triangle-bridge
reduction to three-term `S`-unit equations with `uniform_number_field_abc_discriminant_polynomial`.

## Settled Questions

* `GyoryConnectedDecomposableFormAffineSubexponential`:
  Sub-exponential height bound in `siegelLogConductor S + 2 * h_K(δ)` for `S`-integral solutions
  `x ∈ 𝓞_{K, S}ᵐ` to `F(x) = δ` (`δ ≠ 0`, `b(x) ≠ 0` on `ℬ`) across all `m`-variable `(𝒢, ℋ)`-connected
  decomposable forms over algebraic number fields `K`, improving the `P_S' / log* P_S'` `S`-aspect
  of Győry (*Publ. Math. Debrecen* 95, 2019 / `arXiv:1901.11289v1`, Theorem 3) when `|S| ≥ 3` has
  comparable prime norms (while placing `2 * h_K(δ)` inside `subexpPsi`).
* `GyoryConnectedDecomposableFormProjectiveSUnitSubexponential`:
  Pure `siegelLogConductor S` sub-exponential projective height bound for `S`-integral solutions to
  `F(x) ∈ 𝓞_{K, S}ˣ` (`b(x) ≠ 0` on `ℬ`), invariant under arbitrary `S`-unit scaling.
* `MultiComponentTowerNormFormSubexponential`:
  Sub-exponential `S`-integral height bound for multi-component (`k = [F : K]`) tower norm-form
  equations `N_{M/K}(x₁ v₁ + ⋯ + xᵣ vᵣ + x_{r+1} θ) = δ` (`[M : F] ≥ 3`, `x_{r+1} ≠ 0`).
* `MonogenicSOrderDiscriminantProjectiveSubexponential`:
  Pure `siegelLogConductor S` sub-exponential projective height bound for monogenic `S`-order
  generators `𝓞_{K, S}[α] = Λ_{S, ω}` (`GeneratesSIntegralOrder S ω α`) relative to an `S`-integral
  order basis `ω` (`IsSIntegralOrderBasis S ω`, `[M : K] = m + 1 ≥ 3`), uniformly across all
  `K`-translations `x₀ ∈ K` and unbounded `S`-unit discriminants.

## Open Next Questions in the Vein

* `EffectiveSubspaceGeneralNormFormSubexponentialConjecture`:
  Effective sub-exponential `S`-integral height bounds for general Schmidt-non-degenerate norm-form
  equations `N_{M/K}(∑_{u=1}^m x_u α_u) = δ` (`V = span_K(α)` containing no proportional copy `z · E`
  of any intermediate field `E` with `[E : K] > 1`), where Schmidt's Subspace Theorem proves
  finiteness of solutions for all `S` and `δ ≠ 0` without triangle-graph connectivity, and no
  effective height bound of any kind is currently known (see Evertse and Győry, *Unit Equations in
  Diophantine Number Theory*, Cambridge University Press, 2015, §7.1 and Chapter 9).
* `LinearLogConductorDecomposableFormConjecture`:
  Strengthening `GyoryConnectedDecomposableFormAffineSubexponential` from sub-exponential
  `exp(C₁ * subexpPsi W_δ)` to linear logarithmic height `C₀ * (1 + r_K(S) + h_K(δ))` (polynomial
  in `Q_S` and `H(δ)`), as predicted by the uniform number-field `abc` conjecture.
-/

set_option autoImplicit false

namespace TruthMines.DecomposableFormSubexponential

open scoped Classical
open NumberField
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential

/-! ## Settled questions -/

/-- **Sub-Exponential Affine Height Bound for `m`-Variable `(𝒢, ℋ)`-Connected Decomposable Forms**:
For every algebraic number field `K`, splitting extension `L / K`, and `m`-variable decomposable
form `F ∈ K[X₁, …, Xₘ]` admitting a `(𝒢, ℋ)`-connected rank-`m` linear factorization over `L`
with bridge set `ℬ`, there exist `C₀, C₁ > 0` (independent of `S`, `δ`, and `x`) such that every
`S`-integral solution `x ∈ 𝓞_{K, S}ᵐ` to `F(x) = δ` (`δ ≠ 0`, `b(x) ≠ 0` on `ℬ`) satisfies
`max_u h_K(x_u) ≤ C₀ * (1 + h_K(δ)) * exp(C₁ * subexpPsi (max (siegelLogConductor S + 2 * h_K(δ)) 16))`. -/
@[open_question, search_keys "decomposable form equation" "Gyory 2019" "subexponential" "triangle graph" "S-integral" "number field"]
def GyoryConnectedDecomposableFormAffineSubexponential : Prop :=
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

/-- Proof of `GyoryConnectedDecomposableFormAffineSubexponential` from
`decomposable_form_affine_subexponential`. -/
theorem gyoryConnectedDecomposableFormAffineSubexponential_proved :
    GyoryConnectedDecomposableFormAffineSubexponential :=
  fun _ _ _ _ _ _ _ {_ _} F c₀ ℒ e ℬ hfac hgyory =>
    decomposable_form_affine_subexponential F c₀ ℒ e ℬ hfac hgyory

/-- **Sub-Exponential Projective `S`-Unit Bound for `(𝒢, ℋ)`-Connected Decomposable Forms**:
For every algebraic number field `K`, splitting extension `L / K`, and `m`-variable decomposable
form `F ∈ K[X₁, …, Xₘ]` admitting a `(𝒢, ℋ)`-connected rank-`m` linear factorization over `L`,
every `S`-integral tuple `x ∈ 𝓞_{K, S}ᵐ` with `F(x) ∈ 𝓞_{K, S}ˣ` and `b(x) ≠ 0` on `ℬ` has
normalized projective height bounded sub-exponentially in `siegelLogConductor S` alone. -/
@[open_question, search_keys "projective S-unit decomposable form" "Evertse Gyory 2015" "subexponential" "number field"]
def GyoryConnectedDecomposableFormProjectiveSUnitSubexponential : Prop :=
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

/-- Proof of `GyoryConnectedDecomposableFormProjectiveSUnitSubexponential` from
`decomposable_form_projective_sunit_subexponential`. -/
theorem gyoryConnectedDecomposableFormProjectiveSUnitSubexponential_proved :
    GyoryConnectedDecomposableFormProjectiveSUnitSubexponential :=
  fun _ _ _ _ _ _ _ {_ _} F c₀ ℒ e ℬ hfac hgyory =>
    decomposable_form_projective_sunit_subexponential F c₀ ℒ e ℬ hfac hgyory

/-- **Sub-Exponential Height Bound for Multi-Component Tower Norm-Form Equations**:
For every tower of algebraic number fields `K ⊆ F ⊆ M` with `[F : K] = r ≥ 1`, `[M : F] ≥ 3`,
`K`-basis `v : Module.Basis (Fin r) K F`, and primitive generator `θ ∈ M` (`F(θ) = M`), all
`S`-integral solutions `x : Fin (r + 1) → K` to `N_{M/K}(∑_{u < r} x_u v_u + x_r θ) = δ ≠ 0` with
`x (Fin.last r) ≠ 0` satisfy a sub-exponential height bound in
`siegelLogConductor S + 2 * h_K(δ)`. -/
@[open_question, search_keys "norm form equation" "Bugeaud Gyory 1996" "Gyory 2019" "field tower" "subexponential"]
def MultiComponentTowerNormFormSubexponential : Prop :=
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

/-- Proof of `MultiComponentTowerNormFormSubexponential` from
`tower_norm_form_affine_subexponential`. -/
theorem multiComponentTowerNormFormSubexponential_proved :
    MultiComponentTowerNormFormSubexponential :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ {_} hr hd v {_} hθ =>
    tower_norm_form_affine_subexponential hr hd v hθ

/-- **Sub-Exponential Projective Bound for Monogenic `S`-Order Generators**:
For every extension of algebraic number fields `M / K` of degree `m + 1 ≥ 3` (`2 ≤ m`) and every
`K`-basis `ω : Module.Basis (Fin (m + 1)) K M` with `ω 0 = 1`, there exist `C₀, C₁ > 0` such that
whenever `ω` is an `S`-integral order basis (`IsSIntegralOrderBasis S ω`) and
`α = basisShiftedElem ω x₀ x` generates the associated `S`-order `Λ_{S, ω} = ⨁_r 𝓞_{K, S} ω_r`
over `𝓞_{K, S}` (`GeneratesSIntegralOrder S ω α`), the normalized projective height of `x` is
bounded sub-exponentially in `siegelLogConductor S` alone. -/
@[open_question, search_keys "monogenic S-order" "discriminant form equation" "index form" "Evertse Gyory 2017" "subexponential"]
def MonogenicSOrderDiscriminantProjectiveSubexponential : Prop :=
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

/-- Proof of `MonogenicSOrderDiscriminantProjectiveSubexponential` from
`monogenic_sOrder_generator_projective_subexponential`. -/
theorem monogenicSOrderDiscriminantProjectiveSubexponential_proved :
    MonogenicSOrderDiscriminantProjectiveSubexponential :=
  fun _ _ _ _ _ _ _ {_} hm ω hω0 =>
    monogenic_sOrder_generator_projective_subexponential hm ω hω0

/-! ## Open next questions -/

/-- **Effective Sub-Exponential Bound for General Schmidt-Non-Degenerate Norm-Form Equations**:
By Schmidt's Norm-Form Theorem (*Ann. of Math.* 96, 1972) and Evertse–Győry (*Unit Equations in
Diophantine Number Theory*, CUP 2015, Theorem 7.1.1), whenever `α₁, …, αₘ ∈ M` are `K`-linearly
independent (`2 ≤ m`) and their `K`-span `V = span_K(α)` contains no nonzero proportional copy
`z · E` of any intermediate field `E` of `M / K` with `[E : K] > 1`, the norm-form equation
`N_{M/K}(∑_{u=1}^m x_u α_u) = δ` has only finitely many `S`-integral solutions `x ∈ 𝓞_{K, S}ᵐ`
for every number field `K`, every finite set of places `S`, and every `δ ∈ K \ {0}`. When the
linear factors of `N_{M/K}` do not form a `(𝒢, ℋ)`-connected triangle-bridge system, no effective
height bound of any form is currently known (see Evertse and Győry, *Unit Equations in Diophantine
Number Theory*, CUP 2015, §7.1 and Chapter 9). This conjecture asks whether a sub-exponential
height bound in `siegelLogConductor S + 2 * h_K(δ)` holds across all Schmidt-non-degenerate norm
forms. -/
@[open_question, search_keys "Schmidt norm form theorem" "effective Subspace Theorem" "non-degenerate norm form" "subexponential"]
def EffectiveSubspaceGeneralNormFormSubexponentialConjecture : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    {m : ℕ}, 2 ≤ m →
    ∀ (α : Fin m → M),
      LinearIndependent K α →
      (∀ (E : IntermediateField K M), 1 < Module.finrank K E →
        ∀ z : M, z ≠ 0 →
          ¬ (∀ y : E, z * (y : M) ∈ Submodule.span K (Set.range α))) →
      ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
        ∀ (S : Finset (FinitePlace K)) {δ : K}, δ ≠ 0 →
          ∀ (x : Fin m → K),
            (∀ u : Fin m, IsSIntegral S (x u)) →
            Algebra.norm K (∑ u : Fin m, algebraMap K M (x u) * α u) = δ →
            let W_δ := max (siegelLogConductor S + 2 * absoluteLogHeight δ) 16
            ∀ u : Fin m,
              absoluteLogHeight (x u) ≤
                C₀ * (1 + absoluteLogHeight δ) * Real.exp (C₁ * subexpPsi W_δ)

/-- **Linear Logarithmic Conductor Bound for `(𝒢, ℋ)`-Connected Decomposable Forms**:
Strengthening `GyoryConnectedDecomposableFormAffineSubexponential` from sub-exponential growth
`exp(C₁ * subexpPsi W_δ)` to linear dependence `C₀ * (1 + siegelLogConductor S + h_K(δ))` on the
Siegel logarithmic conductor and right-hand height (equivalent to polynomial dependence on `Q_S`
and `H(δ)`), as implied by the uniform number-field `abc` conjecture. -/
@[open_question, search_keys "polynomial decomposable form bound" "abc conjecture" "Siegel conductor" "Gyory"]
def LinearLogConductorDecomposableFormConjecture : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {m n : ℕ} (F : MvPolynomial (Fin m) K) (c₀ : L)
    (ℒ : Fin n → Fin m → L) (e : Fin n → ℕ) (ℬ : Finset (Fin m → L)),
    IsLinearFactorization L F c₀ ℒ e →
    IsGyoryConnected ℒ ℬ →
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (S : Finset (FinitePlace K)) {δ : K}, δ ≠ 0 →
        ∀ (x : Fin m → K),
          (∀ u : Fin m, IsSIntegral S (x u)) →
          MvPolynomial.eval x F = δ →
          (∀ b ∈ ℬ, evalLinearForm b (fun u => algebraMap K L (x u)) ≠ 0) →
          ∀ u : Fin m,
            absoluteLogHeight (x u) ≤
              C₀ * (1 + siegelLogConductor S + absoluteLogHeight δ)

end TruthMines.DecomposableFormSubexponential
