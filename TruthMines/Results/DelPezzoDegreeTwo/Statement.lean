module

public import TruthMines.Core.NumberTheory.SurfaceSieve.ProjectiveTangent
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Statements for Rational Points on Smooth del Pezzo Surfaces of Degree Two

States the four headline theorems for smooth degree-`2` del Pezzo surfaces
`y² = F(x₀, x₁, x₂) ⊂ ℙ(1, 1, 1, 2)` over `ℚ` and the Fermat double plane
`x₀⁴ + x₁⁴ + x₂⁴ = y²`:

1. `Claim.manin_degree_two_upper`: unconditional Manin upper exponent `O_{F, ε}(B^{1 + ε})`
   off the `ℚ`-rational `(-1)`-curves for every smooth degree-`2` del Pezzo surface over `ℚ`.
2. `Claim.fermatQuartic_offExceptional`: the Fermat double plane `x₀⁴ + x₁⁴ + x₂⁴ = y²`
   has no `ℚ`-rational `(-1)`-curves.
3. `Claim.fermat_double_plane_upper`: zero-excluded-subset Manin upper bound `O_ε(B^{1 + ε})`
   for weighted-projectively distinct rational points on `x₀⁴ + x₁⁴ + x₂⁴ = y²`.
4. `Claim.card_sum_three_fourth_powers_eq_square_le`: optimal upper exponent `1 + ε` for all
   unrestricted integer solutions `(x₀, x₁, x₂, y) ∈ ℤ⁴` to `x₀⁴ + x₁⁴ + x₂⁴ = y²` with
   `max(|x₀|, |x₁|, |x₂|) ≤ B`.
-/

@[expose] public section

open Real Finset MvPolynomial TruthMines.Core.NumberTheory.SurfaceSieve
open scoped Classical
noncomputable section

namespace TruthMines.Results.DelPezzoDegreeTwo

abbrev QuarticForm := MvPolynomial (Fin 3) ℤ

/-- Embedding of the three weight-`1` base slots `(0, 1, 3)` into `Fin 4`. -/
def baseIdx : Fin 3 → Fin 4 := ![0, 1, 3]

/-- The three weight-`1` integer coordinates `(x₀, x₁, x₂) = (x 0, x 1, x 3)`. -/
def baseVec (x : Point) : Fin 3 → ℤ := fun i => x (baseIdx i)

/-- Evaluation of an integer polynomial in `3` variables over any commutative ring `R`. -/
def qValue {R : Type} [CommRing R] (G : QuarticForm) (u : Fin 3 → R) : R :=
  eval u (MvPolynomial.map (Int.castRingHom R) G)

/-- Membership on the degree-`2` del Pezzo double plane `y² = F(x₀, x₁, x₂)`. -/
def OnDP2 (F : QuarticForm) (x : Point) : Prop :=
  (x 2) ^ 2 = eval (baseVec x) F

/-- Anticanonical base height bound `max(|x₀|, |x₁|, |x₂|) ≤ B`. -/
def BaseSmall (B : ℕ) (x : Point) : Prop :=
  ∀ i : Fin 3, (x (baseIdx i)).natAbs ≤ B

/-- Pairwise distinctness in weighted projective space `ℙ(1, 1, 1, 2)(ℚ)` under the
`𝔾ₘ`-scaling `(x₀, x₁, x₂, y) ↦ (c x₀, c x₁, c x₂, c² y)` (`c ∈ ℚˣ`). -/
def WeightedSeparated (s : Finset Point) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s,
    (∃ c : ℚ, c ≠ 0 ∧ (∀ i : Fin 3, (x (baseIdx i) : ℚ) = c * y (baseIdx i)) ∧
      (x 2 : ℚ) = c ^ 2 * y 2) → x = y

/-- Non-singularity of the projective branch quartic `{F = 0} ⊂ ℙ²` over `ℚ̄`
(equivalently, smoothness of the degree-`2` del Pezzo surface `y² = F(x₀, x₁, x₂)`
in `ℙ(1, 1, 1, 2)`). -/
def SmoothQuartic (F : QuarticForm) : Prop :=
  ∀ u : Fin 3 → AlgebraicClosure ℚ,
    (∀ j : Fin 3, qValue (pderiv j F) u = 0) → u = 0

/-- Exclusion of `ℚ`-rational exceptional `(-1)`-curves: along every non-radial
`ℚ`-rational line in `ℙ²` passing through `π(x) = [x₀ : x₁ : x₂]`, the restriction of `F`
is not the square of a polynomial in `ℚ[t]`. -/
def OffExceptional (F : QuarticForm) (x : Point) : Prop :=
  ∀ v : Fin 3 → ℚ,
    (∃ Q : Polynomial ℚ,
      ∀ t : ℚ, qValue F (fun i => (x (baseIdx i) : ℚ) + t * v i) = (Q.eval t) ^ 2) →
    ∃ c : ℚ, ∀ i : Fin 3, v i = c * x (baseIdx i)

/-- The Fermat quartic form `X₀⁴ + X₁⁴ + X₂⁴ ∈ ℤ[X₀, X₁, X₂]`. -/
def fermatQuartic : QuarticForm :=
  X 0 ^ 4 + X 1 ^ 4 + X 2 ^ 4

/-- **Manin's Conjecture (upper exponent) for every smooth del Pezzo surface of degree `2`
over `ℚ`**. -/
def Claim.manin_degree_two_upper : Prop :=
  ∀ {F : QuarticForm}, F.IsHomogeneous 4 → SmoothQuartic F → ∀ {ε : ℝ}, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset Point, WeightedSeparated s →
      (∀ x ∈ s, x ≠ 0 ∧ BaseSmall B x ∧ OnDP2 F x ∧ OffExceptional F x) →
        (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε)

/-- The smooth degree-`2` del Pezzo surface `x₀⁴ + x₁⁴ + x₂⁴ = y²` contains no `ℚ`-rational
exceptional `(-1)`-curves. -/
def Claim.fermatQuartic_offExceptional : Prop :=
  ∀ {x : Point}, x ≠ 0 → OnDP2 fermatQuartic x → OffExceptional fermatQuartic x

/-- **Unconditional zero-excluded-subset Manin upper bound on `x₀⁴ + x₁⁴ + x₂⁴ = y²`**. -/
def Claim.fermat_double_plane_upper : Prop :=
  ∀ {ε : ℝ}, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset Point, WeightedSeparated s →
      (∀ x ∈ s, x ≠ 0 ∧ BaseSmall B x ∧ OnDP2 fermatQuartic x) →
        (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε)

/-- **Optimal upper exponent `1 + ε` for all integer solutions to `x₀⁴ + x₁⁴ + x₂⁴ = y²`**. -/
def Claim.card_sum_three_fourth_powers_eq_square_le : Prop :=
  ∀ {ε : ℝ}, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset Point,
      (∀ x ∈ s, OnDP2 fermatQuartic x ∧ BaseSmall B x) →
        (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε)

end TruthMines.Results.DelPezzoDegreeTwo
