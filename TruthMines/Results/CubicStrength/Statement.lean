module

public import TruthMines.Core.FieldTheory.InseparableGeneration
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Statements for Cubic Strength Under Scalar Extension

Declares homogeneous cubic strength (`Splits`, `strength`), geometric strength over the
algebraic closure (`geometric`), field stability (`Stable`), and the three main results
(`Claim.bounds`, `Claim.classification`, `Claim.counterexample`).
-/

@[expose] public section

open Finset MvPolynomial
open TruthMines.Core.FieldTheory.InseparableGeneration

namespace TruthMines.Results.CubicStrength

noncomputable section

/-- A sum of r products of a linear and a quadratic form, allowing zero terms. -/
def Splits {ι K : Type} [Field K] (P : MvPolynomial ι K) (r : ℕ) : Prop :=
  ∃ L Q : Fin r → MvPolynomial ι K,
    (∀ i, (L i).IsHomogeneous 1 ∧ (Q i).IsHomogeneous 2) ∧ P = ∑ i, L i * Q i

/-- Used on homogeneous cubics. -/
def strength {ι K : Type} [Field K] (P : MvPolynomial ι K) : ℕ := sInf {r | Splits P r}

/-- Strength after extension to the algebraic closure, by mapping coefficients. -/
def geometric {K : Type} [Field K] {ι : Type} (P : MvPolynomial ι K) : ℕ :=
  strength (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) P)

/-- A single field-dependent linear comparison for homogeneous cubic forms. -/
def Stable (K : Type) [Field K] : Prop :=
  ∃ C : ℕ, ∀ (ι : Type) [Fintype ι] (P : MvPolynomial ι K),
    P.IsHomogeneous 3 → strength P ≤ C * geometric P

/-- Quantitative lower/upper separation for cubic strength over fields not finitely
generated over their p-th powers. -/
def Claim.bounds : Prop :=
  ∀ {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p],
    3 < p → (¬ ∃ b : List K, Generates p b) → ∀ (m : ℕ),
      ∃ P : MvPolynomial (Fin (p ^ (3 * m))) K, P.IsHomogeneous 3 ∧
        p ^ (3 * m) ≤ 2 * strength P ∧ geometric P * 32 ^ m ≤ p ^ (3 * m) * 27 ^ m

/-- Stability in each fixed field is equivalent to finite generation over the subfield
of p-th powers. -/
def Claim.classification : Prop :=
  ∀ {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p],
    3 < p → (Stable K ↔ ∃ b : List K, Generates p b)

/-- Counterexamples over the same field for every proposed constant, including arbitrary
low-degree generators of degree at most two. -/
def Claim.counterexample : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 < p → ∀ (C : ℕ),
    ∃ (N : ℕ) (P : MvPolynomial (Fin N) (RationalField p)), P.IsHomogeneous 3 ∧
      C * geometric P < strength P ∧
      ∀ (r : ℕ), r ≤ C * geometric P →
        ∀ G : Fin r → MvPolynomial (Fin N) (RationalField p),
          (∀ i, (G i).totalDegree ≤ 2) → P ∉ Algebra.adjoin (RationalField p) (Set.range G)

end

end TruthMines.Results.CubicStrength
