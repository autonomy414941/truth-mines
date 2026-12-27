module

public import TruthMines.Results.SubWeyl.Statement

/-!
# Critical line for the nonparallel real quadratic Hecke family

The two real embeddings send the fundamental unit to numbers of
absolute values u₀ and 1/u₀. The exponent in the character thus gives
phase exp(2πi) on this unit. All nonzero powers are required, even when
their conductor is small. The series is the finite Euler part. Its
archimedean factors have neither a pole nor a zero in the open strip.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.LogHecke

open TruthMines.Results.SubWeyl DiscEight

def IsAngular (ψ : Ideal R →*₀ ℂ) : Prop :=
  (∀ z : R, z ≠ 0 → ψ (Ideal.span {z}) =
    absPower (beta u₀ 1) (x₁ z) * absPower (-beta u₀ 1) (x₂ z)) ∧
  (∀ I : Ideal R, I ≠ ⊥ → ‖ψ I‖ = 1) ∧
  (∃ I J : Ideal R, index I = 7 ∧ index J = 7 ∧
    ∀ n : ℕ, n ≠ 0 → ψ I ^ n ≠ ψ J ^ n)

def Represents (ψ : Ideal R →*₀ ℂ) (j : ℤ) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧ ∀ s : ℂ, 1 < s.re → HasSum (idealTerm ψ j s) (L s)

/-- All strip zeros of every nonzero power, including the first power. -/
def Claim.criticalLine : Prop :=
  ∃ ψ : Ideal R →*₀ ℂ, IsAngular ψ ∧
    ∀ j : ℤ, j ≠ 0 → ∃ L : ℂ → ℂ, Represents ψ j L ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 → L s = 0 → s.re = 1 / 2

end TruthMines.Results.LogHecke
