module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Statements for Reciprocal Gamma Turánians and Sharp Log-Concavity

Definitions and bundled classification claim settling the positive-parameter (`a > 0`) regime of
Kalmykov–Karp (`arXiv:1206.4814`, 2012, Conjecture 1) together with Liu's `d < 1` refutation.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.Results.ReciprocalGammaLogConcavity

/-- Admissible weight sequence: nonzero, nonnegative, interval positive support, and log-concave. -/
structure IsAdmissibleSeq (h : ℕ → ℝ) : Prop where
  nonneg : ∀ k : ℕ, 0 ≤ h k
  exists_pos : ∃ k : ℕ, 0 < h k
  support_interval : ∀ {i j k : ℕ}, i ≤ j → j ≤ k → 0 < h i → 0 < h k → 0 < h j
  log_concave : ∀ k : ℕ, h k * h (k + 2) ≤ h (k + 1) ^ 2

/-- Constant unit-weight sequence `h_k = 1`. -/
def unitSeq : ℕ → ℝ := fun _ ↦ 1

/-- Exact reciprocal-gamma power series `F_u(x) = ∑' k : ℕ, h k * x ^ k / Real.Gamma (k + u)`. -/
noncomputable def reciprocalGammaSeries (h : ℕ → ℝ) (u x : ℝ) : ℝ :=
  ∑' k : ℕ, h k * x ^ k / Real.Gamma ((k : ℝ) + u)

/-- Exact reciprocal-gamma Turánian `D_h(x) = F_{a+α}(x) F_{a+β}(x) - F_a(x) F_{a+α+β}(x)`. -/
noncomputable def turanian (a α β : ℝ) (h : ℕ → ℝ) (x : ℝ) : ℝ :=
  reciprocalGammaSeries h (a + α) x * reciprocalGammaSeries h (a + β) x -
    reciprocalGammaSeries h a x * reciprocalGammaSeries h (a + α + β) x

/-- Exact degree-`m` coefficient `[x^m] D_h` of the Cauchy product defining `turanian a α β h`. -/
noncomputable def turanCoeff (a α β : ℝ) (h : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1),
    h k * h (m - k) *
      ((Real.Gamma ((k : ℝ) + (a + α)) * Real.Gamma (((m - k : ℕ) : ℝ) + (a + β)))⁻¹ -
       (Real.Gamma ((k : ℝ) + a) * Real.Gamma (((m - k : ℕ) : ℝ) + (a + α + β)))⁻¹)

/-- Exact single sign change (zeros omitted) of a real sequence from strictly positive to strictly
negative: there is a pivot `m₀ ≥ 1` with `c m > 0` for all `m < m₀`, `c m₀ ≤ 0`, and `c m < 0` for
all `m > m₀`. -/
def HasSinglePosToNegSignChange (c : ℕ → ℝ) : Prop :=
  ∃ m₀ : ℕ, 0 < m₀ ∧ (∀ m < m₀, 0 < c m) ∧ c m₀ ≤ 0 ∧ (∀ m > m₀, c m < 0)

/-- Complete bundled statement of the sharp positive-parameter (`a > 0`) classification of
reciprocal gamma Turánians and sharp log-concavity half-line `u₀ ≥ 1`. -/
def Claim.reciprocalGammaTuranianClassification_proved : Prop :=
  (∀ (a α β : ℝ), 0 < a → 0 < α → 0 < β →
    ∀ (h : ℕ → ℝ), IsAdmissibleSeq h → ∀ (x : ℝ),
      HasSum (fun m : ℕ ↦ turanCoeff a α β h m * x ^ m) (turanian a α β h x)) ∧
  (∀ (a α β : ℝ), 0 < a → 0 < α → 0 < β →
    (1 ≤ a + α + β ↔
      ∀ h : ℕ → ℝ, IsAdmissibleSeq h → ∀ m : ℕ, 0 ≤ turanCoeff a α β h m) ∧
    ((∀ h : ℕ → ℝ, IsAdmissibleSeq h → ∀ m : ℕ, 0 ≤ turanCoeff a α β h m) ↔
      ∀ h : ℕ → ℝ, IsAdmissibleSeq h → ∀ x : ℝ, 0 ≤ x → 0 ≤ turanian a α β h x)) ∧
  (∀ (a α β : ℝ), 0 < a → 0 < α → 0 < β → 1 ≤ a + α + β →
    ∀ (h : ℕ → ℝ), IsAdmissibleSeq h →
      (∀ m : ℕ, 0 < turanCoeff a α β h m ↔ ∃ k ≤ m, 0 < h k * h (m - k)) ∧
      (∀ m : ℕ, (¬ ∃ k ≤ m, 0 < h k * h (m - k)) → turanCoeff a α β h m = 0) ∧
      (∀ x : ℝ, 0 < x → 0 < turanian a α β h x)) ∧
  (∀ (a α β : ℝ), 0 < a → 0 < α → 0 < β → a + α + β < 1 →
    HasSinglePosToNegSignChange (turanCoeff a α β unitSeq) ∧
    (∃! x₀ : ℝ, 0 < x₀ ∧ turanian a α β unitSeq x₀ = 0) ∧
    (∀ x₀ : ℝ, 0 < x₀ → turanian a α β unitSeq x₀ = 0 →
      deriv (turanian a α β unitSeq) x₀ < 0)) ∧
  (∀ (u₀ : ℝ), 0 < u₀ →
    (1 ≤ u₀ ↔
      ∀ h : ℕ → ℝ, IsAdmissibleSeq h → ∀ x : ℝ, 0 < x →
        ConcaveOn ℝ (Set.Ici u₀) (fun u ↦ Real.log (reciprocalGammaSeries h u x))) ∧
    (1 ≤ u₀ ↔
      ∀ h : ℕ → ℝ, IsAdmissibleSeq h → ∀ x : ℝ, 0 < x →
        StrictConcaveOn ℝ (Set.Ici u₀) (fun u ↦ Real.log (reciprocalGammaSeries h u x)))) ∧
  (∀ (u₀ : ℝ), 1 ≤ u₀ →
    ∀ (h : ℕ → ℝ), IsAdmissibleSeq h → ∀ (x : ℝ), 0 ≤ x →
      ∀ (u₁ u₂ t : ℝ), u₀ ≤ u₁ → u₀ ≤ u₂ → 0 ≤ t → t ≤ 1 →
        reciprocalGammaSeries h u₁ x ^ (1 - t) * reciprocalGammaSeries h u₂ x ^ t ≤
          reciprocalGammaSeries h ((1 - t) * u₁ + t * u₂) x)

end TruthMines.Results.ReciprocalGammaLogConcavity
