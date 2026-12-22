/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.OperatorTheory.ManyBody.Kitaev.Interpolation

/-!
# Positive five-local terms along the unary-clock interpolation

The terms are the positive, scaled families of the two endpoints. Keeping
the two labels for a common penalty makes the locality proof independent of
coalescing duplicate summands.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Core.OperatorTheory.ManyBody.Kitaev

noncomputable section

variable {T n : ℕ}

/-- Indices of the initial endpoint's clock, input, and clock-initialization terms. -/
abbrev InitialTermIndex (T n : ℕ) := Fin (T - 1) ⊕ (Fin n ⊕ Unit)

/-- Indices for the two families of scaled endpoint terms. -/
abbrev InterpolationTermIndex (T n : ℕ) := InitialTermIndex T n ⊕ TermIndex T n

/-- The actual local terms of the initial endpoint. -/
def initialTerm (hT : 0 < T) (n : ℕ) : InitialTermIndex T n → Op (Basis T n)
  | .inl j => clockPenalty n j
  | .inr (.inl j) => inputPenalty hT j
  | .inr (.inr _) => clockInitialization hT n

/-- An initial term scaled by 1 - s or a final term scaled by s. -/
def interpolationTerm (hT : 0 < T) (G : Circuit T n) (s : ℝ) :
    InterpolationTermIndex T n → Op (Basis T n)
  | .inl q => ((1 - s : ℝ) : ℂ) • initialTerm hT n q
  | .inr q => (s : ℂ) • endpointTerm hT G q

theorem interpolation_eq_term_sum (hT : 0 < T) (G : Circuit T n) (s : ℝ) :
    interpolation hT G s = ∑ q : InterpolationTermIndex T n, interpolationTerm hT G s q := by
  simp [interpolation, initialHamiltonian_eq_sum, endpointHamiltonian, Fintype.sum_sum_type,
    interpolationTerm, initialTerm, Finset.smul_sum, smul_add, add_assoc]

private theorem scale_local {k : ℕ} {H : Op (Basis T n)} (h : IsLocal k H) (z : ℂ) :
    IsLocal k (z • H) := by
  rcases h with ⟨S, R, Q, hk, rfl⟩
  exact ⟨S, R, z • Q, hk, (inflate_smul (splitPair S R) z Q).symm⟩

private theorem initialTerm_pos_local (hT : 0 < T) (G : Circuit T n) (q : InitialTermIndex T n) :
    (initialTerm hT n q).PosSemidef ∧ IsLocal 5 (initialTerm hT n q) := by
  rcases q with j | j | u
  · exact ⟨endpointTerm_posSemidef hT G (.inl j), endpointTerm_local hT G (.inl j)⟩
  · exact ⟨endpointTerm_posSemidef hT G (.inr (.inl j)), endpointTerm_local hT G (.inr (.inl j))⟩
  · constructor
    · apply Matrix.PosSemidef.diagonal
      intro p
      change (0 : ℂ) ≤ if p.1 ⟨0, hT⟩ = 1 then 1 else 0
      split <;> simp
    · obtain ⟨S, R, Q, hk, he⟩ := clockInitialization_local hT n
      exact ⟨S, R, Q, hk.trans (by decide), he⟩

/-- Every term of the interpolation has genuine five-site tensor support and
is positive semidefinite. -/
theorem interpolationTerm_pos_local (hT : 0 < T) (G : Circuit T n)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (q : InterpolationTermIndex T n) :
    (interpolationTerm hT G s q).PosSemidef ∧ IsLocal 5 (interpolationTerm hT G s q) := by
  rcases q with q | q
  · exact ⟨(initialTerm_pos_local hT G q).1.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hs1)),
      scale_local (initialTerm_pos_local hT G q).2 _⟩
  · exact ⟨(endpointTerm_posSemidef hT G q).smul (Complex.zero_le_real.mpr hs0),
      scale_local (endpointTerm_local hT G q) _⟩

end

end TruthMines.Core.OperatorTheory.ManyBody.Kitaev
