/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.OperatorTheory.ManyBody.Kitaev.EndpointSpectrum

/-!
# Linear interpolation of the physical unary-clock Hamiltonians

The initial Hamiltonian is diagonal, with the same clock and input penalties
as the final Hamiltonian and an additional projector onto the first clock bit
being one. The interpolation has no output-acceptance term.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Core.OperatorTheory.ManyBody.Kitaev

noncomputable section

variable {T n : ℕ}

/-- The number of unary clock and input defects, plus the first clock bit. -/
def initialWeight (hT : 0 < T) (p : Basis T n) : ℝ := by
  classical
  exact (∑ j : Fin (T - 1), if Violation j p.1 then 1 else 0) +
    (∑ j : Fin n, if p.1 ⟨0, hT⟩ = 0 ∧ p.2 j = 1 then 1 else 0) +
    (if p.1 ⟨0, hT⟩ = 1 then 1 else 0)

/-- The all-zero computational word in both registers. -/
def initialWord (T n : ℕ) : Basis T n := (unary 0, zeroWord n)

/-- Penalize a nonzero first clock bit. This term is present only at the
initialized end of the interpolation. -/
def clockInitialization (hT : 0 < T) (n : ℕ) : Op (Basis T n) :=
  Matrix.diagonal fun p => if p.1 ⟨0, hT⟩ = 1 then 1 else 0

/-- The standard initial Hamiltonian, diagonal in the computational basis. -/
def initialHamiltonian (hT : 0 < T) (n : ℕ) : Op (Basis T n) :=
  Matrix.diagonal fun p => (initialWeight hT p : ℂ)

theorem initialHamiltonian_eq_sum (hT : 0 < T) (n : ℕ) :
    initialHamiltonian hT n =
      (∑ j : Fin (T - 1), clockPenalty n j) +
        (∑ j : Fin n, inputPenalty hT j) + clockInitialization hT n := by
  classical
  ext p q
  by_cases h : p = q
  · subst q
    simp only [initialHamiltonian, Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.sum_apply,
      clockPenalty, inputPenalty, endpointBitPenalty, clockInitialization, initialWeight,
      Complex.ofReal_add,
      Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.ofReal_one]
  · simp [initialHamiltonian, h, clockPenalty, inputPenalty, endpointBitPenalty,
      clockInitialization, Matrix.sum_apply]

theorem clockInitialization_local (hT : 0 < T) (n : ℕ) :
    IsLocal 1 (clockInitialization hT n) := by
  classical
  let c : Fin T := ⟨0, hT⟩
  let S : Finset (Fin T) := {c}
  let R : Finset (Fin n) := ∅
  let i : {j // j ∈ S} := ⟨c, by simp [S]⟩
  let w : On S × On R → ℂ := fun p => if p.1 i = 1 then 1 else 0
  refine ⟨S, R, Matrix.diagonal w, by simp [S, R], ?_⟩
  unfold clockInitialization liftPair
  rw [inflate_diagonal]
  congr 1

theorem initialWeight_nonneg (hT : 0 < T) (p : Basis T n) : 0 ≤ initialWeight hT p := by
  classical
  unfold initialWeight
  refine add_nonneg (add_nonneg (sum_nonneg fun _ _ => ?_) (sum_nonneg fun _ _ => ?_)) ?_
  all_goals split <;> norm_num

theorem initialHamiltonian_posSemidef (hT : 0 < T) (n : ℕ) :
    (initialHamiltonian hT n).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro p
  exact Complex.zero_le_real.mpr (initialWeight_nonneg hT p)

/-- The physical linear interpolation from the initial Hamiltonian to the
five-local history-state endpoint. -/
def interpolation (hT : 0 < T) (G : Circuit T n) (s : ℝ) : Op (Basis T n) :=
  ((1 - s : ℝ) : ℂ) • initialHamiltonian hT n + (s : ℂ) • endpointHamiltonian hT G

theorem interpolation_posSemidef (hT : 0 < T) (G : Circuit T n)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : (interpolation hT G s).PosSemidef :=
  ((initialHamiltonian_posSemidef hT n).smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hs1))).add
    ((endpointHamiltonian_posSemidef hT G).smul (Complex.zero_le_real.mpr hs0))

end

end TruthMines.Core.OperatorTheory.ManyBody.Kitaev
