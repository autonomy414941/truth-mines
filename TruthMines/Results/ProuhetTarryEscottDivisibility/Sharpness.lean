module

public import TruthMines.Results.ProuhetTarryEscottDivisibility.Ternary
public import Mathlib.Data.Fin.VecNotation

/-!
# Exact universal exponent of three at size ten

The lower bound applies to all integer lists. For the upper bound we check
the first of the two size-ten solutions of Borwein, Lisoněk and Percival,
Computational investigations of the Prouhet–Tarry–Escott problem (2003).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ProuhetTarryEscottDivisibility

private def leftList : Fin 10 → ℤ :=
  ![71, -71, 131, -131, 308, -308, 180, -180, 307, -307]

private def rightList : Fin 10 → ℤ :=
  ![99, -99, 100, -100, 301, -301, 188, -188, 313, -313]

/-- The size-ten witness attains the universal lower bound. -/
theorem size_10_witness_proof :
    ∃ a b : Fin 10 → ℤ, Moments a b ∧ ¬ (3 : ℤ)^7 ∣ constant a b := by
  refine ⟨leftList, rightList, ?_, ?_⟩
  · intro j hj hk
    interval_cases j <;> decide +kernel
  · decide +kernel

/-- A power of three divides every size-ten constant exactly when its
exponent is at most six. -/
theorem size_10_pow3_dvd_iff_proof (e : ℕ) :
    (∀ a b : Fin 10 → ℤ, Moments a b → (3 : ℤ)^e ∣ constant a b) ↔ e ≤ 6 := by
  constructor
  · intro hall
    obtain ⟨a, b, hm, hw⟩ := size_10_witness_proof
    exact le_of_not_gt fun he => hw ((pow_dvd_pow _ he).trans (hall a b hm))
  · intro he a b hm
    exact (pow_dvd_pow _ he).trans
      ((show (3 : ℤ)^6 ∣ 9 * ↑(Nat.factorial 9) by decide +kernel).trans
        (hm.mul_9_factorial_dvd (by decide)))

end TruthMines.Results.ProuhetTarryEscottDivisibility
