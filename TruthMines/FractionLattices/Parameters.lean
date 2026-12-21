module

public import TruthMines.FractionLattices.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.FractionLattices
open Matrix

namespace Bohman


/-! Parameters from Buys, Polak and Zuiddam, Section 5.
We write d = k + 3 to include every dimension at least three. -/

def half (k ℓ : ℕ) := 2 ^ (k + 1) * (2 * ℓ + 1)

def m (k ℓ : ℕ) := ℓ * 2 ^ (k + 3) + 2 ^ (k + 2) + 1

def p (k ℓ : ℕ) :=
  ℓ * m k ℓ ^ (k + 2) + m k ℓ ^ (k + 1) * ((m k ℓ - 1) / 2)

def q (k ℓ : ℕ) := 2 * p k ℓ / m k ℓ

theorem half_pos (k ℓ : ℕ) : 0 < half k ℓ := by unfold half; positivity

theorem m_eq (k ℓ : ℕ) : m k ℓ = width (half k ℓ) 2 1 := by
  unfold half m width
  ring

theorem m_pos (k ℓ : ℕ) : 0 < m k ℓ := by unfold m; positivity

theorem ratio (k ℓ : ℕ) : m k ℓ * q k ℓ = 2 * p k ℓ := by
  unfold q p
  apply Nat.mul_div_cancel'
  apply dvd_mul_of_dvd_right
  exact dvd_add (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _)
    (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)

theorem last_div (k ℓ : ℕ) :
    half k ℓ / 2 ^ (k + 2) = ℓ ∧ half k ℓ % 2 ^ (k + 2) = 2 ^ (k + 1) := by
  have he : half k ℓ = 2 ^ (k + 1) + 2 ^ (k + 2) * ℓ := by unfold half; ring
  have hl : 2 ^ (k + 1) < (2 : ℕ) ^ (k + 2) := by
    exact pow_lt_pow_right₀ (by decide) (by omega)
  rw [he, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hl, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]
  exact ⟨rfl, rfl⟩

theorem count_eq (k ℓ : ℕ) : count (half k ℓ) 2 1 (k + 3) = p k ℓ := by
  have hv : half k ℓ / 2 ^ (k + 1) = 2 * ℓ + 1 :=
    Nat.mul_div_cancel_left _ (by positivity)
  have hz : half k ℓ % 2 ^ (k + 1) = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
  have hs : (m k ℓ - 1) / 2 = half k ℓ := by
    rw [m_eq, width, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide)]
  rw [count, (last_div k ℓ).1, (last_div k ℓ).2, count, hv, hz, zero_mul,
    add_zero, ← m_eq, p, hs, half]
  ring

theorem p_pos (k ℓ : ℕ) : 0 < p k ℓ := by
  rw [← count_eq]
  exact count_pos (half_pos k ℓ) (by decide) _

theorem q_pos (k ℓ : ℕ) : 0 < q k ℓ := by
  have hp := p_pos k ℓ
  have hm := ratio k ℓ
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h, mul_zero] at hm
  omega

theorem ratio_real (k ℓ : ℕ) : (2 : ℝ) * p k ℓ / m k ℓ = q k ℓ := by
  rw [div_eq_iff (by exact_mod_cast (m_pos k ℓ).ne'), mul_comm (q k ℓ : ℝ)]
  exact_mod_cast (ratio k ℓ).symm

end Bohman
end TruthMines.FractionLattices
