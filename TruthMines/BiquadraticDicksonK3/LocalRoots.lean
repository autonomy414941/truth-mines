module

public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.LinearCombination

/-!
# Lifting roots and detecting nonsquares at the comparison prime

We work in the actual p-adic field. A nonsquare unit and an element
divisible by p exactly once have independent square classes. For the
latter test the specified lift of a simple root is needed modulo p².
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

namespace Sample

open Polynomial PadicInt

variable {p : ℕ} [Fact p.Prime]

theorem vanishes (a : ℤ_[p]) : toZMod a = 0 ↔ (p : ℤ_[p]) ∣ a := by
  rw [← RingHom.mem_ker, ker_toZMod, maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

theorem unit_of_residue {a : ℤ_[p]} (h : toZMod a ≠ 0) : IsUnit a := by
  rw [PadicInt.isUnit_iff]
  apply (norm_le_one a).eq_or_lt.resolve_right
  exact fun v => h ((vanishes _).mpr ((norm_lt_one_iff_dvd a).mp v))

theorem lift_square (a s : ℤ_[p]) (he : toZMod s ^ 2 = toZMod a)
    (hu : 2 * toZMod s ≠ 0) : ∃ x : ℤ_[p], x^2 = a ∧ toZMod x = toZMod s := by
  let F := X^2 - C a
  have hf (x : ℤ_[p]) : aeval x F = x^2-a := by simp [F]
  have hn : ‖aeval s (derivative F)‖ = 1 := by
    apply PadicInt.isUnit_iff.mp
    apply unit_of_residue
    simpa [F, derivative_pow, map_ofNat] using hu
  have h : ‖aeval s F‖ < ‖aeval s (derivative F)‖ ^ 2 := by
    rw [hf, hn, one_pow, norm_lt_one_iff_dvd, ← vanishes, map_sub, map_pow, he, sub_self]
  obtain ⟨x,hx,hd,-⟩ := hensels_lemma h
  rw [hf, sub_eq_zero] at hx
  rw [hn, norm_lt_one_iff_dvd, ← vanishes, map_sub, sub_eq_zero] at hd
  exact ⟨x,hx,hd⟩

theorem lift_square_two (a s : ℤ_[p]) (he : toZMod s ^ 2 = toZMod a)
    (hu : 2 * toZMod s ≠ 0) (he' : toZModPow 2 s ^ 2 = toZModPow 2 a) :
    ∃ x : ℤ_[p], x^2 = a ∧ toZMod x = toZMod s ∧ toZModPow 2 x = toZModPow 2 s := by
  obtain ⟨x,hx,hd⟩ := lift_square a s he hu
  have h : IsUnit (x + s) := unit_of_residue (by rw [map_add, hd, ← two_mul]; exact hu)
  refine ⟨x,hx,hd,?_⟩
  apply (h.map (toZModPow 2)).mul_left_cancel
  rw [map_add]
  have hc : toZModPow 2 x ^ 2 = toZModPow 2 s ^ 2 := by rw [← map_pow, hx, he']
  linear_combination hc

theorem square_integral {a : ℤ_[p]} (h : IsSquare (a : ℚ_[p])) : IsSquare a := by
  obtain ⟨x,hx⟩ := h
  have hn : ‖x‖ ≤ 1 := by
    apply (sq_le_one_iff₀ (norm_nonneg x)).mp
    rw [← norm_pow, sq, ← hx, ← norm_def]
    exact norm_le_one a
  exact ⟨⟨x,hn⟩, PadicInt.ext hx⟩

theorem valuation_one {a : ℤ_[p]} (he : toZMod a = 0) (hne : toZModPow 2 a ≠ 0) :
    ¬ IsSquare (a : ℚ_[p]) := by
  intro h
  obtain ⟨x,hx⟩ := square_integral h
  rw [hx, map_mul] at he
  have hv : toZMod x = 0 := (mul_self_eq_zero.mp he)
  apply hne
  rw [← RingHom.mem_ker, ker_toZModPow, Ideal.mem_span_singleton, hx, ← sq]
  exact pow_dvd_pow_of_dvd ((vanishes _).mp hv) _

end Sample


end TruthMines.BiquadraticDicksonK3
