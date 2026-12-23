module

public import TruthMines.OddTrace.Division
public import TruthMines.OddTrace.Parameter
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# The local parameters

At primes dividing the parameter we have an integral square root of
the signed determinant modulo the prime, with nonzero derivative.
At five the same test works when the parameter is nonsquare.
Over all other odd completions the quaternion algebra splits.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Local

open Parameter

variable {p : ℕ} [Fact p.Prime]

theorem norm_two (hp : p ≠ 2) : ‖(2 : ℚ_[p])‖ = 1 := by
  have h : p.Coprime 2 := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun h =>
    hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h)
  simpa using (Padic.norm_natCast_eq_one_iff (p := p)).mpr h

theorem lift_square (hp : p ≠ 2) {b : ℤ} (u : ZMod p) (hu : u ≠ 0)
    (he : u^2 = (b : ZMod p)) : ∃ v : ℚ_[p], v ≠ 0 ∧ v^2 = (b : ℚ_[p]) := by
  have hr : (u.val : ZMod p) = u := ZMod.natCast_zmod_val _
  have hd : (p : ℤ) ∣ ((u.val : ℤ)^2 - b) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hr,he,sub_self]
  have hn : ‖(u.val : ℚ_[p])‖ = 1 := by
    apply Padic.norm_natCast_eq_one_iff.mpr
    apply (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    rwa [← ZMod.natCast_eq_zero_iff,hr]
  have hx : (u.val : ℚ_[p]) ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have hz : (b : ℚ_[p]) ≠ 0 := by
    intro e
    have eb : b = 0 := by exact_mod_cast e
    rw [eb, Int.cast_zero] at he
    exact (pow_ne_zero 2 hu) he
  have near : ‖1 - (b : ℚ_[p])/(u.val : ℚ_[p])^2‖ < 1 := by
    have h := (Padic.norm_intCast_lt_one_iff (p := p)).mpr hd
    push_cast at h
    rw [show 1 - (b : ℚ_[p])/(u.val : ℚ_[p])^2 = ((u.val : ℚ_[p])^2 - b)/(u.val : ℚ_[p])^2 by rw [sub_div, div_self (pow_ne_zero 2 hx)], norm_div, norm_pow, hn, one_pow, div_one]
    exact h
  obtain ⟨s,hs⟩ := square_of_near_one (norm_two hp) near
  have hh : (s*(u.val : ℚ_[p]))^2 = (b : ℚ_[p]) := by
    rw [mul_pow, hs, div_mul_cancel₀ _ (pow_ne_zero 2 hx)]
  exact ⟨_,fun h => hz (by rw [← hh,h]; norm_num),hh⟩

theorem at_divisor {N : ℕ} (hp : p ≠ 2) (hd : p ∣ N) :
    ∃ v : ℚ_[p], v ≠ 0 ∧ v^2 = -(Δ N : ℚ_[p]) := by
  rw [← Int.cast_neg]
  apply lift_square hp 1 one_ne_zero
  have he : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  simp [Δ, T, a, he]

theorem above_five {N : ℕ} (hN : ¬IsSquare (N : ZMod 5)) :
    ∃ v : ℚ_[5], v ≠ 0 ∧ v^2 = -(Δ N : ℚ_[5]) := by
  have h : (N : ZMod 5) - 1 ≠ 0 := sub_ne_zero.mpr (fun e => hN (by rw [e]; exact ⟨1,by simp⟩))
  rw [← Int.cast_neg]
  apply lift_square (by decide) _ h
  have h₅ : (5 : ZMod 5) = 0 := by decide
  simp only [Δ, R, a, T]
  push_cast
  rw [h₅]
  ring

theorem norm_unit (hp : p ≠ 2) {N : ℕ} (hN : (N : ZMod p) ≠ 0)
    (h : (5 : ZMod p) ≠ 0 ∨ IsSquare (N : ZMod p)) :
    ∃ x y : ℚ_[p], x^2 - 5*y^2 = (N : ℚ_[p]) := by
  have lifting {m : ℕ} (hm : (m : ZMod p) ≠ 0) (hs : IsSquare (m : ZMod p)) :
      ∃ a : ℚ_[p], a ≠ 0 ∧ a^2 = (m : ℚ_[p]) := by
    obtain ⟨u,hu⟩ := hs
    have hz : u ≠ 0 := fun e => hm (by rw [hu, e, zero_mul])
    simpa using lift_square hp (b := m) u hz (by rw [Int.cast_natCast,hu,sq])
  by_cases e : IsSquare (N : ZMod p)
  · obtain ⟨x,_,hx⟩ := lifting hN e
    exact ⟨x,0,by simpa using hx⟩
  have h₅ := h.resolve_right e
  by_cases e₅ : IsSquare (5 : ZMod p)
  · obtain ⟨a,ha,he⟩ := lifting (m := 5) (by simpa using h₅) (by simpa using e₅)
    norm_num at he
    refine ⟨(N+1)/2, ((N : ℚ_[p])-1)/(2*a),?_⟩
    rw [← he]
    field_simp
    ring
  have hex : IsSquare ((5 : ZMod p) * N) := by
    rw [← quadraticChar_one_iff_isSquare (mul_ne_zero h₅ hN), map_mul,
      quadraticChar_neg_one_iff_not_isSquare.mpr e₅, quadraticChar_neg_one_iff_not_isSquare.mpr e]
    norm_num
  obtain ⟨a,_,ha⟩ := lifting (m := 5*N) (by simpa using mul_ne_zero h₅ hN) (by simpa using hex)
  push_cast at ha
  exact ⟨a,2*a/5,by linear_combination ha / 5⟩

end Local

end

end TruthMines.OddTrace
