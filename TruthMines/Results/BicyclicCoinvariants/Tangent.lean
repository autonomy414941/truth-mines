module

public import TruthMines.Results.BicyclicCoinvariants.Frobenius
import Mathlib.Tactic.NoncommRing
import Mathlib.Data.Nat.Multiplicity

/-!
# The ordered binomial expansion and two successive relations
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BicyclicCoinvariants

open Finset
open scoped Classical Matrix PowerSeries

variable {p s : ℕ} [Fact p.Prime]

/-- All mixed terms have a scalar factor pA and in degree at least three
the remaining matrix vanishes in the residue field. -/
private theorem mixed (A H D : Mat p s) (ha : ∀ Z, Commute A Z) (hA : residue A = 0)
    (n : ℕ) :
    ∃ W : Mat p s, (2 ≤ n → residue W = 0) ∧
      (A*H + (p : Mat p s)*D)^(n+1) =
        (A*H)^(n+1) + ((p : Mat p s)*D)^(n+1) + (p : Mat p s)*(A*W) := by
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨W, _, hw⟩ := ih
    let U := A * H
    let V := (p : Mat p s) * D
    have hu : U^(n+1) * V = (p : Mat p s) * (A * (H * U^n * D)) := by
      unfold V
      rw [← mul_assoc, ← Nat.cast_comm, pow_succ']
      simp only [U, mul_assoc]
    have hv : V^(n+1) * U = (p : Mat p s) * (A * (D * V^n * H)) := by
      unfold U
      rw [← mul_assoc, ← (ha (V^(n+1))).eq, pow_succ']
      dsimp only [V]
      rw [← mul_assoc A, ← mul_assoc A, ← Nat.cast_comm p A]
      simp only [mul_assoc]
    refine ⟨H * U^n * D + D * V^n * H + W * (U+V), ?_, ?_⟩
    · intro hn
      have hn' : n ≠ 0 := by omega
      simp [U, V, hA, zero_pow hn']
    · rw [pow_succ, hw, pow_succ (A*H) (n+1), pow_succ ((p : Mat p s)*D) (n+1)]
      change (U^(n+1) + V^(n+1) + (p : Mat p s)*(A*W)) * (U+V) =
        U^(n+1)*U + V^(n+1)*V + _
      rw [add_mul, add_mul, mul_add (U^(n+1)), mul_add (V^(n+1)), hu, hv]
      noncomm_ring

/-- One Frobenius step, without commuting H and D. -/
theorem tangent_step (hp : 3 ≤ p) (A H D : Mat p s) (ha : ∀ Z, Commute A Z)
    (hA : residue A = 0) (hH : IsUnit (H^p-H)) :
    ∃ L K : Mat p s, IsUnit L ∧ IsUnit K ∧
      step (A*H+(p : Mat p s)*D) =
        step A * H^p + (p : Mat p s)*(A * L + (p : Mat p s)*D*K) := by
  let B := A*H+(p : Mat p s)*D
  have hb : residue B = 0 := by simp [B, hA]
  obtain ⟨U, hu, h₁⟩ := step_formula A hA
  obtain ⟨V, hv, h₂⟩ := step_formula B hb
  obtain ⟨W, hw, he⟩ := mixed A H D ha hA (p-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p), (ha H).mul_pow] at he
  let L := W + H*V - U*H^p
  let K := D*((p : Mat p s)*D)^(p-2)+V
  refine ⟨L, K, ?_, ?_, ?_⟩
  · apply unit_lift
    have hu' := hH.neg.map residue
    simpa [L, hw (by omega), hv, hu, neg_sub] using hu'
  · apply unit_one
    simp [K, hv, zero_pow (show p-2 ≠ 0 by omega)]
  · have he' : ((p : Mat p s)*D)^p =
        (p : Mat p s) * ((p : Mat p s)*D*(D*((p : Mat p s)*D)^(p-2))) := by
      calc
        _ = ((p : Mat p s)*D)^(p-2+1+1) := by rw [show p-2+1+1=p by omega]
        _ = _ := by
          rw [pow_succ', pow_succ', mul_assoc (p : Mat p s) D,
            ← mul_assoc (p : Mat p s) D (↑p * D * _)]
          simp only [mul_assoc]
          rw [← mul_assoc D (p : Mat p s), ← Nat.cast_comm p D]
          simp only [mul_assoc]
    change step B = _
    rw [h₂, h₁]
    dsimp only [B, L, K]
    rw [he, he', add_mul, mul_add]
    noncomm_ring

theorem layers (hp : 3 ≤ p) (H C : Mat p s) (hh : IsUnit (H^p-H)) (j : ℕ) :
    ∃ G D : Mat p s, IsUnit (G^p-G) ∧
      omegaAt j (Y p s * H + (p : Mat p s)*C) =
      omegaAt j (Y p s) * G + (p : Mat p s)*D := by
  induction j with
  | zero => exact ⟨H, C, hh, by simp⟩
  | succ j ih =>
    obtain ⟨G, D, hG, hD⟩ := ih
    obtain ⟨L, K, _, _, he⟩ :=
      tangent_step hp _ G D (central_Y j) (residue_omega residue_Y j) hG
    refine ⟨G^p, omegaAt j (Y p s)*L + (p : Mat p s)*D*K, unit_frob hG, ?_⟩
    rw [omega_succ, omega_succ, hD]
    exact he

theorem binomial_shape {R : Type} [Ring R] (p : ℕ) [Fact p.Prime] (j : ℕ) (Z : R) :
    ∃ W : R, (1+Z)^(p^j)-1 = Z^(p^j) + (p : R) * W := by
  have hn := pow_pos (Fact.out : p.Prime).pos j
  let S := (range (p^j)).erase 0
  let W (k : ℕ) := Z^k * (((p^j).choose k / p : ℕ) : R)
  have he (k : ℕ) (hk : k ∈ S) :
      Z^k * ((p^j).choose k : R) = (p : R) * W k := by
    obtain ⟨h₀, h₁⟩ := mem_erase.mp hk
    have hd := (Fact.out : p.Prime).dvd_choose_pow h₀ (mem_range.mp h₁).ne
    unfold W
    rw [← mul_assoc, Nat.cast_comm, mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hd]
  refine ⟨∑ k ∈ S, W k, ?_⟩
  rw [add_comm 1, (Commute.one_right Z).add_pow, sum_range_succ,
    ← sum_erase_add _ _ (mem_range.mpr hn)]
  simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, pow_zero, Nat.choose_zero_right]
  rw [sum_congr (s₁ := S) rfl he, ← mul_sum]
  abel

theorem omega_shape (j : ℕ) :
    ∃ W : Mat p s, omegaAt j (Y p s) = (Y p s)^(p^j) + (p : Mat p s) * W :=
  binomial_shape p j (Y p s)

theorem regular_at (j : ℕ) : Regular (omegaAt j (Y p s)) (p^j) := by
  obtain ⟨W, he⟩ := omega_shape (p := p) (s := s) j
  rw [he]
  simpa using regular_of_shape (isUnit_one (M := Mat p s)) W (p^j)

theorem regular_next (j : ℕ) (L D K : Mat p s) (hL : IsUnit L) :
    Regular (omegaAt j (Y p s) * L + (p : Mat p s)*D*K) (p^j) := by
  obtain ⟨W, he⟩ := omega_shape (p := p) (s := s) j
  rw [he, add_mul, add_assoc, mul_assoc (p : Mat p s), mul_assoc (p : Mat p s), ← mul_add]
  exact regular_of_shape hL _ _

end TruthMines.Results.BicyclicCoinvariants
