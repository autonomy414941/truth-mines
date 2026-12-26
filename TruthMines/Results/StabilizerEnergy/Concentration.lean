module

public import TruthMines.Results.StabilizerEnergy.Band
public import TruthMines.Results.StabilizerEnergy.Record
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exponential suppression of the entire low spectral band at scale m/g
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerEnergy

open Finset TruthMines.Core.InformationTheory
open scoped InnerProductSpace Classical ComplexConjugate

variable {n m g : ℕ} {S : Model n m} {a s R : ℝ} {ρ ω : Density n}

theorem gain_pos (ha : 0 ≤ a) (hs : 0 < s) (hcut : a+16*s ≤ 1) :
    0 < 1-s*a := by
  have hb : a ≤ 1 := by linarith
  linarith only [ha, hcut, mul_le_of_le_one_right hs.le hb]

theorem gain_step (ha : 0 ≤ a) (hs : 0 < s) (hcut : a+16*s ≤ 1) :
    1-(2*s-s^2)*(a+3*s) ≤ (1-s*a)^2 * (1-4*s^2) := by
  have hu : (1-s*a)^2 ≤ 1 := by
    have hb : 1-s*a ≤ 1 := sub_le_self _ (mul_nonneg hs.le ha)
    simpa using pow_le_pow_left₀ (gain_pos ha hs hcut).le hb 2
  have hm : 0 ≤ 2+a^2-a-3*s := by linarith only [sq_nonneg a, hcut, hs]
  linarith only [mul_nonneg (sq_nonneg s) hm, mul_le_mul_of_nonneg_left hu (sq_nonneg s)]

theorem gain_nonneg (ha : 0 ≤ a) (hs : 0 < s) (hcut : a+16*s ≤ 1) : 0 ≤ 1-4*s^2 := by
  have h : 2*s ≤ 1 := by linarith
  nlinarith only [h, hs, mul_le_mul_of_nonneg_left h hs.le]

namespace Model

theorem prob_mean (h : S.Effects) (ha : 0 ≤ a) (hs : 0 < s) (hcut : a+16*s ≤ 1)
    (he : (a+3*s)*m ≤ ρ.avg S.hamiltonian) :
    (∑ i, ρ.prob (weak (S.term i) s)) ≤ m * (1-s*a)^2 * (1-4*s^2) := by
  have hb : 0 ≤ 2*s-s^2 := by
    have ht : s ≤ 1 := by linarith
    nlinarith only [hs, mul_le_mul_of_nonneg_left ht hs.le]
  have ht := sum_le_sum (s := univ) fun i _ => ρ.prob_upper s h i
  rw [sum_sub_distrib, ← mul_sum, ← ρ.avg_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at ht
  unfold hamiltonian at he
  have hg := mul_le_mul_of_nonneg_left (gain_step ha hs hcut) (Nat.cast_nonneg (α := ℝ) m)
  linarith only [ht, hg, mul_le_mul_of_nonneg_left he hb]

theorem one_step (h : S.Effects) (hm : 0 < m) (ha : 0 ≤ a) (hs : 0 < s) (hs' : s < 1)
    (hcut : a+16*s ≤ 1) (he : (a+3*s)*m ≤ ρ.avg S.hamiltonian) (t : ℕ)
    (hi : ∀ i : Fin m, (ρ.pass h i hs hs').band h (a*m) ≤ (1-4*s^2)^t) :
    ρ.band h (a*m) ≤ (1-4*s^2)^(t+1) := by
  have hc := gain_pos ha hs hcut
  apply le_of_mul_le_mul_left _ (mul_pos (Nat.cast_pos.mpr hm) (pow_pos hc 2))
  refine (ρ.survive h hs hs' hc).trans ?_
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i)
    (ρ.prob_pos h i hs hs').le) ?_
  rw [← sum_mul, pow_succ' (1-4*s^2) t, ← mul_assoc ((m : ℝ) * (1-s*a)^2)]
  exact mul_le_mul_of_nonneg_right (prob_mean h ha hs hcut he) (pow_nonneg (gain_nonneg ha hs hcut) _)

theorem record_law (h : S.Effects) (hd : S.Degree g) (hm : 0 < m)
    (ha : 0 ≤ a) (hs : 0 < s) (hcut : a+16*s ≤ 1) (hω : ω.diagonal)
    (hb : ∀ u, Stabilizer u → (a + 16*s) * m ≤ energy S.hamiltonian u)
    (hl : g * Real.log R ≤ s^3 * m)
    (t j : ℕ) (he : S.Record ω g s R j ρ)
    (ht : 4 * (g : ℝ) * ((j : ℝ) + t) ≤ s^2 * m) :
    ρ.band h (a*m) ≤ (1-4*s^2)^t := by
  induction t generalizing j ρ with
  | zero =>
    rw [pow_zero]
    exact ρ.band_le_one h _
  | succ t ih =>
    have hs1 : s < 1 := by linarith only [ha, hcut]
    have hsh : s ≤ 1/2 := by linarith only [ha, hcut]
    have hj : 4 * (g : ℝ) * j ≤ s^2 * m :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg _))
        (mul_nonneg (by norm_num) (Nat.cast_nonneg g))).trans ht
    refine one_step h hm ha hs hs1 hcut (he.energy_floor h hd hs hs1.le hω hb hl hj) t ?_
    intro i
    apply ih (j+1) (he.step h hd hs hsh hs1 i)
    rw [Nat.cast_succ] at ht ⊢
    linarith only [ht]

theorem concentration_bound (h : S.Effects) (hd : S.Degree g) (hm : 0 < m)
    (ha : 0 ≤ a) (hs : 0 < s) (hcut : a+16*s ≤ 1) (hr : 1 ≤ R) (hω : ω.diagonal)
    (hρ : ρ.below ω R)
    (hb : ∀ u, Stabilizer u → (a + 16*s) * m ≤ energy S.hamiltonian u)
    (hl : g * Real.log R ≤ s^3 * m) (t : ℕ) (ht : 4 * (g : ℝ) * t ≤ s^2 * m) :
    ρ.band h (a*m) ≤ (1-4*s^2)^t := by
  apply record_law h hd hm ha hs hcut hω hb hl t 0
    (S.start_record g s (zero_lt_one.trans_le hr) hρ)
  simpa using ht

end Model

end TruthMines.Results.StabilizerEnergy
