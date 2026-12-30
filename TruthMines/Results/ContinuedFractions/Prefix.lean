module

public import TruthMines.Results.ContinuedFractions.ThreeForms
public import TruthMines.Results.ContinuedFractions.Moving
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Repeated prefixes

An exact relation from the four-form argument puts both entries of
the second column within O(1/Q) of real-period multiples of Q.
Two applications of the three-form argument then give two exact
rational relations. Dividing the determinant by Q² yields a
quadratic equation which cannot vanish identically.
-/

public section
noncomputable section

namespace TruthMines.ContinuedFractions
open TruthMines.Core.NumberTheory.ContinuedFractions

open Filter MahlerPeriods Core.Combinatorics.Words Matrix
  Core.NumberTheory.Transcendence.CurvePeriods

variable {b H : ℕ} {d : ℕ → ℤ} {x : ℕ → ℝ} {j : ℕ → ℕ}

private theorem determinant (hd : Alphabet d b) {m : ℕ} {a s t u : ℚ}
    (h₁ : (word d 0 m 0 1 : ℝ) = (a : ℝ)*Q d m + (s : ℝ)*P d m)
    (h₂ : (word d 0 m 1 1 : ℝ) = (t : ℝ)*Q d m + (u : ℝ)*P d m) :
    |(t : ℝ) + ((u-a : ℚ) : ℝ)*(P d m / Q d m) + ((-s : ℚ) : ℝ)*(P d m / Q d m)^2|
      = (Q d m)⁻¹^2 := by
  have hn := ((TruthMines.ContinuedFractions.Alphabet.Q_pos hd) m).ne'
  have he : |Q d m * word d 0 m 1 1 - (word d 0 m 0 1 : ℝ) * P d m| = 1 := by
    have hu : |((word d 0 m).det : ℝ)| = 1 := by rw [word_det, Int.cast_pow, abs_pow]; simp
    rw [det_fin_two, Int.cast_sub, Int.cast_mul, Int.cast_mul] at hu
    exact hu
  rw [h₁, h₂] at he
  rw [inv_pow, ← one_div, eq_div_iff (pow_ne_zero 2 hn), ← he,
    ← abs_of_nonneg (sq_nonneg (Q d m)), ← abs_mul]
  congr 1
  push_cast
  field_simp
  ring

namespace Expansion

variable (hx : Expansion d x) (hd : Alphabet d b)
include hx hd

private theorem second_column [Sampling] (hq : Nonquadratic (x 0))
    (hj : ∀ᶠ n in along, window n ≤ j n) {a s t u : ℚ}
    (h₁ : ∀ᶠ n in along, (word d 0 (j n) 0 1 : ℝ) =
      (a : ℝ)*Q d (j n) + (s : ℝ)*P d (j n))
    (h₂ : ∀ᶠ n in along, (word d 0 (j n) 1 1 : ℝ) =
      (t : ℝ)*Q d (j n) + (u : ℝ)*P d (j n)) : False := by
  have ht := tends_of_window hj
  have hr := ((TruthMines.ContinuedFractions.Expansion.ratio_tends hx) hd).comp ht
  have hc := (((hr.const_mul ((u-a : ℚ) : ℝ)).const_add (t : ℝ)).add
    ((hr.pow 2).const_mul ((-s : ℚ) : ℝ))).abs
  have hz := (((TruthMines.ContinuedFractions.Alphabet.Q_tends hd).comp ht).inv_tendsto_atTop).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hz
  have he := abs_eq_zero.mp (tendsto_nhds_unique_of_eventuallyEq hc hz
    (by filter_upwards [h₁, h₂] with n hn hm; exact determinant hd hn hm))
  obtain ⟨rfl,hh,hh'⟩ := hq _ _ _ he
  have := sub_eq_zero.mp hh
  subst u
  have := neg_eq_zero.mp hh'
  subst s
  obtain ⟨n,hn,hm⟩ := (h₁.and h₂).exists
  have ha := determinant hd hn hm
  have hb : 0 < (Q d (j n))^2 := by have := (TruthMines.ContinuedFractions.Alphabet.Q_pos hd) (j n); positivity
  simp at ha
  exact hb.ne ha

private theorem combination (m : ℕ) (u v : ℝ) :
    |u*(x 0 * word d 0 m 0 0 - word d 0 m 1 0) +
      v*(x 0 * word d 0 m 0 1 - word d 0 m 1 1)| ≤ (|u|+|v|) * (Q d m)⁻¹ := by
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ((TruthMines.ContinuedFractions.Expansion.err_bound hx) hd _ 0) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left ((TruthMines.ContinuedFractions.Expansion.err_bound hx) hd _ 1) (abs_nonneg _))

theorem no_prefix [Sampling] (hp : x 0 ∈ PeriodReal) (hq : Nonquadratic (x 0))
    (hr : ∀ᶠ n in along, window n ≤ j n ∧ j n ≤ H * window n ∧
      block d (window n) 0 = block d (window n) (j n)) : False := by
  have hj : ∀ᶠ n in along, window n ≤ j n ∧ j n ≤ H * window n :=
    hr.mono fun _ h => ⟨h.1, h.2.1⟩
  obtain ⟨a,r,t,u,hne,h⟩ := TruthMines.ContinuedFractions.Expansion.return_relation (i := fun _ => 0) (H := H) (j := j) hx hd hp (hr.mono fun _ hn => ⟨Nat.zero_le _, hn.2⟩)
  simp only [ret, word_zero, adjugate_one, mul_one] at h
  let R : ℝ := r + u*x 0
  let S : ℝ := a + t*x 0
  have hR : R ∈ PeriodReal := add_mem (by simp) (mul_mem (by simp) hp)
  have hS : S ∈ PeriodReal := add_mem (by simp) (mul_mem (by simp) hp)
  have hs : S ≠ 0 := by
    intro hs'
    obtain ⟨rfl,rfl⟩ := hq.linear hs'
    obtain ⟨rfl,rfl⟩ := (TruthMines.ContinuedFractions.Expansion.first_independent hx) hd hq (hr.mono fun _ hh => hh.1)
      (a := r) (c := u) (by simpa [Q, P] using h)
    simp at hne
  have e₁ : ∀ᶠ n in along, |R * Q d (j n) + S * word d 0 (j n) 0 1| ≤
      (|(u : ℝ)| + |(t : ℝ)|) * (Q d (j n))⁻¹ := by
    filter_upwards [h] with n hn
    convert (combination hx) hd (j n) (u : ℝ) (t : ℝ) using 2
    unfold R S Q
    linear_combination hn
  have e₂ : ∀ᶠ n in along, |(x 0 * R) * Q d (j n) + S * word d 0 (j n) 1 1| ≤
      (|(u : ℝ)*x 0| + |-(a : ℝ)|) * (Q d (j n))⁻¹ := by
    filter_upwards [h] with n hn
    convert (combination hx) hd (j n) ((u : ℝ)*x 0) (-(a : ℝ)) using 2
    unfold R S Q
    linear_combination x 0 * hn
  obtain ⟨a₁,s₁,h₁⟩ := (TruthMines.ContinuedFractions.Expansion.three_forms hx) hd hp hq hj hR hS hs (by positivity) 0 e₁
  obtain ⟨a₂,s₂,h₂⟩ := (TruthMines.ContinuedFractions.Expansion.three_forms hx) hd hp hq hj (mul_mem hp hR) hS hs (by positivity) 1 e₂
  exact (second_column hx) hd hq (hr.mono fun _ hn => hn.1) h₁ h₂

end Expansion
end TruthMines.ContinuedFractions
