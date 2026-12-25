module

public import TruthMines.Results.UniformCantor.Geometric
public import Mathlib.Algebra.BigOperators.Field

/-!
# The average cost of specifying one rounded row
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UniformCantor

open scoped Classical
open Finset

open Real

variable {ι : Type*} [Fintype ι] {q : ℕ}

def threshold (q : ℕ) := (1 / (48 * (q:ℝ)^4))^2

def letter (a : ι → ℝ) (x : Words ι q) := round (lin univ a x)

def Normalized (c : ℤ → ℝ) := ∀ s : Finset ℤ, ∑ j ∈ s, exp (-c j) ≤ 1

private theorem wide_cost (hq : 1 ≤ q) (a : ι → ℝ) :
    (∑ x : Words ι q, |(letter a x:ℝ)| / q) ≤
      Fintype.card (Words ι q) * (1 + weight univ a) := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  refine le_trans (sum_le_sum (fun x _ => round_high (lin univ a x) hp)) ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,← sum_div,
    mul_add,mul_one]
  apply add_le_add_right
  rw [div_le_iff₀ (by positivity)]
  linarith only [(moments q univ a).1]

private theorem narrow_cost (hq : 1 ≤ q) (a : ι → ℝ)
    (hw : 0 < weight univ a) (hs : weight univ a ≤ threshold q) :
    (∑ x : Words ι q, |(letter a x:ℝ)| / √(weight univ a)) ≤
      Fintype.card (Words ι q) * weight univ a := by
  let w := weight univ a
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have ht : 48 * (q:ℝ)^4 * √w ≤ 1 := by
    rw [mul_comm,← le_div_iff₀ (by positivity)]
    exact (sqrt_le_iff.mpr ⟨by positivity,hs⟩)
  rw [← sum_div,div_le_iff₀ (sqrt_pos.mpr hw)]
  refine le_trans (sum_le_sum (fun x _ => round_low (lin univ a x))) ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (moments q univ a).2 (by norm_num : (0:ℝ) ≤ 16)).trans ?_
  have he := mul_le_mul_of_nonneg_left ht (show 0 ≤
    (Fintype.card (Words ι q):ℝ) * w * √w by unfold w; positivity)
  have heq : √w * √w = w := Real.mul_self_sqrt hw.le
  change 16 * (_ * (3*(q:ℝ)^4 * w^2)) ≤ _ * w * √w
  linear_combination he - 48 * (Fintype.card (Words ι q):ℝ) * w * (q:ℝ)^4 * heq

theorem row (hq : 1 ≤ q) (a : ι → ℝ) (hw : 0 < weight univ a)
    (large : Prop) (hs : ¬large → weight univ a ≤ threshold q) :
    ∃ c : ℤ → ℝ, Normalized c ∧
      (∑ x : Words ι q, c (letter a x)) ≤ Fintype.card (Words ι q) *
        (9 * weight univ a + if large then log q + 3 else 0) := by
  by_cases h : large
  · have hp : (1:ℝ) ≤ q := by exact_mod_cast hq
    refine ⟨fun j => log q + 2 + |(j:ℝ)| / q,wide hp,?_⟩
    rw [ite_eq_left h,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    linarith only [wide_cost hq a,mul_nonneg (Nat.cast_nonneg (α := ℝ)
      (Fintype.card (Words ι q))) hw.le]
  · refine ⟨fun j => 8*weight univ a + |(j:ℝ)| / √(weight univ a),narrow hw,?_⟩
    rw [ite_eq_right h,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    linarith only [narrow_cost hq a hw (hs h)]

end TruthMines.Results.UniformCantor
