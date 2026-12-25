module

public import TruthMines.Results.ReciprocalRoth.Operator

/-!
# Real functions with arbitrary means

Center only the second input. The missing shift y = 0 leaves a correction
equal to minus the mean of the second input times the first input.
-/

@[expose] public section

namespace TruthMines.Results.ReciprocalRoth

open Finset

noncomputable section

variable {ι : Type*} [Fintype ι]

theorem energy_sum_cube (f g h : ι → ℝ)
    (hh : ∀ x, h x = f x + g x ∨ h x = f x - g x) :
    energy h ^ 3 ≤ 32 * (energy f ^ 3 + energy g ^ 3) := by
  have he : energy h ≤ 2 * (energy f + energy g) := by
    unfold energy
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun x _ => ?_
    obtain hx | hx := hh x
    · rw [hx]
      nlinarith [sq_nonneg (f x - g x)]
    · rw [hx]
      nlinarith [sq_nonneg (f x + g x)]
  refine (pow_le_pow_left₀ (energy_nonneg h) he 3).trans ?_
  have hfg := mul_nonneg (sq_nonneg (energy f - energy g))
    (add_nonneg (energy_nonneg f) (energy_nonneg g))
  linarith

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def realDisc (c : F) (f g : F → ℝ) (x : F) : ℝ :=
  raw c f g x - (∑ u, f u) * (∑ v, g v) / Fintype.card F

private theorem centered (c : F) (f g : F → ℝ) (m : ℝ)
    (hm : m * Fintype.card F = ∑ x, g x) (x : F) :
    realDisc c f g x = raw c f (fun u => g u - m) x - f x * m := by
  have hq : (Fintype.card F : ℝ) ≠ 0 := by positivity
  have hs : (∑ y ∈ univ.erase (0 : F), f (x + y)) = (∑ y, f y) - f x := by
    rw [sum_erase_eq_sub (mem_univ _)]
    simpa using congrArg (fun r => r - f x) (Equiv.sum_comp (Equiv.addLeft x) f)
  unfold realDisc raw
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs, ← hm]
  field_simp
  ring

theorem real_bound {c : F} (hc : c ≠ 0) (f g : F → ℝ) :
    energy (realDisc c f g) ^ 3 ≤
      832 * (Fintype.card F : ℝ) ^ 2 * (energy f * energy g) ^ 3 := by
  let m := (∑ x, g x) / Fintype.card F
  let z := fun u => g u - m
  have hq : (1 : ℝ) ≤ Fintype.card F := Nat.one_le_cast.mpr Fintype.card_pos
  have hm : m * Fintype.card F = ∑ x, g x := div_mul_cancel₀ _ (by positivity)
  have hz : ∑ x, z x = 0 := by
    simp only [z, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← hm]
    ring
  have he : energy z + m ^ 2 * Fintype.card F = energy g := by
    simp only [z, energy, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      sum_const, card_univ, nsmul_eq_mul, ← hm]
    ring
  have hze : energy z ≤ energy g := by
    rw [← he]
    exact le_add_of_nonneg_right (by positivity)
  have hme : m ^ 2 ≤ energy g := by
    rw [← he]
    exact le_add_of_nonneg_of_le (energy_nonneg z) (le_mul_of_one_le_right (sq_nonneg _) hq)
  have hf := energy_nonneg f
  have hg := energy_nonneg g
  have hz' := energy_nonneg z
  have hu : energy (raw c f z) ^ 3 ≤
      25 * (Fintype.card F : ℝ) ^ 2 * (energy f * energy g) ^ 3 := by
    refine le_trans (raw_bound hc f z hz) ?_
    gcongr
  have hv : energy (fun x => f x * m) ^ 3 ≤
      (Fintype.card F : ℝ) ^ 2 * (energy f * energy g) ^ 3 := by
    have eq : energy (fun x => f x * m) = energy f * m ^ 2 := by
      simp only [energy, mul_pow, sum_mul]
    rw [eq]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hq))
    gcongr
  refine le_trans (energy_sum_cube (raw c f z) (fun x => f x * m) (realDisc c f g)
    (fun x => Or.inr (centered c f g m hm x))) ?_
  linarith only [hu, hv]

end
end TruthMines.Results.ReciprocalRoth
