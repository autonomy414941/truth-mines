module

public import TruthMines.Results.ReciprocalRoth.Cubic

/-!
# From cubic to linear

Test the cubic estimate against T v itself. Self-adjointness converts
this pairing to the energy of T² v. The argument does not require T to
preserve the space of vectors vanishing at infinity.
-/

@[expose] public section

namespace TruthMines.Results.ReciprocalRoth

open Finset

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem self_adjoint {c : F} (hc : c ≠ 0) (h : F → ℝ) (f g : Option F → ℝ) :
    (∑ u, f u * op c h g u) = ∑ u, op c h f u * g u := by
  simp only [op, mul_sum, sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← Equiv.sum_comp ((invAt_involutive hc x).toPerm _)]
  apply sum_congr rfl
  intro u _
  change f (invAt c x u) * (h x * g (invAt c x (invAt c x u))) = _
  rw [invAt_involutive hc x u]
  ring

private theorem op_bound {c : F} (hc : c ≠ 0) (h g : F → ℝ) (hg : ∑ x, g x = 0) :
    energy (op c h (lift g)) ^ 3 ≤
      25 * (Fintype.card F : ℝ) ^ 2 * energy h ^ 3 * energy g ^ 3 := by
  let v := op c h (lift g)
  have he : energy v ^ 2 ≤ energy g * energy (op c h v) := by
    have e := cauchy (lift g) (op c h v)
    rw [self_adjoint hc, energy_lift] at e
    simpa only [v, energy, sq] using e
  have ht : energy (op c h v) ^ 2 ≤
      25 * (Fintype.card F : ℝ) ^ 2 * energy h ^ 3 * (energy v * energy g) := by
    have t := cubic_bound hc h v g hg
    rw [self_adjoint hc] at t
    simpa only [v, energy, sq] using t
  have hh := energy_nonneg h
  have hg' := energy_nonneg g
  obtain hz | hp := (energy_nonneg v).eq_or_lt
  · change energy v ^ 3 ≤ _
    rw [← hz, zero_pow (by decide : (3 : ℕ) ≠ 0)]
    positivity
  apply le_of_mul_le_mul_right _ hp
  calc
    energy v ^ 3 * energy v = (energy v ^ 2) ^ 2 := by ring
    _ ≤ (energy g * energy (op c h v)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) he 2
    _ ≤ energy g ^ 2 * (25 * (Fintype.card F : ℝ) ^ 2 * energy h ^ 3 *
        (energy v * energy g)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)
    _ = _ := by ring

/-- Raw average, before dividing by the size of the field. -/
def raw (c : F) (f g : F → ℝ) (x : F) : ℝ :=
  ∑ y ∈ univ.erase (0 : F), f (x + y) * g (x + c / y)

private theorem pair_at (c : F) (f g : F → ℝ) (x : F) :
    (∑ u, lift f u * lift g (invAt c x u)) = raw c f g x := by
  rw [Fintype.sum_option]
  rw [show lift f none = 0 from rfl, zero_mul, zero_add]
  rw [← Equiv.sum_comp (Equiv.addLeft x)]
  rw [← add_sum_erase _ _ (mem_univ (0 : F))]
  have hz : lift g (invAt c x (some (x + 0))) = 0 := by simp [invAt, mob, lift]
  simp only [Equiv.coe_addLeft, hz, mul_zero, zero_add]
  apply sum_congr rfl
  intro y hy
  have hn := (mem_erase.mp hy).1
  simp [invAt, mob, hn, lift]

private theorem duality (c : F) (f g h : F → ℝ) :
    (∑ u, lift f u * op c h (lift g) u) = ∑ x, h x * raw c f g x := by
  simp only [op, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← pair_at, mul_sum]
  apply sum_congr rfl
  intro u _
  ring

theorem raw_bound {c : F} (hc : c ≠ 0) (f g : F → ℝ) (hg : ∑ x, g x = 0) :
    energy (raw c f g) ^ 3 ≤
      25 * (Fintype.card F : ℝ) ^ 2 * (energy f * energy g) ^ 3 := by
  let h := raw c f g
  have he : energy h ^ 2 ≤ energy f * energy (op c h (lift g)) := by
    have e := cauchy (lift f) (op c h (lift g))
    rw [duality, energy_lift] at e
    simpa only [h, energy, sq] using e
  have hf := energy_nonneg f
  have hg' := energy_nonneg g
  obtain hz | hp := (energy_nonneg h).eq_or_lt
  · change energy h ^ 3 ≤ _
    rw [← hz, zero_pow (by decide : (3 : ℕ) ≠ 0)]
    positivity
  apply le_of_mul_le_mul_right _ (pow_pos hp 3)
  calc
    energy h ^ 3 * energy h ^ 3 = (energy h ^ 2) ^ 3 := by ring
    _ ≤ (energy f * energy (op c h (lift g))) ^ 3 := pow_le_pow_left₀ (sq_nonneg _) he 3
    _ ≤ energy f ^ 3 * (25 * (Fintype.card F : ℝ) ^ 2 * energy h ^ 3 * energy g ^ 3) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (op_bound hc h g hg) (by positivity)
    _ = _ := by ring

end
end TruthMines.Results.ReciprocalRoth
