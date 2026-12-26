module

public import TruthMines.Results.RamseyMultiplicity.Recursions

/-!
# Eight steps in the blue clique recursion

Four consecutive pair removals restore the initial sign and multiply
the bias magnitude by sixteen. Consecutive pair factors have matching
linear terms of opposite signs. This gives a product with just two
linear boundary factors and three quadratic factors in the middle.
-/

@[expose] public section

namespace TruthMines.Results.RamseyMultiplicity

def cycleFactor (x : ℚ) : ℚ :=
  (1+x) * (1-(2*x)^2) * (1-(4*x)^2) * (1-(8*x)^2) * (1-16*x)

theorem blue_cycle (n : ℕ) (x : ℚ) :
    blue (n+8) (-1) (-x) = cycleFactor x * blue n (-1) (-(16*x)) := by
  rw [blue, blue, blue, blue]
  norm_num [pairs, cycleFactor]
  ring_nf

private theorem factor_bound (x : ℚ) (hx : 0 ≤ x) (hb : 32*x ≤ 1) :
    1-30*x ≤ cycleFactor x := by
  have step (a b u v : ℚ) (ha : 1-u ≤ a) (hb : 1-v ≤ b) (hu : 0 ≤ u)
      (hv : 0 ≤ v) (ha' : 0 ≤ a) (hv' : v ≤ 1) : 1-(u+v) ≤ a*b := by
    nlinarith [mul_le_mul_of_nonneg_left hb ha',
      mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hv')]
  have h (y : ℚ) (hy : 0 ≤ y) (hy' : y ≤ 1) : 1-y ≤ 1-y^2 := by nlinarith
  have h₂ := h (2*x) (by linarith) (by linarith)
  have h₄ := h (4*x) (by linarith) (by linarith)
  have h₈ := h (8*x) (by linarith) (by linarith)
  have a := step (1+x) _ 0 _ (by linarith) h₂ (by norm_num) (by linarith)
    (by linarith) (by linarith)
  have b := step _ _ _ _ a h₄ (by linarith) (by linarith) (by linarith) (by linarith)
  have c := step _ _ _ _ b h₈ (by linarith) (by linarith) (by linarith) (by linarith)
  have e := step _ _ _ (16*x) c le_rfl (by linarith) (by linarith) (by linarith) (by linarith)
  unfold cycleFactor
  linarith only [e]

/-- At these three positions in each cycle the next factor is greater
than one for positive x. -/
theorem blue_cycle_step (j i : ℕ) (hi : i ≤ 2) (x : ℚ) :
    blue (8*j+i+1) (-1) (-x) =
      blue (8*j+i) (-1) (-x) * (1+2^((8*j+i+1)/2)*x) := by
  induction j generalizing x with
  | zero =>
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl <;> norm_num [blue, pairs]
  | succ j ih =>
    rw [show 8*(j+1)+i+1 = 8*j+i+1+8 by omega, show 8*(j+1)+i = 8*j+i+8 by omega,
      blue_cycle, blue_cycle, ih, show (8*j+i+1+8)/2 = (8*j+i+1)/2+4 by omega, pow_add]
    ring

/-- The product before that step is close to one at small bias. -/
theorem blue_cycle_bound (j i : ℕ) (hi : i ≤ 2) (x : ℚ) (hx : 0 ≤ x)
    (hb : 2*16^j*x ≤ 1) :
    1-2*(16^j-1)*x ≤ blue (8*j+i) (-1) (-x) := by
  induction j generalizing x with
  | zero =>
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl <;> norm_num [blue, pairs] <;> nlinarith
  | succ j ih =>
    rw [show 8*(j+1)+i = 8*j+i+8 by omega, blue_cycle, pow_succ]
    rw [pow_succ] at hb
    have hh : 1 ≤ (16:ℚ)^j := one_le_pow₀ (by norm_num)
    have h₁ := factor_bound x hx (by nlinarith)
    have h₂ := ih (16*x) (by positivity) (by linarith)
    have h₃ : 0 ≤ 1 - 2 * (16^j - 1) * (16*x) := by linarith
    apply le_trans _ (mul_le_mul h₁ h₂ h₃ (by nlinarith))
    linarith only [mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg x)]

end TruthMines.Results.RamseyMultiplicity
