module

public import TruthMines.Results.FourColor.Avoidance
import Mathlib.Tactic.Abel

/-!
# Complementary pairs of colors

For a labeling q put D = B₀+B₁, U = B₀−B₁ and T = B₂+B₃ in that
labeling. The two boundary conditions for 0 and 1 imply
φ(U Tⁿ U) = −φ(Tⁿ⁺²). Properness gives U D = −D U and U² = −D².
-/

@[expose] public section


namespace TruthMines.Results.FourColor

abbrev Labeling := Equiv.Perm Color

/-- Interchange the two pairs. -/
def other (q : Labeling) : Labeling :=
  ((Equiv.swap 0 2).trans (Equiv.swap 1 3)).trans q

noncomputable section

def pair (p : List Color → ℝ) (q : Labeling) : Op p :=
  letter p (q 0) + letter p (q 1)

def diff (p : List Color → ℝ) (q : Labeling) : Op p :=
  letter p (q 0) - letter p (q 1)

variable {p : List Color → ℝ}

@[simp] theorem pair_other_other (q : Labeling) : pair p (other (other q)) = pair p q := rfl
@[simp] theorem diff_other_other (q : Labeling) : diff p (other (other q)) = diff p q := rfl

theorem pair_total (q : Labeling) : pair p q + pair p (other q) = total p := by
  have e := Equiv.sum_comp q (letter p)
  rw [Fin.sum_univ_four, add_assoc _ (letter p (q 2))] at e
  exact e

theorem pair_diff (q : Labeling) : pair p q * diff p q = -(diff p q * pair p q) := by
  simp only [pair, diff, mul_sub, sub_mul, add_mul, mul_add, letter_square]
  abel

theorem diff_diff (q : Labeling) : diff p q * diff p q = -(pair p q * pair p q) := by
  simp only [pair, diff, mul_sub, sub_mul, add_mul, mul_add, letter_square]
  abel

namespace OneDependent

variable (h : OneDependent p)

theorem boundary_pair (i : Color) (q : Labeling) (hi : i ≠ q 0) (hj : i ≠ q 1) (n : ℕ) :
    h.val (edge p i * pair p q ^ n * edge p i) = 0 := by
  suffices e : ∀ w : List Color, i ∉ w →
      h.val (edge p i * (pair p q ^ n * word p w) * edge p i) = 0 by
    simpa using e [] (by simp)
  induction n with
  | zero =>
    intro w hw
    simpa using h.boundary i w hw
  | succ n ih =>
    intro w hw
    have e₀ := ih (q 0 :: w) (by simp [hi, hw])
    have e₁ := ih (q 1 :: w) (by simp [hj, hw])
    rw [pow_succ, mul_assoc (pair p q ^ n), show pair p q * word p w =
      word p (q 0 :: w) + word p (q 1 :: w) by rw [word_cons, word_cons, pair, add_mul],
      mul_add, mul_add, add_mul, map_add, e₀, e₁, add_zero]

private theorem pair_at_left (q : Labeling) (X : Op p) :
    h.val ((edge p (q 0) + edge p (q 1)) * X) = h.val (pair p (other q) * X) := by
  have ht := h.split_left X
  rw [← pair_total q, add_mul, map_add, pair, add_mul, map_add] at ht
  simp only [edge, add_mul, sub_mul, one_mul, map_add, map_sub]
  linarith

private theorem pair_at_right (q : Labeling) (X : Op p) :
    h.val (X * (edge p (q 0) + edge p (q 1))) = h.val (X * pair p (other q)) := by
  have ht := h.split_right X
  rw [← pair_total q, mul_add, map_add, pair, mul_add, map_add] at ht
  simp only [edge, mul_add, mul_sub, mul_one, map_add, map_sub]
  linarith

theorem pair_boundary (q : Labeling) (n : ℕ) :
    h.val (diff p q * pair p (other q) ^ n * diff p q) = -h.val (pair p (other q) ^ (n + 2)) := by
  have h₀ := h.boundary_pair (q 0) (other q)
    (q.injective.ne (show (0 : Color) ≠ 2 by decide))
    (q.injective.ne (show (0 : Color) ≠ 3 by decide)) n
  have h₁ := h.boundary_pair (q 1) (other q)
    (q.injective.ne (show (1 : Color) ≠ 2 by decide))
    (q.injective.ne (show (1 : Color) ≠ 3 by decide)) n
  have e : diff p q = edge p (q 1) - edge p (q 0) := by
    unfold edge diff
    abel
  rw [pow_succ, pow_succ' _ n, ← h.pair_at_right q, mul_assoc (pair p (other q)), ← h.pair_at_left q,
    ← mul_assoc, e]
  simp only [sub_mul, add_mul, mul_add, mul_sub, map_sub, map_add, h₀, h₁]
  ring

end OneDependent
end
end TruthMines.Results.FourColor
