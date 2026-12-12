module

public import TruthMines.RamseyMultiplicity.Recursions

/-!
# Clique counts on the nonzero singular vectors

In the positive neighbourhood the origin is red-adjacent to every label.
Removing it has no effect on a blue clique of size at least two before
normalization. In the red recursion we track its weight u. A nonradical
pivot doubles u along with the bias, while a radical pivot leaves both
parameters unchanged. Only the origin itself is excluded, even when the
radical grows after a restriction.
-/

@[expose] public section

namespace TruthMines.RamseyMultiplicity

open Finset
open scoped Classical

variable {V : Type} [AddCommGroup V]

theorem Quadratic.at_zero (Q : Quadratic V) : Q.q 0 = 1 := by
  simpa only [zero_add, Q.sq, Q.alt, one_mul] using Q.polar 0 0

theorem Quadratic.zero_left (Q : Quadratic V) (x : V) : Q.b 0 x = 1 := by
  have h := Q.polar 0 x
  rw [zero_add, Q.at_zero, one_mul] at h
  have hn : Q.q x ≠ 0 := by rcases Q.sign x with e|e <;> norm_num [e]
  exact mul_left_cancel₀ hn (h.symm.trans (mul_one _).symm)

/-- Unnormalized mass on nonzero singular vectors (positive quadratic sign). -/
noncomputable def punctured (Q : Quadratic V) (w : V → ℚ) (x : V) :=
  if x = 0 then 0 else marked Q w 1 x

/-- Here u is the mass of zero in the ambient law, before marking. -/
def puncturedRed : ℕ → ℚ → ℚ → ℚ
  | 0, _, _ => 1
  | n+1, g, u =>
      2^(n+1)*(g*g-u) * puncturedRed n g u +
      (1+g-2*g*g) * puncturedRed n (2*g) (2*u)

variable [Fintype V] {Q : Quadratic V} {w : V → ℚ} {g : ℚ}

theorem Law.punctured_mass (H : Law Q w g) :
    ∑ x, punctured Q w x = 1 + g - 2 * w 0 := by
  have e (x : V) : punctured Q w x = marked Q w 1 x - if x = 0 then 2 * w 0 else 0 := by
    by_cases h : x = 0
    · simp [h, punctured, marked, Q.at_zero]; ring
    · simp [punctured, h]
  simp_rw [e]
  rw [sum_sub_distrib, H.marked_mass]
  simp

theorem Law.punctured_red (H : Law Q w g) (n : ℕ) (hg : g ≠ 0) :
    count Q 1 n (punctured Q w) = puncturedRed n g (w 0) := by
  induction n generalizing w g with
  | zero => rfl
  | succ n ih =>
    rw [count, puncturedRed]
    calc
      _ = ∑ a, (2^(n+1) * (w a * Q.coeff w a - (if a = 0 then w 0 else 0)) *
            puncturedRed n g (w 0) +
          (marked Q w 1 a - 2 * (w a * Q.coeff w a)) * puncturedRed n (2*g) (2*w 0)) := by
        apply sum_congr rfl
        intro a _
        by_cases h0 : a = 0
        · subst a
          rw [H.coeff_rad (a := 0) (fun x _ => Q.zero_left x)]
          simp only [punctured, ite_true, marked, Q.at_zero]; ring
        rw [ite_eq_right h0, sub_zero, show punctured Q w a = marked Q w 1 a from ite_eq_right h0]
        by_cases ha : w a = 0
        · simp [marked, ha]
        by_cases hr : Q.rad w a
        · have hs := H.rad_sign hg ha hr
          have he : link Q 1 (punctured Q w) a = fun x => 2 * punctured Q w x := by
            funext x
            by_cases hx : x = 0
            · simp [link, punctured, hx]
            by_cases hz : w x = 0
            · simp [link, punctured, hx, marked, hz]
            simp only [link, punctured, ite_eq_right hx, marked, Q.polar, hs, hr x hz]
            rcases Q.sign x with e|e <;> rw [e] <;> ring
          rw [he, count_scale, ih H hg, H.coeff_rad hr]
          unfold marked
          rw [hs, pow_succ]
          ring
        rw [H.coeff_zero hr]
        rcases Q.sign a with hs|hs
        · have he : link Q 1 (punctured Q w) a = punctured Q (Q.cut w a) := by
            funext x
            by_cases hx : x = 0
            · simp [link, punctured, hx]
            simp only [link, punctured, ite_eq_right hx, marked, Quadratic.cut, Q.polar, hs]
            rcases Q.sign x with e|e <;> rw [e] <;> ring
          have hl := H.cut_law ha hr
          rw [hs, show g * (1 + 1) = 2*g by ring] at hl
          have hc : Q.cut w a 0 = 2*w 0 := by
            rw [Quadratic.cut, Q.symm, Q.zero_left]; ring
          rw [he, ih hl (mul_ne_zero (by norm_num) hg), hc]
          ring
        · simp [marked, hs]
      _ = _ := by
        rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, sum_sub_distrib,
          sum_sub_distrib, ← mul_sum, H.marked_mass, H.radical_mass hg]
        simp [mul_assoc]

/-- On the marked support, the origin has no blue neighbours. -/
theorem punctured_blue_eq (Q : Quadratic V) (w : V → ℚ) (n : ℕ) :
    count Q (-1) (n+2) (punctured Q w) = count Q (-1) (n+2) (marked Q w 1) := by
  rw [count, count]
  apply sum_congr rfl
  intro a _
  by_cases h0 : a = 0
  · subst a
    have hz (x : V) : link Q (-1) (marked Q w 1) 0 x = 0 := by
      rcases Q.sign x with h|h <;> simp [link, marked, h]
    conv => rhs; rhs; rw [count]
    simp [punctured, hz]
  rw [show punctured Q w a = marked Q w 1 a from ite_eq_right h0]
  rcases Q.sign a with h|h
  · have he : link Q (-1) (punctured Q w) a = link Q (-1) (marked Q w 1) a := by
      funext x
      by_cases hx : x = 0 <;> simp [link, punctured, hx, h]
    rw [he]
  · simp [marked, h]

end TruthMines.RamseyMultiplicity
