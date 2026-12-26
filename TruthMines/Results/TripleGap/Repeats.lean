module

public import TruthMines.Results.TripleGap.Moment

/-!
# Weighted estimates for collisions with repeated entries
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TripleGap

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory.SubsetSum

variable {A : Type} [Fintype A] {a b : ℕ}

theorem one_pair (f : A → Word a) (g : A → Word b) (i j : I) (x : A) :
    size a b * ∑ u ∈ hits 2 f, same i j x u * value g u ≤
      ∑ p, ‖signal f g p‖^2 := by
  by_cases h : i = j
  · have hh : 0 ≤ ∑ p, ‖signal f g p‖^2 := sum_nonneg (fun _ _ ↦ sq_nonneg _)
    simpa [same,h] using hh
  let w (y : A) : ℝ := if y = x then 1 else 0
  have he (u : Quad A) : same i j x u = w (u i)*w (u j) := by
    unfold same w
    split_ifs <;> norm_num <;> tauto
  have hn (p : Probe a b) (k : I) :
      ∑ y, (w y : ℂ) * phase k.1 (wave f g p y) = phase k.1 (wave f g p x) := by
    rw [sum_eq_single x]
    · simp [w]
    · intro y _ hne
      simp [w,hne]
    · simp
  rw [formula f g (same i j x)]
  apply sum_le_sum
  intro p _
  simp_rw [he,packet,factor_pair h (wave f g p),hn]
  refine (Complex.re_le_norm _).trans_eq ?_
  simp only [norm_mul, norm_phase, norm_wave, remaining_norm h, one_mul]
  rfl

theorem repeated (f : A → Word a) (g : A → Word b) {d : ℝ} (hd : 0 ≤ d) :
    d * ∑ u ∈ bad 2 f, value g u ≤ Q f g + (16*d*Fintype.card A)^2 := by
  let k := 16*d*Fintype.card A
  have hk : 0 ≤ k := by unfold k; positivity
  apply le_of_mul_le_mul_left _ (size_pos a b)
  rw [mul_left_comm]
  have hw := weighted_bad 2 f (value g) (value_nonneg g) (size_pos _ _).le (one_pair f g)
  refine (mul_le_mul_of_nonneg_left hw hd).trans ?_
  have hi := sum_le_sum (s := (univ : Finset (Probe a b))) (fun p _ ↦
    absorb_power (x := ‖signal f g p‖) (by decide : 1 ≤ 2) hk)
  change ∑ p, k * ‖signal f g p‖^2 ≤ ∑ p, (‖signal f g p‖^4 + k^2) at hi
  rw [← mul_sum, sum_add_distrib, ← fourth, sum_const, card_univ, nsmul_eq_mul, size_eq] at hi
  unfold k at hi
  push_cast
  linarith

end TruthMines.Results.TripleGap
