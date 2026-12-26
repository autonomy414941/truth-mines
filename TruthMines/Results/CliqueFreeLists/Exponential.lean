module

public import TruthMines.Results.CliqueFreeLists.Moments

/-!
# Exponential control for each earlier neighborhood
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.CliqueFreeLists

variable {V : Type*}

open CliqueFreeFractional

variable {G : SimpleGraph V} {S T U : Finset V} {x y z : V} {d r m : ℕ} {a b s : ℝ} {f : V → ℕ}

variable {L : Law (Independent G S)} {w : V → ℝ}

open Real

/-- b/d is the discount per remaining color and s sets the exponential
scale. The large constant m only influences how small s must be. -/
structure Rates (d m : ℕ) (b s : ℝ) : Prop where
  pos : 0 < d
  gain : 1 ≤ b
  cap : b ≤ d
  small : 0 < s
  unit : s ≤ 1
  cost : s * ((m:ℝ)+m^2) ≤ 1

private theorem exp_quadratic {x : ℝ} (h : 0 ≤ x) : exp (-x) ≤ 1-x+x^2 := by
  rw [exp_neg]
  have pos : 0 < x+1 := by linarith
  apply (one_div_le_one_div_of_le pos (add_one_le_exp x) |>.trans' (le_of_eq
    (one_div (exp x)).symm)).trans
  rw [div_le_iff₀ pos]
  nlinarith only [pow_nonneg h 3]

theorem Spread.discount (t : Spread S d m b L) (rates : Rates d m b s)
    (sub : U ⊆ S) (size : #U ≤ d) (h : Bounded U w) :
    (1 + L.E (fun I => exp (-(s * draw U w I)))) / 2 ≤
      exp (-(s * (b/d) * ∑ x ∈ U, w x)) := by
  have hs := rates.small
  have hd := rates.pos
  have le : L.E (fun I => exp (-(s * draw U w I))) ≤
      L.E (fun I => (1 - s * draw U w I) + s^2 * draw U w I ^ 2) := by
    apply L.mono
    intro I _
    simpa only [mul_pow] using exp_quadratic (mul_nonneg hs.le (h.nn I))
  rw [L.add,L.sub,L.const,L.mul,L.mul] at le
  have total : 0 ≤ ∑ x ∈ U, w x := sum_nonneg fun i hi => (h i hi).1
  have pen : s^2 * L.E (fun I => draw U w I ^ 2) ≤
      s * (b/d) * ∑ x ∈ U, w x := by
    refine le_trans (mul_le_mul_of_nonneg_left (t.second sub size hd h) (sq_nonneg _)) ?_
    rw [← mul_assoc, sq s, mul_assoc s s, ← mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (rates.cost.trans rates.gain) (by positivity)) hs.le) total
  refine le_trans ?_ (add_one_le_exp _)
  have excess : 0 ≤ s * (b/d) * ∑ x ∈ U, w x :=
    mul_nonneg (mul_nonneg hs.le (div_nonneg (by linarith [rates.gain]) (by positivity))) total
  have lower := t.first sub h
  rw [mul_div_assoc] at lower
  linarith only [mul_le_mul_of_nonneg_left lower hs.le, le, pen, excess]

end TruthMines.Results.CliqueFreeLists
