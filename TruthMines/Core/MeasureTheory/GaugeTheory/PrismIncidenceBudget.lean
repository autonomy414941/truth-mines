module

public import TruthMines.Core.MeasureTheory.GaugeTheory.PrismStarPayment
import Mathlib.Tactic

/-!
# Redistributing a shared edge allowance

At a vertex the joint CG channels may be dependent. The cost
credited to each edge uses just its one-channel marginals.
The marginal identity is used on each test vector separately.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.PrismPair

open Finset

variable {Ω E : Type*} [Fintype Ω] [Fintype E] [Nonempty E]

def transfer (s x y : ℝ) : ℝ := (3/8 - s)*x + s*y

theorem marginal (p x y : Ω → ℝ) {a s : ℝ}
    (hx : ∑ w, p w * x w = a) (hy : ∑ w, p w * y w = a) :
    ∑ w, p w * transfer s (x w) (y w) = 3/8 * a := by
  have h (w : Ω) : p w * transfer s (x w) (y w) =
      (3/8 - s) * (p w * x w) + s * (p w * y w) := by unfold transfer; ring
  simp_rw [h]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hx, hy]
  ring

/-- At j = k = 4 the singlet and the spin-one channel have marginal
probabilities 1/25 and 3/25, respectively. -/
theorem four (p : Ω → ℝ) (zero two : Ω → ℝ) {a : ℝ}
    (h₀ : ∑ w, p w * zero w = a/25) (h₂ : ∑ w, p w * two w = 3*a/25) :
    ∑ w, p w * (59/160*25*zero w + 1/160*(25/3)*two w) = 3/8*a := by
  simp_rw [mul_add, mul_left_comm (p _) (59/160*25) _, mul_left_comm (p _) (1/160*(25/3)) _]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, h₀, h₂]
  ring

def price (D : E → Ω → ℝ) (w : Ω) : ℝ :=
  5/8 + (∑ e, D e w) / (Fintype.card E : ℝ)

theorem vertex (p cost : Ω → ℝ) (D : E → Ω → ℝ) {a : ℝ}
    (hp : ∀ w, 0 ≤ p w) (ha : ∑ w, p w = a)
    (hm : ∀ e, ∑ w, p w * D e w = 3/8*a)
    (hb : ∀ w, cost w ≤ price D w) :
    ∑ w, p w * cost w ≤ a := by
  have hc : (0:ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  have h (w : Ω) : p w * price D w =
      p w * (5/8) + (∑ e, p w * D e w) / (Fintype.card E : ℝ) := by
    rw [price, mul_add, ← mul_sum, mul_div_assoc (p w) (∑ e, D e w)]
  calc
    _ ≤ ∑ w, p w * price D w :=
      sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hb w) (hp w)
    _ = a := by
      simp_rw [h]
      rw [sum_add_distrib, ← sum_mul, ← sum_div, ha, sum_comm]
      simp_rw [hm]
      rw [sum_const, card_univ, nsmul_eq_mul]
      field_simp
      ring

end TruthMines.Core.MeasureTheory.GaugeTheory.PrismPair
