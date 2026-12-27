module

public import Scratch15.FiniteProbe
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

public section

/-!
Finite comparisons used when a probe step can be placed in any one
of several disjoint cells. No assumption on independence of the
candidate projections. The comparison for the slopes is stated for
finite laws to exhibit the sign at both corners of the payoff.
-/

noncomputable section
set_option autoImplicit false

namespace Projection.PrefixChoice
open Finset

/-- Ranks missed by a single prefix under independent quotient tests have
sum at most its codimension. The projections of the prefix need not be
independent. The inputs below are the two dimension inequalities. -/
theorem choose {ι : Type*} (s : Finset ι) (r m u : ℝ) (moved : ι → ℝ)
    (hr : 0 < (s.card : ℝ))
    (hi : u ≤ r - (s.card : ℝ) * m + ∑ i ∈ s, moved i) :
    ∃ i ∈ s, m - (r-u) / s.card ≤ moved i := by
  by_contra! hc
  have hs : s.Nonempty := card_pos.mp (by exact_mod_cast hr)
  have hlt := sum_lt_sum_of_nonempty hs hc
  rw [sum_const, nsmul_eq_mul, mul_sub, mul_div_cancel₀ _ hr.ne'] at hlt
  linarith

/-- The displacement integral at threshold a is recovered from
the missing volume. K is the capacity of the other column at w.
The column has rank t, slopes at most -f and hence is zero below f.
For every w≥f+a the payoff recovers both the horizontal shift and
the entire loss of the other column at a. -/
theorem payoff {t f a loss w : ℝ} (K : ℝ → ℝ)
    (ht : 0 ≤ t) (hf : 0 ≤ f) (ha : 0 ≤ a)
    (hcap : ∀ x, K x ≤ t * max (x-f) 0)
    (hL : K (f+a) = t*a-loss)
    (hLip : ∀ x y, x ≤ y → K y - K x ≤ t*(y-x)) :
    K w ≤ t * max w 0 - (if f+a ≤ w then t*f+loss else 0) := by
  split
  · next h =>
      rw [max_eq_left ((add_nonneg hf ha).trans h)]
      linarith only [hL, hLip (f+a) w h]
  · rw [sub_zero]
    exact (hcap w).trans (mul_le_mul_of_nonneg_left
      (max_le_max (sub_le_self _ hf) le_rfl) ht)

theorem capacity {ι : Type*} (s : Finset ι) (wt width : ι → ℝ)
    (K : ℝ → ℝ) {t f a loss advance saved err drop : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ wt i)
    (ht : 0 ≤ t) (hf : 0 ≤ f) (ha : 0 ≤ a) (hl : 0 ≤ loss)
    (hcap : ∀ x, K x ≤ t * max (x-f) 0)
    (hL : K (f+a) = t*a-loss)
    (hLip : ∀ x y, x ≤ y → K y - K x ≤ t*(y-x))
    (hd : ∑ i ∈ s, wt i * max (width i) 0 = advance)
    (hs : saved ≤ ∑ i ∈ s, wt i * (if f+a ≤ width i then 1 else 0))
    (h : drop ≤ (∑ i ∈ s, wt i * K (width i)) + err) :
    drop ≤ t*advance - (t*f+loss)*saved + err := by
  have hp := mul_le_mul_of_nonneg_left hs (add_nonneg (mul_nonneg ht hf) hl)
  refine h.trans (add_le_add_left ?_ _)
  refine le_trans ?_ (sub_le_sub_left hp _)
  rw [← hd, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  have h' := mul_le_mul_of_nonneg_left (payoff (w := width i) K ht hf ha hcap hL hLip)
    (hw i hi)
  by_cases hcase : f+a ≤ width i <;> simp only [hcase, ↓reduceIte] at h' ⊢ <;> linarith only [h']

end Projection.PrefixChoice
