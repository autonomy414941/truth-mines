module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinCap

/-!
# Rational upper intervals for the four-link test

All enclosures use the Wilson continued fractions. The depth is seven
for the restored coupling and twelve for the external field.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin

open SU2WilsonBessel

namespace Bounds

def a (b : ℚ) (j : ℕ) := (j+1:ℚ) * (normalizedRationalBounds b 7 j).1
def z (b : ℚ) (j : ℕ) := (j+1:ℚ) * (normalizedRationalBounds b 7 j).2

def m (b : ℚ) (j : ℕ) := (j+1:ℚ) * (normalizedRationalBounds (5*b) 12 j).2 ^ 4

def inner (b c : ℚ) (j : ℕ) :=
  max (c * z b (j+1) - (a b j + a b (j+2))/2)
    ((z b j + z b (j+2))/2 - c * a b (j+1))

def outer (b c : ℚ) (j : ℕ) :=
  max (c * z b (j+1) - a b j/2) (z b j/2 - c * a b (j+1))

def total (b c : ℚ) (k : ℕ) :=
  (normalizedRationalBounds b 7 1).2 - c +
    (∑ j ∈ Finset.range k, inner b c j * m b (j+1)) +
    outer b c k * m b (k+1) + z b (k+1) / 2 * m b (k+2) +
    4 * ((k+3:ℚ) * (b/2)^(k+2) / (k+2).factorial)

variable {b c : ℚ}

theorem pair (hb : 0 ≤ b) (j : ℕ) :
    (a b j : ℝ) ≤ coeff b j ∧ coeff b j ≤ (z b j : ℝ) := by
  have h := normalizedRatio_mem_rationalBounds hb 7 j
  unfold a z coeff
  push_cast
  exact ⟨mul_le_mul_of_nonneg_left h.1 (by positivity),
    mul_le_mul_of_nonneg_left h.2 (by positivity)⟩

theorem power (hb : 0 ≤ b) (j : ℕ) : momentCap b j ≤ (m b j : ℝ) := by
  have ht : 0 ≤ 5*b := by positivity
  have h := (normalizedRatio_mem_rationalBounds ht 12 j).2
  push_cast at h
  unfold momentCap m
  push_cast
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (normalizedRatio_nonneg j (by positivity)) h 4) (by positivity)

theorem bound_inner (hb : 0 ≤ b) (hc : 0 ≤ c) (j : ℕ) :
    |innerWeight b c j| ≤ (inner b c j : ℝ) := by
  have hc' : 0 ≤ (c : ℝ) := by exact_mod_cast hc
  have hi := pair hb j
  have ht := pair hb (j+2)
  have hl := mul_le_mul_of_nonneg_left (pair hb (j+1)).1 hc'
  have hr := mul_le_mul_of_nonneg_left (pair hb (j+1)).2 hc'
  unfold innerWeight inner
  rw [Rat.cast_max]
  apply abs_le.mpr
  constructor
  · rw [neg_le]
    apply le_trans _ (le_max_left _ _)
    push_cast
    linarith only [hi.1,ht.1,hr]
  · apply le_trans _ (le_max_right _ _)
    push_cast
    linarith only [hi.2,ht.2,hl]

theorem bound_outer (hb : 0 ≤ b) (hc : 0 ≤ c) (j : ℕ) :
    |outerWeight b c j| ≤ (outer b c j : ℝ) := by
  have hc' : 0 ≤ (c : ℝ) := by exact_mod_cast hc
  have hi := pair hb j
  have hl := mul_le_mul_of_nonneg_left (pair hb (j+1)).1 hc'
  have hr := mul_le_mul_of_nonneg_left (pair hb (j+1)).2 hc'
  unfold outerWeight outer
  rw [Rat.cast_max]
  apply abs_le.mpr
  constructor
  · rw [neg_le]
    apply le_trans _ (le_max_left _ _)
    push_cast
    linarith only [hi.1,hr]
  · apply le_trans _ (le_max_right _ _)
    push_cast
    linarith only [hi.2,hl]

theorem bound (hb : 0 ≤ b) (hc : 0 ≤ c) (k : ℕ) :
    score b c k ≤ (total b c k : ℝ) := by
  have hs (j : ℕ) : 0 ≤ momentCap b j := by unfold momentCap; positivity
  have aux {x y : ℝ} (h : |x| ≤ y) (j : ℕ) :
      |x| * momentCap b j ≤ y * (m b j : ℝ) :=
    mul_le_mul h (power hb _) (hs _) ((abs_nonneg x).trans h)
  have hb' : 0 ≤ (b : ℝ) := by exact_mod_cast hb
  have hz := (coeff_nonneg hb' (k+1)).trans (pair hb _).2
  unfold score total wilsonSpinMajorant
  push_cast
  refine add_le_add ?_ (by apply le_of_eq; ring)
  refine add_le_add ?_ (mul_le_mul (div_le_div_of_nonneg_right (pair hb _).2 (by norm_num))
    (power hb _) (hs _) (div_nonneg hz (by norm_num)))
  refine add_le_add ?_ (aux (bound_outer hb hc k) _)
  refine add_le_add (sub_le_sub_right (normalizedRatio_mem_rationalBounds hb 7 1).2 _) ?_
  exact Finset.sum_le_sum fun j _ => aux (bound_inner hb hc j) _

theorem certified (hb : 0 ≤ b) (hc : 0 ≤ c) {k : ℕ} (ht : total b c k ≤ 0) :
    score b c k ≤ 0 :=
  (bound hb hc k).trans (by exact_mod_cast ht)

end Bounds

end TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin
