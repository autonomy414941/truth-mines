module

public import TruthMines.Results.SpinTransport.Increment
public import TruthMines.Results.SpinTransport.Overlap

/-!
# The two length scales and the time scale

Write `m = b^12`, `l = b^8` and `T = b^10`. Overlap has order `b^28`.
With diffusive fluctuations enlarged by the factor `gain r`, a time increment
of the probe costs at most `2 (gain r) b^6 √t`, and the test costs at most
`8 b^21 √t`. Thus the product divided by time is smaller than the overlap
by a factor proportional to the logarithm of `b`.
-/

open Matrix Finset
@[expose] public noncomputable section
namespace TruthMines.Results.SpinTransport
open Axis

variable {n p m l r : ℕ} {b t w : ℝ}

theorem scale_overlap (h : p+6*m < n) (h₁ : 0 < m) (h₂ : l ≤ m)
    (hb : 2^30 ≤ b) (hm : (m:ℝ) = b^12) (hl : (l:ℝ) = b^8) :
    b^28/2 ≤ pair (rate (generator n) (probe n p m)) (test n p m l) := by
  apply le_trans _ (overlap h h₁ h₂)
  rw [hm, hl]
  have hb' : 1 ≤ b := by linarith
  have he : b^16 ≤ b^24 := pow_le_pow_right₀ hb' (by norm_num)
  have he' : 6*b^24 ≤ b^28 := by
    have hc : 6 ≤ b^4 := by
      exact (by linarith : 6 ≤ b).trans (le_self_pow₀ hb' (by norm_num))
    exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ b^24)).trans_eq (by ring)
  linarith only [he, he']

theorem scale_test (h : p+6*m < n) (h₁ : 0 < m) (h₂ : l ≤ m)
    (hb : 2^30 ≤ b) (hm : (m:ℝ) = b^12) (hl : (l:ℝ) = b^8) :
    size (test n p m l) ≤ 4*b^26 := by
  refine (test_size h₁ (by omega : p+2*m+l < n)).trans_eq ?_
  rw [hm, hl, show b^12*b^8 = (b^10)^2 by ring, Real.sqrt_sq (by positivity)]
  ring

theorem scale_rate (h : p+6*m < n) (hm : (m:ℝ) = b^12) :
    size (rate (generator n) (probe n p m)) ≤ 8*b^6 := by
  have hh : Real.sqrt ((3*m:ℕ):ℝ) ≤ 2*b^6 := by
    apply Real.sqrt_le_iff.mpr
    rw [Nat.cast_mul, hm, Nat.cast_ofNat]
    exact ⟨by positivity, by nlinarith [show 0 ≤ b^12 by positivity]⟩
  exact (box_rate_size z (by omega : p+3*m+3*m < n)).trans
    ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))

theorem scale_step (h : p+6*m < n) (h₁ : 0 < m) (h₂ : l ≤ m) (h₃ : 0 < l)
    (hr : 100 ≤ r) (he : b = 2^r) (hm : (m:ℝ) = b^12) (hl : (l:ℝ) = b^8)
    (ht : 0 < t) (ht' : t ≤ w^2) (hw : 1 ≤ w) (hw' : w ≤ b^5)
    (hq : Quiet n p m l r b t w) :
    size (step (generator n) t (test n p m l)) ≤ 8*b^21*w := by
  have hw0 : 0 < w := by linarith
  refine (test_step (by omega) h₁ h₃ hr he hm hl ht hw hq).trans ?_
  have hwt : t ≤ b^5*w := ht'.trans (by rw [pow_two]; gcongr)
  refine (add_le_add (mul_le_mul_of_nonneg_left hwt
    (show 0 ≤ 6*b^16 by positivity)) le_rfl).trans_eq ?_
  ring

theorem scale_short (h : p+6*m < n) (h₂ : l ≤ m)
    (hr : 100 ≤ r) (hl : (l:ℝ) = b^8) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Quiet n p m l r b t 1 := by
  intro c q k _ hk _
  refine (box_step_size c (by omega : q+k+l < n) ht.1).trans ?_
  rw [hl, show b^8 = (b^4)^2 by ring, Real.sqrt_sq (by positivity), mul_one]
  calc
    _ ≤ 1 * (4 * b^4) := by gcongr; exact ht.2.le
    _ ≤ 1 * (gain r * b^4) := by gcongr; exact gain_large hr
    _ = _ := by ring

/-- A common diffusion bound on all compact ramps in the window. -/
def Slow (n p m : ℕ) (b t : ℝ) : Prop :=
  ∀ (c : Axis) (q k l : ℕ), p ≤ q → q+k+l ≤ p+6*m → 0 < l →
    size (step (generator n) t (box n c q k l)) ^ 2 ≤ b^2 * t * l

theorem Slow.quiet (hs : Slow n p m (gain r) t) (h₂ : l ≤ m) (h₃ : 0 < l)
    (hr : 100 ≤ r) (hl : (l:ℝ) = b^8) (ht : 0 < t) :
    Quiet n p m l r b t (Real.sqrt t) := by
  have hg : 0 < gain r := by linarith [gain_large hr]
  intro c q k hq hk _
  apply le_of_sq_le_sq _ (by positivity)
  exact (hs c q k l hq (by omega) h₃).trans_eq (by
    rw [mul_pow, Real.sq_sqrt ht.le, hl]; ring)

theorem Slow.probe_step (hs : Slow n p m (gain r) t) (h₁ : 0 < m) (hr : 100 ≤ r)
    (hm : (m:ℝ) = b^12) (ht : 0 < t) :
    size (step (generator n) t (probe n p m)) ≤ 2*gain r*b^6 * Real.sqrt t := by
  have hg : 0 < gain r := by linarith [gain_large hr]
  apply le_of_sq_le_sq _ (by positivity)
  refine (hs z p (3*m) (3*m) le_rfl (by omega) (by omega)).trans ?_
  rw [mul_pow, Real.sq_sqrt ht.le, Nat.cast_mul, Nat.cast_ofNat, hm]
  linarith only [show 0 ≤ (gain r)^2*b^12*t by positivity]

end TruthMines.Results.SpinTransport
