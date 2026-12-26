module

public import TruthMines.Results.ZarankiewiczExtremalBounds.HalfOrderWindow

/-!
# Interpolation across the end of the half-order window

Retaining the high counts in both the unshifted and singly shifted
bounds and eliminating them gives a gain of at most `2r` at
`2s = q+r`, for `0 ≤ r ≤ 4` and `q ≥ 66`.
-/

@[expose] public section

namespace TruthMines.Results.ZarankiewiczExtremalBounds

open SignedIncidence

private theorem round_gain {r A N E b : ℤ} (hr : 0 ≤ r) (hb : r ≤ b)
    (hA : 0 < A) (hN : N*b < A*(2*b+1)) (h : A*E ≤ N*r) : E ≤ 2*r := by
  by_cases hz : r = 0
  · subst r
    rw [mul_zero] at h
    exact le_of_mul_le_mul_left (by simpa using h) hA
  have hh : N*r < A*(2*r+1) := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ b by omega)
    linarith only [mul_lt_mul_of_pos_right hN (show 0 < r by omega),
      mul_nonneg hA.le (sub_nonneg.mpr hb)]
  have he := lt_of_mul_lt_mul_left (h.trans_lt hh) hA.le
  omega

/-- At the next two integer orders the gain over the regular weight is
at most 4 and 8 for even `q`, or 2 and 6 for odd `q`. -/
theorem zarankiewicz_beyond_half {q n s r : ℕ} (hq : 66 ≤ q) (hr : r ≤ 4)
    (hs : 2*s = q+r) (hn : n = q^2+q+1+s) :
    ZarankiewiczRectangleFreeUpper n ((q+1)*n + 2*r) := by
  intro M hM
  by_contra! hbig
  let a : ℤ := ((q : ℤ)+1)/2
  have ha : 33 ≤ a := by omega
  have hw : (q+1)*n + (2*r+1) ≤ totalOnes M := by omega
  have h₀ := gain hM hn hw (a := a) (t := 0) (by omega) (by omega) (by omega) (by omega)
  have h₁ := gain hM hn hw (a := a) (t := 1) (by omega) (by omega) (by omega) (by omega)
  let A := (2*a+q)*price q a 1
  have hA : 0 < A := mul_pos (by omega) (mul_pos (by omega) (by omega))
  have hs' : (q : ℤ)-2*s = -(r : ℤ) := by omega
  rw [hs'] at h₀ h₁
  have hh : 0 ≤ 2*a+q-a*r := by
    rcases (show (r : ℤ) ≤ 3 ∨ r = 4 by omega) with h | h
    · have := mul_le_mul_of_nonneg_left h (show 0 ≤ a by omega)
      omega
    · rw [h]
      push_cast
      omega
  have h : A*(2*(r : ℤ)+1) ≤ (2*n*a)*r := by
    have hp : price q a 1 ≤ price q a 0 := by unfold price; linarith
    have h₀' := mul_le_mul_of_nonneg_left h₀ hh
    have h₁' := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ a*r from mul_nonneg (by omega) (by omega))
    push_cast at h₀' h₁'
    unfold A
    linarith only [h₀', h₁', mul_nonneg hh (mul_nonneg (sub_nonneg.mpr hp)
      (show 0 ≤ 2*(r : ℤ)+1 by omega))]
  have hn' : (n : ℤ) = (q : ℤ)^2+q+1+s := by exact_mod_cast hn
  suffices 2*(r : ℤ)+1 ≤ 2*r by omega
  rcases (show (q : ℤ) = 2*a ∨ (q : ℤ) = 2*a-1 by omega) with he | ho
  · apply round_gain (by omega) (show (r : ℤ) ≤ 4 by omega) hA _ h
    unfold A price
    rw [hn', he]
    linarith only [mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ a+2-s by omega),
      mul_nonneg (show 0 ≤ a-33 by omega) (sq_nonneg a), ha]
  · apply round_gain (by omega) (show (r : ℤ) ≤ 3 by omega) hA _ h
    unfold A price
    rw [hn', ho]
    linarith only [mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ a+1-s by omega),
      mul_nonneg (show 0 ≤ 4*a-113 by omega) (sq_nonneg a), ha]

end TruthMines.Results.ZarankiewiczExtremalBounds
