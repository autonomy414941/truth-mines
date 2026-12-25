module

public import TruthMines.Results.RamseyMultiplicity.NeighbourhoodBound
public import TruthMines.Results.RamseyMultiplicity.BlueCycle
import Mathlib.Algebra.Order.Ring.Pow

/-!
# An infinite family of quantitative gains over full-space sampling

Put n = t - 1. In the punctured neighbourhood in dimension 2t the first
red pivot is always nonradical. The remaining red count is bounded by the
full-space red count in dimension 2n. The blue count loses exactly one
step from the corresponding full-space recursion. At three positions
in each eight-step cycle this saving exceeds the normalization cost.
-/

@[expose] public section

namespace TruthMines.Results.RamseyMultiplicity

theorem puncturedRed_le (n : ℕ) (g u : ℚ) (hg : -d n ≤ g) (hs : g ≤ 0)
    (hu : 0 ≤ u) (hv : u ≤ g*g) :
    0 ≤ puncturedRed n g u ∧ puncturedRed n g u ≤ red n g := by
  induction n generalizing g u with
  | zero => simp [puncturedRed, red]
  | succ n ih =>
    have h := d_mono (show 1 ≤ n+1 by omega)
    rw [show d 1 = 1/2 by norm_num [d]] at h
    have hc : 0 ≤ 1+g-2*g*g := by nlinarith
    have hd := d_succ n
    obtain ⟨hl,hu'⟩ := ih g u (by linarith) hs hu hv
    obtain ⟨hl',hu''⟩ := ih (2*g) (2*u) (by linarith) (by linarith)
      (by linarith) (by nlinarith)
    rw [puncturedRed, red, mul_assoc ((2:ℚ)^(n+1)) g g]
    have hn : 0 ≤ g*g-u := by linarith
    have hp : 0 ≤ (2:ℚ)^(n+1) * (g*g) := mul_nonneg (by positivity) (mul_self_nonneg g)
    exact ⟨by positivity, add_le_add (mul_le_mul
      (mul_le_mul_of_nonneg_left (sub_le_self _ hu) (by positivity)) hu' hl hp)
      (mul_le_mul_of_nonneg_left hu'' hc)⟩

/-- The first red pivot and the first blue pair give the same mass.
The remaining puncture weight on the red side is half the radical mass. -/
theorem neighbourhood_eq (n : ℕ) (hn : 1 ≤ n) :
    neighbourhoodMass (n+1)^n * neighbourhoodRatio (n+1) (n+1) =
      (puncturedRed n (-d n) (d n*d n/2) + blue (n-1) (-1) (-d n)) / 2 := by
  have hp := neighbourhoodMass_pos (n+1) (by omega)
  have he : 2 * -d (n+1) = -d n := by rw [d_succ]; ring
  have hf : 1 + -d (n+1) - 2 * -d (n+1) * -d (n+1) = neighbourhoodMass (n+1) := by
    unfold neighbourhoodMass; ring
  have hb : blue (n+1) 1 (-d (n+1)) =
      neighbourhoodMass (n+1) * blue (n-1) (-1) (-d n) := by
    conv => lhs; arg 1; rw [show n+1 = n-1+2 by omega]
    rw [blue, mul_one, he, show pairs 1 (-d (n+1)) = neighbourhoodMass (n+1) by
      unfold pairs neighbourhoodMass; ring]
  unfold neighbourhoodRatio
  rw [hb, pow_succ, puncturedRed, hf, he, neg_mul_neg, sub_self, mul_zero,
    zero_mul, zero_add, show 2*(d (n+1)*d (n+1)) = d n*d n/2 by rw [d_succ]; ring]
  field_simp

/-- After normalization by one mass factor, the blue side has exactly
n - 1 steps. On the red side removing the origin only reduces the count. -/
theorem neighbourhood_compare (n : ℕ) (hn : 1 ≤ n) :
    neighbourhoodMass (n+1)^n * neighbourhoodRatio (n+1) (n+1) ≤
      (red n (-d n) + blue (n-1) (-1) (-d n)) / 2 := by
  rw [neighbourhood_eq n hn]
  have hd := d_pos n
  have hr := (puncturedRed_le n (-d n) (d n*d n/2) le_rfl (by linarith)
    (by positivity) (by nlinarith)).2
  linarith

private theorem scale_bound (n : ℕ) (hn : 17 ≤ n) :
    12 * (n : ℚ) ≤ 2^(n/2) := by
  have aux (k : ℕ) (hk : 8 ≤ k) : 12 * (2*(k : ℚ)+1) ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ, Nat.cast_succ]
      have : (8:ℚ) ≤ k := by exact_mod_cast hk
      linarith
  apply le_trans _ (aux (n/2) (by omega))
  gcongr
  exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)

theorem neighbourhoodMass_pow (n : ℕ) (hn : 1 ≤ n) :
    1 - n * d n ≤ neighbourhoodMass (n+1)^n ∧ neighbourhoodMass (n+1)^n ≤ 1 := by
  have hp := neighbourhoodMass_pos (n+1) (by omega)
  have he : 1 - d n ≤ neighbourhoodMass (n+1) ∧ neighbourhoodMass (n+1) ≤ 1 := by
    have h := d_mono (Nat.zero_le n)
    rw [show d 0 = 1 by norm_num [d]] at h
    unfold neighbourhoodMass
    rw [d_succ]
    constructor <;> nlinarith [d_pos n]
  refine ⟨?_, pow_le_one₀ hp.le he.2⟩
  have h := one_add_mul_le_pow (a := neighbourhoodMass (n+1)-1) (by linarith) n
  rw [show 1 + (neighbourhoodMass (n+1)-1) = neighbourhoodMass (n+1) by ring] at h
  linarith [mul_le_mul_of_nonneg_left he.1 (Nat.cast_nonneg (α := ℚ) n)]

private theorem half_scale (n : ℕ) : (2:ℚ)^(n/2) * d n = d ((n+1)/2) := by
  conv => lhs; rhs; arg 1; rw [show n = n/2 + (n+1)/2 by omega]
  unfold d
  rw [pow_add, ← mul_assoc, ← mul_pow]
  norm_num

private theorem blue_saving (n : ℕ) (hn : 17 ≤ n) (hc : 1 ≤ n%8 ∧ n%8 ≤ 3) :
    7/8 * d ((n+1)/2) ≤ blue n (-1) (-d n) - blue (n-1) (-1) (-d n) := by
  let j := n/8
  let i := n%8-1
  have hi : i ≤ 2 := by unfold i; omega
  have hn' : 8*j+i+1 = n := by unfold i j; omega
  have hx := d_pos n
  have he := half_scale n
  have hb : (16:ℚ)^j * d n ≤ 1/16 := by
    have le : (16:ℚ)^j ≤ 2^(n/2) := by
      rw [show (16:ℚ) = 2^4 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    apply (mul_le_mul_of_nonneg_right le hx.le).trans
    rw [he, show (1:ℚ)/16 = d 4 by norm_num [d]]
    exact d_mono (by omega)
  have hl := blue_cycle_bound j i hi (d n) hx.le (by linarith)
  have hs := blue_cycle_step j i hi (d n)
  rw [hn', show 8*j+i = n-1 by omega, he] at hs
  rw [show 8*j+i = n-1 by omega] at hl
  have hh : 7/8 ≤ blue (n-1) (-1) (-d n) := by linarith
  rw [hs]
  linarith only [mul_le_mul_of_nonneg_right hh (d_pos ((n+1)/2)).le]

/-- At every t ≥ 10 congruent to 2, 3 or 4 modulo 8, sampling from
the punctured neighbourhood saves more than one third of 2^(-⌊t/2⌋)
in the normalized factor compared to the full-space construction. -/
theorem neighbourhood_gain_proof (t : ℕ) (ht : 10 ≤ t) (hc : 2 ≤ t%8 ∧ t%8 ≤ 4) :
    neighbourhoodRatio t t + d (t/2)/3 < ratio (t-1) := by
  obtain _|n := t
  · omega
  rw [Nat.add_sub_cancel]
  have hc' : 1 ≤ n%8 ∧ n%8 ≤ 3 := by omega
  by_cases hn : n < 17
  · have : n = 9 ∨ n = 10 ∨ n = 11 := by omega
    rcases this with rfl|rfl|rfl <;> decide +kernel
  have hs := blue_saving n (by omega) hc'
  have he : 12 * (n:ℚ) * d n ≤ d ((n+1)/2) := by
    exact (mul_le_mul_of_nonneg_right (scale_bound n (by omega)) (d_pos n).le).trans_eq
      (half_scale n)
  have hm := neighbourhood_compare n (by omega)
  have h : neighbourhoodMass (n+1)^n * neighbourhoodRatio (n+1) (n+1) ≤
      ratio n - 7/16 * d ((n+1)/2) := by
    unfold ratio
    linarith only [hs, hm]
  obtain ⟨hl,hu⟩ := neighbourhoodMass_pow n (by omega)
  have hp := d_pos ((n+1)/2)
  have hr : ratio n ≤ 1 := by linarith [ratio_uniform n (by omega)]
  apply lt_of_mul_lt_mul_left _ (pow_nonneg (neighbourhoodMass_pos (n+1) (by omega)).le n)
  linarith only [hl, he, h, hp, mul_le_mul_of_nonneg_right hu hp.le,
    mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hr)]

end TruthMines.Results.RamseyMultiplicity
