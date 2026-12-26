module

public import TruthMines.Results.MahlerExponent.Midpoint

/-!
# The coefficient of a determinant and the cost of a new discrepancy
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerExponent
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter


variable {L T : ℝ} {d n k : ℕ} {u v : Series}

theorem determinant_bound (hL : 0 ≤ L) (n : ℕ) (b c x y : Series) :
    L * ‖coeff n (b*y-c*x)‖^2 ≤
      2 * (n+1:ℝ) * loss L n b x * loss L n c y := by
  have hh : ‖coeff n (b*y-c*x)‖^2 ≤ 2*(energy n b * energy n y) +
      2*(energy n c * energy n x) := by
    rw [map_sub]
    have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
      (norm_sub_le (coeff n (b*y)) (coeff n (c*x)))
    nlinarith only [h, coeff_mul_bound (le_refl n) b y, coeff_mul_bound (le_refl n) c x,
      sq_nonneg (‖coeff n (b*y)‖ - ‖coeff n (c*x)‖)]
  have he : L * (energy n b * mass n y + energy n c * mass n x) ≤
      loss L n b x * loss L n c y := by
    unfold loss
    nlinarith only [mul_nonneg (mass_nonneg n x) (mass_nonneg n y),
      mul_nonneg (sq_nonneg L) (mul_nonneg (energy_nonneg n b) (energy_nonneg n c))]
  have hh' := hh.trans (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (energy_le n y)
      (energy_nonneg n b)) (by norm_num))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (energy_le n x)
      (energy_nonneg n c)) (by norm_num)))
  linarith only [mul_le_mul_of_nonneg_left hh' hL, mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 2 * (n+1:ℝ))]

theorem discrepancy (hL : 1 ≤ L) (ht : 1 ≤ T) (hk : k+1 ≤ d)
    (hp : ZeroBelow (k+1) (u-v)) (hu : best L d u ≤ 2*T^2*L) :
    ‖coeff (k+1) (u-v)‖^2 ≤
      24 * (k+1:ℝ) * T^2 * (charge L k u + charge L k v) := by
  have hL0 := zero_lt_one.trans_le hL
  obtain ⟨b,hb,hb'⟩ := near_best L (k+1) u
  obtain ⟨c,hc,hc'⟩ := near_best L (k+1) v
  have hu' : loss L (k+1) b (b*u) ≤ 3*T^2*L := by
    have hh := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht (n := 2)) hL
    linarith only [hb', (best_mono hL0.le hk u).trans hu, hh]
  have hs := loss_difference hL0.le hp hb hc hb' hc'
  have he := determinant_bound hL0.le (k+1) (b-c) b (b*u-c*v) (b*u)
  rw [show (b-c)*(b*u)-b*(b*u-c*v) = (u-v)*(-(b*c)) by ring,
    hp.nth, map_neg, map_mul, hb, hc, one_mul, norm_mul, norm_neg, norm_one, mul_one] at he
  apply le_of_mul_le_mul_left _ hL0
  have hcu := charge_pos hL0.le k u
  have hcv := charge_pos hL0.le k v
  refine he.trans ?_
  calc
    _ ≤ 2 * (2*(k+1:ℝ)) * (2*(charge L k u + charge L k v)) * (3*T^2*L) := by
      have := loss_nonneg hL0.le (k+1) (b-c) (b*u-c*v)
      have := loss_nonneg hL0.le (k+1) b (b*u)
      gcongr
      push_cast
      linarith
    _ = _ := by ring

end TruthMines.Results.MahlerExponent
