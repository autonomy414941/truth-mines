module

public import TruthMines.Results.MahlerExponent.Fit

/-!
# Agreement on a prefix bounds the separation between two fits
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerExponent
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter


private theorem parallelogram (x y : ℂ) :
    ‖x+y‖^2 + ‖x-y‖^2 = 2*‖x‖^2 + 2*‖y‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

theorem loss_sum (L : ℝ) (n : ℕ) (b c x y : Series) :
    loss L n (b+c) (x+y) + loss L n (b-c) (x-y) =
      2 * loss L n b x + 2 * loss L n c y := by
  have he : energy n (b+c) + energy n (b-c) = 2*energy n b + 2*energy n c := by
    simp only [energy, mul_sum, ← sum_add_distrib, map_add, map_sub, parallelogram]
  have hm : mass n (x+y) + mass n (x-y) = 2*mass n x + 2*mass n y := by
    simp only [mass, mul_sum, ← sum_add_distrib, map_add, map_sub, ← add_div,
      ← mul_div_assoc, parallelogram]
  unfold loss
  linear_combination L * he + hm

variable {L : ℝ} {k : ℕ} {u v b c : Series}

theorem prefix_midpoint (hL : 0 ≤ L) (hp : ZeroBelow (k+1) (u-v))
    (hb : constantCoeff b = 1) (hc : constantCoeff c = 1) :
    4 * best L k u ≤ loss L (k+1) (b+c) (b*u+c*v) := by
  have he : mass k ((b+c)*u) = mass k (b*u+c*v) := by
    unfold mass
    refine sum_congr rfl fun j hj => ?_
    rw [add_mul, map_add, map_add, prefix_mul hp c j (Nat.le_of_lt_succ (mem_range.mp hj))]
  have hh : constantCoeff (C (2 : ℂ)⁻¹ * (b+c)) = 1 := by
    simp [hb, hc]; norm_num
  have hl := best_le hL k u hh
  rw [loss, mul_assoc, mass_C_mul, energy_C_mul, norm_inv, Complex.norm_two, he] at hl
  refine le_trans ?_ (loss_mono hL (Nat.le_succ k) (b+c) (b*u+c*v))
  unfold loss
  linarith

theorem loss_difference (hL : 0 ≤ L) (hp : ZeroBelow (k+1) (u-v))
    (hb : constantCoeff b = 1) (hc : constantCoeff c = 1)
    (hu : loss L (k+1) b (b*u) ≤ best L (k+1) u + 1)
    (hv : loss L (k+1) c (c*v) ≤ best L (k+1) v + 1) :
    loss L (k+1) (b-c) (b*u-c*v) ≤ 2*(charge L k u + charge L k v) := by
  have hh := prefix_midpoint hL hp hb hc
  have he := loss_sum L (k+1) b c (b*u) (c*v)
  unfold charge
  linarith [best_eq hp L]

end TruthMines.Results.MahlerExponent
