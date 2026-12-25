module

public import TruthMines.Core.MeasureTheory.GaugeTheory.StaticCharge.HalfComparison
public import TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.GeometricBound

/-! # The static-charge comparison for every temporal size of a Wilson rectangle -/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.StaticCharge

open _root_.MeasureTheory SU2WilsonBessel
variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

private theorem rectangleMean_raw (β : ℝ) (x : Site4D L) (μ ν : Fin 4) (i j : ℕ) :
    rectangleMean β x μ ν i j =
      (wilsonExpectation 2 L β fun U => (rectangleHolonomy U x μ ν i j).1.trace.re) / 2 := by
  unfold rectangleMean halfTrace
  rw [← integral_wilsonMeasure, ← integral_wilsonMeasure, integral_div]

private theorem rectangleMean_zero (β : ℝ) (x : Site4D L) (μ ν : Fin 4) (j : ℕ) :
    rectangleMean β x μ ν 0 j = 1 := by
  unfold rectangleMean
  simp only [rectangleHolonomy_width_zero]
  rw [← integral_wilsonMeasure]
  norm_num [halfTrace, Matrix.trace, Fin.sum_univ_two]

private theorem rectangle_abs_logConvex {H : ℕ} (he : L 0 = 2*H) {β : ℝ} (hβ : 0 ≤ β)
    (x : Site4D L) {d : Fin 4} (hd : d ≠ 0) (J k : ℕ) (hk : k+2 ≤ H) :
    |rectangleMean β x 0 d (k+1) J|^2 ≤
      |rectangleMean β x 0 d k J| * |rectangleMean β x 0 d (k+2) J| := by
  have ev : Even (L 0) := ⟨H, by omega⟩
  have h := wilsonExpectation_rectangle_sq_le (N := 2) hβ hd.symm ev x J
    (a := k) (by omega)
  have h' : rectangleMean β x 0 d (k+1) J ^ 2 ≤
      rectangleMean β x 0 d k J * rectangleMean β x 0 d (k+2) J := by
    simp only [rectangleMean_raw]
    nlinarith only [h]
  rw [sq_abs, ← abs_mul]
  exact h'.trans (le_abs_self _)

/-- **Tomboulis–Yaffe, Appendix I.B, (A1.7)** in an integer-power form.
For all temporal sizes up to half of the temporal circumference, the single
contractible rectangle is bounded by the two fundamental winding traces. -/
theorem wilsonRectangle_staticCharge {H : ℕ} (he : L 0 = 2*H) {β : ℝ} (hβ : 0 ≤ β)
    (x : Site4D L) (hx : x 0 = 0) {d : Fin 4} (hd : d ≠ 0) (I J : ℕ) (hI : I ≤ H) :
    |rectangleMean β x 0 d I J|^(2*H) ≤ (4 * windingPair β 0 x (shiftSiteN x d J))^I := by
  let K := 4 * windingPair β 0 x (shiftSiteN x d J)
  have hhalf := wilsonRectangle_half_staticCharge he β x hx hd J
  have hK : 0 ≤ K := (sq_nonneg _).trans hhalf
  let s : ℝ := K ^ (((2*H : ℕ) : ℝ)⁻¹)
  have hs : 0 ≤ s := Real.rpow_nonneg hK _
  have hpow : s^(2*H) = K := Real.rpow_inv_natCast_pow hK (by have := NeZero.pos (L 0); omega)
  have hM : |rectangleMean β x 0 d H J| ≤ s^H := by
    apply (sq_le_sq₀ (abs_nonneg _) (pow_nonneg hs _)).mp
    rw [sq_abs, ← pow_mul, Nat.mul_comm H 2, hpow]
    exact hhalf
  have h0 : |rectangleMean β x 0 d 0 J| ≤ 1 := by simp [rectangleMean_zero]
  have hi := CenterFlux.geometric_bound hs (fun k _ => abs_nonneg (rectangleMean β x 0 d k J))
    (rectangle_abs_logConvex he hβ x hd J) h0 hM I hI
  calc
    _ ≤ (s^I)^(2*H) := pow_le_pow_left₀ (abs_nonneg _) hi _
    _ = (s^(2*H))^I := by rw [← pow_mul, ← pow_mul, Nat.mul_comm I]
    _ = _ := by rw [hpow]

end TruthMines.Core.MeasureTheory.GaugeTheory.StaticCharge
