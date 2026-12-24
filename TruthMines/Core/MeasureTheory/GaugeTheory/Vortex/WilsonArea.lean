module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Vortex.FiniteCondensation
public import TruthMines.Core.MeasureTheory.GaugeTheory.StaticCharge.ElectricRectangles

/-! # From uniform electric-sector suppression to actual single Wilson rectangles -/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex

open StaticCharge
variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- The center electric-sector projector has nonnegative expectation on an
even separation torus. No smallness of the coupling is needed for this sign. -/
theorem electricFlux_nonneg_even {M : ℕ} (hs : L 0 = 2*M) (β : ℝ)
    (d : Fin 4) (hd : d ≠ 0) (v : ZMod (L d)) : 0 ≤ electricFlux (L := L) β d v := by
  have h := electricFlux_boundary_sq hs β d hd v (fun _ => 0) continuous_const
    (by simp) (by simp) (by simp) (by simp)
  exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h) (by norm_num : (0:ℝ) < 4)

/-- Quantitative strong-coupling comparison for all contractible normalized
fundamental Wilson rectangles of allowed sizes, without a hypothesis on
the unknown twisted partition function. -/
theorem wilsonRectangle_strongCoupling {d : Fin 4} (hd : d ≠ 0) {H M : ℕ}
    (ht : L d = 2*H) (hs : L 0 = 2*M) {β : ℝ} (hβ : 0 ≤ β) (x : Site4D L)
    (I J : ℕ) (hI : I ≤ H) (hJ : J ≤ M) :
    |rectangleMean β x d 0 I J|^((2*H)*(2*M)) ≤
      4^(I*(2*M)) * (2 * (transverseArea L d : ℝ) *
        (400*(Real.exp (2*β)-1))^((2*H)*(2*M)))^(I*J) := by
  have h := wilsonRectangle_electricFlux hd ht hs hβ x I J hI hJ
  have he := electricFlux_le_area_rate hβ d hd (0 : ZMod (L d))
  rw [show L d*L 0 = (2*H)*(2*M) by rw [ht,hs]] at he
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (mul_nonneg (by norm_num) (electricFlux_nonneg_even hs β d hd 0))
  linarith

/-- For a rectangle with both sides half of their periods the fourth
power of its actual mean is bounded by a transverse-area prefactor times
the full normal-area exponential. This exhibits an explicit positive
area-decay rate as soon as `400*(exp(2β)-1)<1` and transverse volumes grow
subexponentially in normal area. -/
theorem halfRectangle_area_law {d : Fin 4} (hd : d ≠ 0) {H M : ℕ}
    (ht : L d = 2*H) (hs : L 0 = 2*M) {β : ℝ} (hβ : 0 ≤ β) (x : Site4D L) :
    |rectangleMean β x d 0 H M|^4 ≤
      32*(transverseArea L d : ℝ)*(400*(Real.exp (2*β)-1))^((2*H)*(2*M)) := by
  let B := (transverseArea L d : ℝ)*(400*(Real.exp (2*β)-1))^((2*H)*(2*M))
  have he := wilsonRectangle_strongCoupling hd ht hs hβ x H M le_rfl le_rfl
  have hM : M ≠ 0 := by intro h; exact (NeZero.ne (L 0)) (by simp [hs,h])
  have hH : H ≠ 0 := by intro h; exact (NeZero.ne (L d)) (by simp [ht,h])
  have hB : 0 ≤ B := mul_nonneg (by positivity) (pow_nonneg
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.one_le_exp (by linarith)))) _)
  have hh : (|rectangleMean β x d 0 H M|^4)^(H*M) ≤ (32*B)^(H*M) := by
    rw [← pow_mul, show 4*(H*M) = (2*H)*(2*M) by ring]
    convert he using 1
    rw [show (32:ℝ)*B = 4^2*(2*B) by ring, mul_pow, ← pow_mul,
      show 2*(H*M)=H*(2*M) by ring]
    simp only [B, mul_assoc]
  have h := le_of_pow_le_pow_left₀ (Nat.mul_ne_zero hH hM) (by positivity : 0 ≤ 32*B) hh
  simpa only [B, mul_assoc] using h

end TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex
