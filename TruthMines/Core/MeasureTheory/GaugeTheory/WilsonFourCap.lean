module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonFourMoments

/-!
# An exterior-uniform moment cap for the original Wilson specification

A face-deleted integral over the full torus inherits the pointwise
conditional estimate. Magnetic frustration costs no comparison factor.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin

open _root_.MeasureTheory SU2WilsonBessel DirectionalPin WilsonGradient

variable {b : ℝ}

theorem Poles.cap_moment (Z : Poles b) (j : ℕ) :
    |Z.moment j| ≤ momentCap b j * Z.moment 0 := by
  have hc (i : Fin 4) : 0 ≤ Z.coeff j i := mul_nonneg (linkMass_pos (Z.nonneg i)).le
    (normalizedRatio_nonneg j (Z.nonneg i))
  have h0 (i : Fin 4) : 0 ≤ Z.coeff 0 i := mul_nonneg (linkMass_pos (Z.nonneg i)).le
    (normalizedRatio_nonneg 0 (Z.nonneg i))
  have hp : 0 ≤ Z.prodCoef j := by
    unfold prodCoef
    exact mul_nonneg Z.pos.le (mul_nonneg (hc 0) (mul_nonneg (hc 1) (mul_nonneg (hc 2) (hc 3))))
  let r := normalizedRatio j (5*b)
  have hb := (Z.nonneg 0).trans (Z.cap 0)
  have hr : 0 ≤ r := normalizedRatio_nonneg j hb
  have hu (i : Fin 4) : Z.coeff j i ≤ Z.coeff 0 i * r := by
    simp only [coeff,normalizedRatio_spin_zero,mul_one]
    exact mul_le_mul_of_nonneg_left
      (normalizedRatio_monoOn_nonneg j (Z.nonneg i) hb (Z.cap i)) (linkMass_pos (Z.nonneg i)).le
  have hZ := Z.pos
  have hh : Z.prodCoef j ≤ Z.prodCoef 0 * r^4 := by
    unfold prodCoef
    calc
      _ ≤ Z.scale * ((Z.coeff 0 0 * r) * ((Z.coeff 0 1 * r) * ((Z.coeff 0 2 * r) *
          (Z.coeff 0 3 * r)))) := by
        apply mul_le_mul_of_nonneg_left _ hZ.le
        exact mul_le_mul (hu 0) (mul_le_mul (hu 1)
          (mul_le_mul (hu 2) (hu 3) (hc 3) (mul_nonneg (h0 2) hr))
          (mul_nonneg (hc 2) (hc 3)) (mul_nonneg (h0 1) hr))
          (mul_nonneg (hc 1) (mul_nonneg (hc 2) (hc 3))) (mul_nonneg (h0 0) hr)
      _ = _ := by ring
  rw [Poles.eval_moment,Poles.eval_moment,spinCharacter_zero,mul_one,abs_mul,abs_of_nonneg hp]
  refine (mul_le_mul hh (abs_spinCharacter_le j Z.flux) (abs_nonneg _) (hp.trans hh)).trans_eq ?_
  change _ = (((j+1 : ℕ) : ℝ)*r^4)*_
  ring

variable {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

def obs (b : ℝ) (p : Plaquette4D L) (j : ℕ) : C(Config L,ℝ) :=
  ⟨fun U => (boltzmannWeight b U * erase b p U) * spinCharacter j (plaquetteHolonomy U p),
    ((continuous_boltzmannWeight _).mul (erase b p).continuous).mul
      ((spin_cont _).comp (continuous_plaquetteHolonomy p))⟩

theorem conditional (hL : ∀ d, 3 ≤ L d) (hb : 0 ≤ b) (p : Plaquette4D L) (U : Config L)
    (j : ℕ) : |four p (obs b p j) U| ≤ momentCap b j * four p (obs b p 0) U := by
  obtain ⟨Z,hZ⟩ := factor hL hb p U
  have he (k : ℕ) : four p (obs b p k) U = Z.moment k := by
    have h (x y z w : G) : obs b p k (fill p U x y z w) =
        Z.density x y z w * spinCharacter k (x*y*z⁻¹*w⁻¹) := by
      change (boltzmannWeight _ _ * erase _ _ _) * _ = _
      rw [← logDensity_exp,hZ,fill_face p (fun d => by have := hL d; omega)]
    rw [four_apply]
    simp_rw [h]
    rfl
  rw [he,he]
  exact Z.cap_moment j

theorem obs_expectation (b : ℝ) (p : Plaquette4D L) (j : ℕ) :
    deleted b p (character j) =
      (∫ U, four p (obs b p j) U ∂configHaar 2 L) / partitionFunction 2 L b := by
  rw [four_integral,deleted_exp,wilsonExpectation]
  congr 1
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun U => ?_
  exact (mul_comm _ _).trans (mul_assoc (boltzmannWeight b U) (erase b p U) _).symm

theorem moment_bound (hL : ∀ d, 3 ≤ L d) (hb : 0 ≤ b) (p : Plaquette4D L) (j : ℕ) :
    |deleted b p (character j)| ≤ momentCap b j * deleted b p (character 0) := by
  have hi (k : ℕ) : Integrable (four p (obs b p k)) (configHaar 2 L) :=
    (four p (obs b p k)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [obs_expectation,obs_expectation,abs_div,abs_of_pos (partitionFunction_pos 2 L b),← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (partitionFunction_pos _ _ _).le
  rw [← integral_const_mul]
  exact (abs_integral_le_integral_abs).trans
    (integral_mono (hi j).abs ((hi 0).const_mul _) (fun U => conditional hL hb p U j))

end TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin
