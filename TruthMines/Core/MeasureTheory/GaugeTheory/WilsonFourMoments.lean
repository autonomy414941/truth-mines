module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonFourFactor
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinTranslate

/-!
# Exact conditional moments around a deleted Wilson face

The two reversed links insert inverse poles. The trace of the resulting
product retains the frustration of all four fields.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin.Poles

open _root_.MeasureTheory SU2WilsonBessel DirectionalPin

variable {b : ℝ} (Z : Poles b)

def coeff (j : ℕ) (i : Fin 4) := linkMass (Z.rad i) * normalizedRatio j (Z.rad i)

theorem forward (j : ℕ) (i : Fin 4) (A B : G) :
    (∫ x, Z.link i x * spinCharacter j (A*x*B) ∂sunHaar 2) =
      Z.coeff j i * spinCharacter j (A * Z.center i * B) := by
  have h (x : G) : spinCharacter j (A*x*B) = spinCharacter j (x*(B*A)) := by
    rw [mul_assoc,spin_comm j A,mul_assoc]
  simp_rw [h]
  exact spin_pole (Z.nonneg i) _ _ _

theorem backward (j : ℕ) (i : Fin 4) (A B : G) :
    (∫ x, Z.link i x * spinCharacter j (A*x⁻¹*B) ∂sunHaar 2) =
      Z.coeff j i * spinCharacter j (A * (Z.center i)⁻¹ * B) := by
  have h (x : G) : spinCharacter j (A*x⁻¹*B) = spinCharacter j (B⁻¹*x*A⁻¹) := by
    rw [← spin_inv j (A*x⁻¹*B),mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc]
  simp_rw [h]
  exact Z.forward j i _ _

def prodCoef (j : ℕ) := Z.scale * (Z.coeff j 0 * (Z.coeff j 1 * (Z.coeff j 2 * Z.coeff j 3)))

def flux := Z.center 0 * Z.center 1 * (Z.center 2)⁻¹ * (Z.center 3)⁻¹

def moment (j : ℕ) := ∫ x, ∫ y, ∫ z, ∫ w, Z.density x y z w *
  spinCharacter j (x*y*z⁻¹*w⁻¹) ∂sunHaar 2 ∂sunHaar 2 ∂sunHaar 2 ∂sunHaar 2

theorem eval_moment (j : ℕ) : Z.moment j = Z.prodCoef j * spinCharacter j Z.flux := by
  have h3 (x y z : G) :
      (∫ w, Z.density x y z w * spinCharacter j (x*y*z⁻¹*w⁻¹) ∂sunHaar 2) =
        (Z.scale * (Z.link 0 x * (Z.link 1 y *
          (Z.link 2 z * spinCharacter j (x*y*z⁻¹*(Z.center 3)⁻¹))))) * Z.coeff j 3 := by
    have h := Z.backward j 3 (x*y*z⁻¹) 1
    simp only [mul_one,mul_assoc] at h
    simp only [density,mul_assoc,integral_const_mul,h]
    ring
  have h2 (x y : G) :
      (∫ z, Z.scale * (Z.link 0 x * (Z.link 1 y *
          (Z.link 2 z * spinCharacter j (x*y*z⁻¹*(Z.center 3)⁻¹)))) ∂sunHaar 2) =
        (Z.scale * (Z.link 0 x * (Z.link 1 y *
          spinCharacter j (x*y*(Z.center 2)⁻¹*(Z.center 3)⁻¹)))) * Z.coeff j 2 := by
    rw [integral_const_mul,integral_const_mul,integral_const_mul,backward]
    ring
  have h1 (x : G) :
      (∫ y, Z.scale * (Z.link 0 x * (Z.link 1 y *
          spinCharacter j (x*y*(Z.center 2)⁻¹*(Z.center 3)⁻¹))) ∂sunHaar 2) =
        (Z.scale * (Z.link 0 x *
          spinCharacter j (x*Z.center 1*(Z.center 2)⁻¹*(Z.center 3)⁻¹))) * Z.coeff j 1 := by
    simp_rw [mul_assoc _ (Z.center 2)⁻¹ (Z.center 3)⁻¹]
    rw [integral_const_mul,integral_const_mul,forward]
    ring
  have h0 :
      (∫ x, Z.scale * (Z.link 0 x *
          spinCharacter j (x*Z.center 1*(Z.center 2)⁻¹*(Z.center 3)⁻¹)) ∂sunHaar 2) =
        Z.scale * (Z.coeff j 0 * spinCharacter j Z.flux) := by
    unfold flux
    simp_rw [mul_assoc _ (Z.center 2)⁻¹ (Z.center 3)⁻¹]
    rw [integral_const_mul]
    congr 1
    simpa only [one_mul,mul_assoc] using Z.forward j 0 1 (Z.center 1 * ((Z.center 2)⁻¹*(Z.center 3)⁻¹))
  unfold moment
  simp_rw [h3,integral_mul_const,h2,integral_mul_const,h1,integral_mul_const,h0]
  unfold prodCoef
  ring

end TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin.Poles
