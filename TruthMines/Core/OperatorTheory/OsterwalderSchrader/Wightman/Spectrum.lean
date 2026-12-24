module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.StrongContinuity
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Genuine four-momentum spectrum of the reconstructed translations

Vanishing of full Wightman distribution tests outside the forward cone
passes first to all polynomial matrix coefficients and then, by a bounded
Fourier-tested operator, to arbitrary Hilbert vectors.
-/

@[expose] public section

set_option autoImplicit false

open scoped SchwartzMap FourierTransform Topology
open Filter Set MeasureTheory

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman

open Schwinger

variable {W : DistributionFamily} (d : Axioms W)

theorem combine_translate_suffix {m n : ℕ} (f : Test m) (g : Test n) (a : Euclidean4) :
    combineTests f (actTest (Poincare.translate a) n g) =
      suffixTranslation m n a (combineTests f g) := by
  ext x
  simp only [combineTests_apply, actTest_apply, suffixTranslation_apply,
    Poincare.inverse_apply, Poincare.translate, Lorentz.identity]
  have e₁ (i : Fin m) :
      (x - Fin.append (0 : Fin m → Euclidean4) (fun _ : Fin n => a)) (Fin.castAdd n i) =
        x (Fin.castAdd n i) := by simp [Fin.append_left]
  have e₂ (i : Fin n) :
      (x - Fin.append (0 : Fin m → Euclidean4) (fun _ : Fin n => a)) (Fin.natAdd m i) =
        x (Fin.natAdd m i) - a := by simp [Fin.append_right]
  simp [e₁, e₂]

theorem translated_word_coefficient (x y : Word) (a : Euclidean4) :
    inner ℂ (wordVector (positivity d) x : Hilbert (positivity d))
      (unitary d (Poincare.translate a) (wordVector (positivity d) y)) =
      W (x.degree+y.degree) (suffixTranslation x.degree y.degree a
        (combineTests x.adjoint.test y.test)) := by
  change inner ℂ (quantize (positivity d) (basis x))
    (unitary d (Poincare.translate a) (quantize (positivity d) (basis y))) = _
  rw [unitary_quantize, actPolynomial_basis, inner_quantize]
  simp only [basis, pair_single, star_one, one_mul, kernel, evaluate, Word.tensor, Word.act,
    combine_translate_suffix]
  rfl

private theorem translation_integrand_integrable (v : Hilbert (positivity d))
    (g : 𝓢(Euclidean4,ℂ)) :
    Integrable (fun a : Euclidean4 =>
      (𝓕 g) a • unitary d (Poincare.translate a) v) := by
  have hI : Integrable ((𝓕 g : 𝓢(Euclidean4,ℂ)) : Euclidean4 → ℂ) volume := (𝓕 g).integrable
  apply (hI.norm.mul_const ‖v‖).mono'
  · exact ((𝓕 g).continuous.smul (translation_unitary_continuous d v)).aestronglyMeasurable
  · exact ae_of_all _ (fun a => by rw [norm_smul, (unitary d (Poincare.translate a)).norm_map])

/-- Testing the joint translation representation by a Fourier test.
This is a genuine bounded operator for the physical Hilbert space, with
bound the L1 norm of the four-dimensional Fourier test. -/
def spectralIntegralLinear (g : 𝓢(Euclidean4,ℂ)) :
    Hilbert (positivity d) →ₗ[ℂ] Hilbert (positivity d) where
  toFun v := ∫ a : Euclidean4, (𝓕 g) a • unitary d (Poincare.translate a) v
  map_add' v w := by
    simp only [map_add, smul_add]
    exact integral_add (translation_integrand_integrable d v g)
      (translation_integrand_integrable d w g)
  map_smul' c v := by
    simp only [map_smul, smul_comm ((𝓕 g) _) c, integral_smul, RingHom.id_apply]

theorem spectralIntegral_bound (g : 𝓢(Euclidean4,ℂ)) (v : Hilbert (positivity d)) :
    ‖spectralIntegralLinear d g v‖ ≤ (∫ a : Euclidean4, ‖(𝓕 g) a‖) * ‖v‖ := by
  change ‖∫ a : Euclidean4, (𝓕 g) a • unitary d (Poincare.translate a) v‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [norm_smul, (unitary d _).norm_map, integral_mul_const]
  exact le_rfl

def spectralIntegral (g : 𝓢(Euclidean4,ℂ)) :
    Hilbert (positivity d) →L[ℂ] Hilbert (positivity d) :=
  (spectralIntegralLinear d g).mkContinuous _ (spectralIntegral_bound d g)

theorem spectralIntegral_coefficient (g : 𝓢(Euclidean4,ℂ)) (u v : Hilbert (positivity d)) :
    inner ℂ u (spectralIntegral d g v) =
      ∫ a : Euclidean4, inner ℂ u (unitary d (Poincare.translate a) v) * (𝓕 g) a := by
  change innerSL ℂ u (∫ a : Euclidean4, (𝓕 g) a • unitary d (Poincare.translate a) v) = _
  rw [← (innerSL ℂ u).integral_comp_comm (translation_integrand_integrable d v g)]
  apply integral_congr_ae
  filter_upwards with a
  simp [mul_comm]

theorem word_spectralIntegral_zero (g : 𝓢(Euclidean4,ℂ))
    (hg : tsupport (g : Euclidean4 → ℂ) ⊆ forwardConeᶜ) (x y : Word) :
    inner ℂ (wordVector (positivity d) x : Hilbert (positivity d))
      (spectralIntegral d g (wordVector (positivity d) y)) = 0 := by
  rw [spectralIntegral_coefficient]
  simp_rw [translated_word_coefficient]
  exact d.spectrum x.degree y.degree (combineTests x.adjoint.test y.test) g hg

/-- The reconstructed *joint four-dimensional* translation spectrum
satisfies the relativistic spectral condition on all Hilbert vectors. -/
theorem forward_spectrum (g : 𝓢(Euclidean4,ℂ))
    (hg : tsupport (g : Euclidean4 → ℂ) ⊆ forwardConeᶜ) :
    spectralIntegral d g = 0 := by
  have hword (y : Word) : spectralIntegral d g (wordVector (positivity d) y) = 0 := by
    let z := spectralIntegral d g (wordVector (positivity d) y)
    have hpoly (p : Polynomial) : inner ℂ (quantize (positivity d) p) z = 0 := by
      induction p using Finsupp.induction_linear with
      | zero => simp
      | add p q hp hq => rw [map_add, inner_add_left, hp, hq, add_zero]
      | single x a =>
          have e : Finsupp.single x a = a • basis x := by simp [basis]
          rw [e, map_smul, inner_smul_left]
          change star a * inner ℂ (wordVector (positivity d) x : Hilbert (positivity d)) z = 0
          rw [word_spectralIntegral_zero d g hg]
          ring
    have hz : inner ℂ z z = 0 :=
      (denseRange_quantize (positivity d)).induction_on
        (p := fun u => inner ℂ u z = 0) z
        (isClosed_eq (by fun_prop) continuous_const) hpoly
    exact (inner_self_eq_zero (𝕜 := ℂ)).mp hz
  ext v
  refine (denseRange_quantize (positivity d)).induction_on
    (p := fun v => spectralIntegral d g v = 0) v
    (isClosed_eq (spectralIntegral d g).continuous continuous_const) ?_
  intro p
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp,hq]
  | single x a =>
      have e : Finsupp.single x a = a • basis x := by simp [basis]
      rw [e, map_smul, map_smul]
      change a • spectralIntegral d g (wordVector (positivity d) x) = 0
      rw [hword, smul_zero]

theorem forward_spectrum_matrix_coefficient (g : 𝓢(Euclidean4,ℂ))
    (hg : tsupport (g : Euclidean4 → ℂ) ⊆ forwardConeᶜ)
    (u v : Hilbert (positivity d)) :
    ∫ a : Euclidean4, inner ℂ u (unitary d (Poincare.translate a) v) * (𝓕 g) a = 0 := by
  rw [← spectralIntegral_coefficient, forward_spectrum d g hg, zero_apply,
    inner_zero_right]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
