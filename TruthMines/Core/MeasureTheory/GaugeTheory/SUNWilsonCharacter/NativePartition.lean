module

import TruthMines.Core.Analysis.FiniteProductSum

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWilsonCharacter.UniformExpansion
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinFoam.PlaquetteContraction
public import TruthMines.Core.MeasureTheory.GaugeTheory.PlaquetteIncidence

/-! # Exact Wilson character synthesis and link-projector partition at every N

The native Wilson action has an additive β per face. Its relative
Boltzmann kernel is therefore obtained by multiplying the exact
Drouffe–Zuber coefficients by exp(-β). The already verified generic
link invariant-projector contraction of Oeckl–Pfeiffer (2001), eq. (3.8),
then gives the full finite-lattice partition series over all actual
irreducible labels. No continuum or mass-gap assertion.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix ComplexOrder
open Finset MeasureTheory
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWilsonCharacter

open SUNWeylIntegration SUNWeylCharacter CompactGraph CompactHarmonic WilsonGradient
variable {N : ℕ}

/-- The native shifted face coefficient, equal to exp(-β) times the
absolutely convergent Toeplitz sum. -/
def nativeCoefficient (hN : 0<N) (β : ℝ) (k : AlternantIndex N) : ℂ :=
  (Real.exp (-β):ℂ)*wilsonCoefficient hN β k

theorem nativeCoefficient_nonneg (hN : 0<N) (β : ℝ) (hβ : 0≤β) (k : AlternantIndex N) :
    0 ≤ nativeCoefficient hN β k :=
  mul_nonneg (RCLike.ofReal_nonneg.2 (Real.exp_pos _).le) (wilsonCoefficient_nonneg hN β hβ k)

/-- The native shifted coefficient is evaluated by the full integer sector sum. -/
theorem nativeCoefficient_eq_toeplitz (hN : 0<N) (β : ℝ) (k : AlternantIndex N) :
    HasSum (fun q => (Real.exp (-β):ℂ)*toeplitzSector β k q) (nativeCoefficient hN β k) :=
  ((wilson_coefficient_toeplitz hN β k).1).mul_left _

theorem hasSum_nativeWeight (hN : 0<N) (β : ℝ) (hβ : 0≤β) (g : SUN N) :
    HasSum (fun k : AlternantIndex N => nativeCoefficient hN β k *
      irrepCharacter (weylIrrepEquiv hN k) g) (wilsonWeight β g) := by
  have h := (ContinuousMap.evalCLM ℂ g).hasSum (hasSum_wilson_character hN β hβ)
  simpa only [ContinuousMap.evalCLM_apply,nativeCoefficient,wilsonWeight,ContinuousMap.smul_apply,smul_eq_mul,mul_assoc] using
    h.mul_left (Real.exp (-β):ℂ)

/-- Dimension-weighted native coefficients sum to one. -/
theorem hasSum_nativeDimension (hN : 0<N) (β : ℝ) (hβ : 0≤β) :
    HasSum (fun k : AlternantIndex N =>
      nativeCoefficient hN β k * ((weylIrrepEquiv hN k).dimension:ℂ)) 1 := by
  have h := (hasSum_wilson_dimension_coeff hN β hβ).mul_left (Real.exp (-β):ℂ)
  rw [← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero,Complex.ofReal_one] at h
  convert h using 1
  funext k
  unfold nativeCoefficient
  ring

private theorem nativeMajorant_summable (hN : 0<N) (β : ℝ) (hβ : 0≤β) :
    Summable (fun k : AlternantIndex N => ‖nativeCoefficient hN β k‖ *
      ((weylIrrepEquiv hN k).dimension:ℝ)) := by
  have hs := (hasSum_nativeDimension hN β hβ).summable
  apply (Complex.reCLM.hasSum hs.hasSum).summable.congr
  intro k
  have hre : (nativeCoefficient hN β k).re = ‖nativeCoefficient hN β k‖ := by
    rw [← Complex.ofReal_re (‖nativeCoefficient hN β k‖),
      ← Complex.eq_coe_norm_of_nonneg (nativeCoefficient_nonneg hN β hβ k)]
  change (nativeCoefficient hN β k * ((weylIrrepEquiv hN k).dimension:ℂ)).re = _
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,mul_zero,sub_zero,hre]


instance (N : ℕ) : Countable (AlternantIndex N) :=
  Function.Injective.countable (f := AlternantIndex.exp) fun _ _ h => AlternantIndex.ext h

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- The native Wilson Boltzmann weight is exactly the product of the
one-face weights, including thin periodic tori. -/
theorem boltzmannWeight_eq_nativeProduct (β : ℝ) (U : GaugeConfig N L) :
    (boltzmannWeight β U:ℂ) = ∏ p : Plaquette4D L, wilsonWeight β (plaquetteHolonomy U p) := by
  simp_rw [wilsonWeight_apply,← Complex.ofReal_prod,← Real.exp_sum,boltzmannWeight,wilsonAction]
  congr 2
  rw [← Finset.mul_sum]
  ring

private def coloringTerm (hN : 0<N) (β : ℝ) (k : Plaquette4D L → AlternantIndex N)
    (U : GaugeConfig N L) : ℂ :=
  ∏ p, nativeCoefficient hN β (k p) * irrepCharacter (weylIrrepEquiv hN (k p)) (plaquetteHolonomy U p)

/-- Exact finite link-projector contraction, without any residual
integration over gauge fields. -/
def nativeFoamTerm (hN : 0<N) (β : ℝ) (k : Plaquette4D L → AlternantIndex N) : ℂ :=
  (∏ p, nativeCoefficient hN β (k p)) *
    WilsonSpinFoam.contraction (fun p => weylIrrepEquiv hN (k p))
      (fun p => plaquetteEdge p 0) (fun p => plaquetteEdge p 1)
      (fun p => plaquetteEdge p 2) (fun p => plaquetteEdge p 3)

private theorem integral_coloring_eq_foam (hN : 0<N) (β : ℝ) (k : Plaquette4D L → AlternantIndex N) :
    (∫ U, coloringTerm hN β k U ∂configHaar N L) = nativeFoamTerm hN β k := by
  simp only [coloringTerm,irrepCharacter_apply,Finset.prod_mul_distrib,integral_const_mul,nativeFoamTerm]
  congr 1
  exact WilsonSpinFoam.integral_faceTraces_eq_contraction (fun p => weylIrrepEquiv hN (k p))
    (fun p => plaquetteEdge p 0) (fun p => plaquetteEdge p 1)
    (fun p => plaquetteEdge p 2) (fun p => plaquetteEdge p 3) (sunHaar N)

private theorem coloringTerm_integrable (hN : 0<N) (β : ℝ) (k : Plaquette4D L → AlternantIndex N) :
    Integrable (coloringTerm hN β k) (configHaar N L) := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  exact continuous_finsetProd _ fun p _ => continuous_const.mul
    ((irrepCharacter (weylIrrepEquiv hN (k p))).continuous.comp (continuous_plaquetteHolonomy p))

private theorem coloringTerm_bound (hN : 0<N) (β : ℝ) (k : Plaquette4D L → AlternantIndex N)
    (U : GaugeConfig N L) :
    ‖coloringTerm hN β k U‖ ≤ ∏ p, ‖nativeCoefficient hN β (k p)‖ *
      ((weylIrrepEquiv hN (k p)).dimension:ℝ) := by
  simp only [coloringTerm,norm_prod,norm_mul]
  apply Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro p _
  exact mul_le_mul_of_nonneg_left (character_norm_point _ _) (norm_nonneg _)

/-- **Oeckl–Pfeiffer link-projector partition expansion of the native
SU(N) lattice theory**, for every N>0, β≥0 and positive lattice side
lengths, with all coefficients the exact Bessel Toeplitz sums. -/
theorem native_wilson_partition_duality (hN : 0<N) (β : ℝ) (hβ : 0≤β) :
    HasSum (nativeFoamTerm (L := L) hN β) (partitionFunction N L β:ℂ) ∧
      Summable (fun k => ‖nativeFoamTerm (L := L) hN β k‖) := by
  classical
  let M (k : AlternantIndex N) := ‖nativeCoefficient hN β k‖ *
    ((weylIrrepEquiv hN k).dimension:ℝ)
  have hM (k : AlternantIndex N) : 0 ≤ M k := mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
  have hMn (k : AlternantIndex N) : ‖(M k:ℂ)‖ = M k := Complex.norm_of_nonneg (hM k)
  have hmajor0 := (TruthMines.Core.Analysis.summable_norm_prod_and_tsum
    (fun (_ : Plaquette4D L) k => (M k:ℂ))
    (fun _ => by simpa only [hMn] using nativeMajorant_summable hN β hβ)).1
  have hmajor : Summable (fun k : Plaquette4D L → AlternantIndex N => ∏ p, M (k p)) := by
    simpa only [norm_prod,hMn] using hmajor0
  have hb : Summable (fun k : Plaquette4D L → AlternantIndex N => ∫ U,
      ‖coloringTerm hN β k U‖ ∂configHaar N L) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_ hmajor
    intro k
    have hm := integral_mono (coloringTerm_integrable hN β k).norm
      (integrable_const (∏ p, M (k p))) (coloringTerm_bound hN β k)
    simpa using hm
  have h := hasSum_integral_of_summable_integral_norm (coloringTerm_integrable hN β) hb
  have hpt (U : GaugeConfig N L) : (∑' k, coloringTerm hN β k U) = (boltzmannWeight β U:ℂ) := by
    rw [boltzmannWeight_eq_nativeProduct]
    have hab := TruthMines.Core.Analysis.summable_norm_prod_and_tsum
      (fun p k => nativeCoefficient hN β k *
        irrepCharacter (weylIrrepEquiv hN k) (plaquetteHolonomy U p))
      (fun p => Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (character_norm_point _ _) (norm_nonneg _))
        (nativeMajorant_summable hN β hβ))
    exact hab.2.trans (Finset.prod_congr rfl fun p _ =>
      (hasSum_nativeWeight hN β hβ (plaquetteHolonomy U p)).tsum_eq)
  simp_rw [hpt,integral_coloring_eq_foam,integral_complex_ofReal] at h
  refine ⟨h,?_⟩
  simp_rw [← integral_coloring_eq_foam]
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_integral_le_integral_norm _) hb

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWilsonCharacter
