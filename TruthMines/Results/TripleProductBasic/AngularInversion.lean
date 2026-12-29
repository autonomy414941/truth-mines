/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.UnitAnnulus

/-!
# One radial step from angular averaging

The recurrence holds for the actual free-coordinate integrals, with
the conductor fixed by the input character.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

namespace Canonical

attribute [local instance] free_sigma annulus_finite

@[expose] public def kernel (ξ : Scale v) (x : Base) (n : ℤ)
    (c : Free v) (t : LocalField v) : ℂ :=
  phase v ξ (power v (orderAt x n) * joint v x 1 c.1 c.2 * t)

@[expose] public def waveIntegral (ξ : Scale v) (x : Base) (n : ℤ)
    (h : Free v → ℂ) : ℂ :=
  ∫ c, h c * kernel v ξ x n c 1 ∂freeMeasure v

variable {v} (ξ : Scale v) (x : Base) (n : ℤ) {h : Free v → ℂ}

public lemma kernel_diff (h : Free v → ℂ) (c : Free v) :
    (∫ t in annulus v, h c * kernel v ξ x n c t ∂unitAdditiveHaar v) =
    (window v x 1 n).indicator h c -
    (q v)⁻¹ * (window v x 1 (n+1)).indicator h c := by
  let a := power v (orderAt x n) * joint v x 1 c.1 c.2
  have ha : c ∈ window v x 1 (n+1) ↔ ‖a‖ * v.step ^ (-1 : ℤ) ≤ 1 := by
    rw [window_phase,show orderAt x (n+1) = orderAt x n + 1 by unfold orderAt; omega,
      norm_mul,norm_power,neg_add,zpow_add₀ v.step_pos.ne']
    simp only [a,norm_mul,norm_power]
    rw [mul_right_comm]
  unfold kernel
  rw [integral_const_mul,annulus_transform]
  rw [Set.indicator_apply,Set.indicator_apply,ha,window_phase]
  dsimp only [a]
  split_ifs <;> ring

public lemma kernel_fixed
    (hu : ∀ (z : Angular v) c, h (unitChange v z 1 c) = h c)
    {t : LocalField v} (ht : t ∈ annulus v) :
    (∫ c, h c * kernel v ξ x n c t ∂freeMeasure v) = waveIntegral v ξ x n h := by
  obtain ⟨z,rfl⟩ := annulus_lift v ht
  conv_rhs => rw [waveIntegral,← (unit_change v z 1).integral_comp (unit_embedding v z 1)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun c => ?_
  dsimp only
  rw [hu]
  have he := unit_phase x z 1 ξ (orderAt x n) c
  simp only [oscillator,entry,Subgroup.coe_one,Units.val_one,mul_one] at he
  simp only [kernel,mul_one,he,mul_right_comm (power v (orderAt x n)) _ z.val.val]

public lemma kernel_integrable (hi : Integrable h (freeMeasure v)) :
    Integrable (Function.uncurry (fun c t => h c * kernel v ξ x n c t))
      ((freeMeasure v).prod ((unitAdditiveHaar v).restrict (annulus v))) := by
  have hc : Continuous (fun z : Free v × LocalField v => kernel v ξ x n z.1 z.2) :=
    (phase_continuous v ξ).comp ((continuous_const.mul ((joint_continuous v x).comp
      (continuous_const.prodMk continuous_fst))).mul continuous_snd)
  exact (hi.comp_fst _).mul_bdd (c := 1) hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => (phase_norm v ξ _).le)

public theorem invert_wave (hi : Integrable h (freeMeasure v))
    (hu : ∀ (z : Angular v) c, h (unitChange v z 1 c) = h c) :
    q v * (∫ c in window v x 1 n, h c ∂freeMeasure v) -
      (∫ c in window v x 1 (n+1), h c ∂freeMeasure v) =
      (q v - 1) * waveIntegral v ξ x n h := by
  have hm (m : ℤ) := (window_clopen v x 1 m).isClosed.measurableSet
  have he := integral_integral_swap (kernel_integrable ξ x n hi)
  have ha : Set.EqOn (fun t =>
      ∫ c, h c * kernel v ξ x n c t ∂freeMeasure v)
      (fun _ => waveIntegral v ξ x n h) (annulus v) :=
    fun _ ht => kernel_fixed ξ x n hu ht
  simp only [kernel_diff] at he
  rw [setIntegral_congr_fun (annulus_measurable v) ha,setIntegral_const,
    Complex.real_smul,annulus_volume v ξ,integral_sub (hi.indicator (hm _))
      ((hi.indicator (hm _)).const_mul _),integral_const_mul,integral_indicator (hm _),
    integral_indicator (hm _)] at he
  have hn := q_ne_zero v
  field_simp at he
  linear_combination he

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
