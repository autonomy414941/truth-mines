module

public import TruthMines.Core.Analysis.FluidKinetic.LandauCoulomb.FisherCoercivity

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete non-vacuous witnesses for the 3D Landau–Coulomb foundations

This module exhibits two explicit smooth, strictly positive velocity densities on `V3 = ℝ³`:

* `stdGaussian := maxwellian 1 0 1`: unit-mass, zero-mean, unit-temperature Gaussian Maxwellian
  with `energy = 3`, `fisherInfo = 3`, `relativeFisherInfo = 0`, and
  `landauEntropyDissipation γ stdGaussian = 0` for every `γ : ℝ`, witnessing the equilibrium
  characterization (`landau_equilibrium_tfae`) and matrix coercivity
  (`dv_matrix_coercivity_isotropic`).
* `anisoGaussian v := exp (-(v₀² + v₁² + 2 v₂²) / 2)`: anisotropic Gaussian with
  `0 < landauEntropyDissipation γ anisoGaussian` for all `γ ∈ [-3, 1]`,
  `0 < landauEntropyDissipationENN γ anisoGaussian` for all `γ : ℝ`,
  `anisoGaussian ≠ localMaxwellian anisoGaussian`, and `0 < relativeFisherInfo anisoGaussian`,
  witnessing that every hypothesis of `dv_fisher_coercivity_soft_coulomb` (including true Coulomb
  `γ = -3`), `dv_fisher_coercivity_hard` (`γ ∈ [0, 1]`), and `dv_maxwell_fisher_coercivity`
  (`γ = 0`) is simultaneously satisfiable with strictly positive dissipation.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Module Set
open scoped RealInnerProductSpace ENNReal

namespace TruthMines.Core.Analysis.FluidKinetic.LandauCoulomb

/-! ### Measure-preservation helpers for translations/reflections on `V3` -/

private lemma measurePreserving_sub_left_V3 (v : V3) :
    MeasurePreserving (fun w : V3 => v - w) volume volume :=
  Measure.measurePreserving_sub_left volume v

private lemma measurePreserving_sub_right_V3 (w : V3) :
    MeasurePreserving (fun v : V3 => v - w) volume volume := by
  simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-w)

private lemma norm_single_V3 (k : Fin 3) :
    ‖(EuclideanSpace.single k (1 : ℝ) : V3)‖ = 1 := by
  have hsq : ‖(EuclideanSpace.single k (1 : ℝ) : V3)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    fin_cases k <;> simp [PiLp.single_apply]
  nlinarith [norm_nonneg (EuclideanSpace.single k (1 : ℝ) : V3)]

/-! ### Integrability helper for Gaussian pairs with singular radial weights -/

theorem integrable_norm_rpow_mul_one_add_norm_pow_mul_exp {s β : ℝ} (hs : -3 < s) (hβ : 0 < β)
    (n : ℕ) :
    Integrable fun z : V3 => ‖z‖ ^ s * ((1 + ‖z‖) ^ n * Real.exp (-β * ‖z‖ ^ 2)) := by
  have hmeas : AEStronglyMeasurable
      (fun z : V3 => ‖z‖ ^ s * ((1 + ‖z‖) ^ n * Real.exp (-β * ‖z‖ ^ 2))) volume :=
    (by fun_prop : Measurable fun z : V3 =>
      ‖z‖ ^ s * ((1 + ‖z‖) ^ n * Real.exp (-β * ‖z‖ ^ 2))).aestronglyMeasurable
  rw [← integrableOn_univ, ← union_compl_self (ball (0 : V3) 1)]
  refine IntegrableOn.union ?_ ?_
  · refine ((integrableOn_ball_of_norm_le_rpow (by simp) (C := 1) (α := -s)
      (by simp; linarith)
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) s), one_mul, neg_neg])
      (by fun_prop : Measurable fun z : V3 => ‖z‖ ^ s).aestronglyMeasurable).const_mul
        ((2 : ℝ) ^ n)).mono'
      hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [mem_ball_zero_iff] at hz
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : (1 + ‖z‖) ^ n ≤ (2 : ℝ) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith) n
    have h2 : Real.exp (-β * ‖z‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖z‖])
    calc ‖z‖ ^ s * ((1 + ‖z‖) ^ n * Real.exp (-β * ‖z‖ ^ 2))
        ≤ ‖z‖ ^ s * ((2 : ℝ) ^ n * 1) := by gcongr
      _ = (2 : ℝ) ^ n * ‖z‖ ^ s := by ring
  · set m : ℕ := Nat.ceil (max s 0)
    have hdom := integrable_one_add_norm_pow_mul_exp (E := V3) hβ 0 (m + n)
    refine hdom.integrableOn.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hz
    rw [Real.norm_of_nonneg (by positivity)]
    have hpow : ‖z‖ ^ s ≤ (1 + ‖z‖) ^ m := by
      calc ‖z‖ ^ s ≤ ‖z‖ ^ (max s 0) :=
            Real.rpow_le_rpow_of_exponent_le hz (le_max_left _ _)
        _ ≤ ‖z‖ ^ (m : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hz (Nat.le_ceil _)
        _ = ‖z‖ ^ m := Real.rpow_natCast _ _
        _ ≤ (1 + ‖z‖) ^ m := pow_le_pow_left₀ (norm_nonneg z) (by linarith) m
    rw [sub_zero, pow_add]
    calc ‖z‖ ^ s * ((1 + ‖z‖) ^ n * Real.exp (-β * ‖z‖ ^ 2))
        ≤ (1 + ‖z‖) ^ m * ((1 + ‖z‖) ^ n * Real.exp (-β * ‖z‖ ^ 2)) := by gcongr
      _ = (1 + ‖z‖) ^ m * (1 + ‖z‖) ^ n * Real.exp (-β * ‖z‖ ^ 2) := by ring

theorem integrable_norm_sub_rpow_mul_gauss {s β : ℝ} (hs : -3 < s) (hβ : 0 < β) (n : ℕ) :
    Integrable fun p : V3 × V3 =>
      ‖p.1 - p.2‖ ^ s * ((1 + ‖p.1‖) ^ n * (1 + ‖p.2‖) ^ n *
        Real.exp (-β * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))) := by
  let g1 : V3 → ℝ := fun v => (1 + ‖v‖) ^ (n + n) * Real.exp (-(β / 2) * ‖v‖ ^ 2)
  let g2 : V3 → ℝ := fun z => ‖z‖ ^ s * ((1 + ‖z‖) ^ n * Real.exp (-(β / 4) * ‖z‖ ^ 2))
  have hg1 : Integrable g1 := by
    simpa [g1, sub_zero] using integrable_one_add_norm_pow_mul_exp (E := V3) (half_pos hβ) 0 (n + n)
  have hg2 : Integrable g2 :=
    integrable_norm_rpow_mul_one_add_norm_pow_mul_exp hs (by positivity) n
  have hprod : Integrable fun q : V3 × V3 => g1 q.1 * g2 q.2 := hg1.mul_prod hg2
  -- Shear equivalence `(v, w) ↦ (v, v - w)` preserves Lebesgue measure on `V3 × V3`.
  let e : V3 × V3 ≃ᵐ V3 × V3 :=
    { toFun := fun p => (p.1, p.1 - p.2)
      invFun := fun q => (q.1, q.1 - q.2)
      left_inv := fun ⟨v, w⟩ => by simp
      right_inv := fun ⟨v, z⟩ => by simp
      measurable_toFun := measurable_fst.prodMk (measurable_fst.sub measurable_snd)
      measurable_invFun := measurable_fst.prodMk (measurable_fst.sub measurable_snd) }
  have he : MeasurePreserving e volume volume := by
    refine ⟨e.measurable, ?_⟩
    rw [Measure.volume_eq_prod]
    refine (Measure.prod_eq fun s t hs ht => ?_).symm
    rw [Measure.map_apply e.measurable (hs.prod ht)]
    have hpre : e ⁻¹' (s ×ˢ t) =
        ⋃ v ∈ s, ({v} : Set V3) ×ˢ ((fun w : V3 => v - w) ⁻¹' t) := by
      ext ⟨v, w⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_iUnion, Set.mem_singleton_iff, e,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      constructor
      · rintro ⟨hv, hvw⟩; exact ⟨v, hv, rfl, hvw⟩
      · rintro ⟨x, hx, rfl, hvw⟩; exact ⟨hx, hvw⟩
    rw [Measure.prod_apply (e.measurable (hs.prod ht))]
    calc ∫⁻ v : V3, volume (Prod.mk v ⁻¹' (e ⁻¹' (s ×ˢ t)))
        = ∫⁻ v : V3, s.indicator (fun v => volume ((fun w : V3 => v - w) ⁻¹' t)) v := by
          refine lintegral_congr fun v => ?_
          by_cases hv : v ∈ s
          · simp only [Set.indicator_of_mem hv]
            congr 1; ext w; simp [e, hv]
          · simp only [Set.indicator_of_notMem hv]
            have : Prod.mk v ⁻¹' (e ⁻¹' (s ×ˢ t)) = ∅ := by ext w; simp [e, hv]
            simp [this]
      _ = ∫⁻ v in s, volume ((fun w : V3 => v - w) ⁻¹' t) := lintegral_indicator hs _
      _ = ∫⁻ _ in s, volume t := by
          refine lintegral_congr fun v => ?_
          exact (measurePreserving_sub_left_V3 v).measure_preimage ht.nullMeasurableSet
      _ = volume s * volume t := by simp [mul_comm]
  have hcomp : Integrable fun p : V3 × V3 => g1 p.1 * g2 (p.1 - p.2) :=
    (he.integrable_comp_emb e.measurableEmbedding).2 hprod
  refine hcomp.mono'
    (by fun_prop : Measurable fun p : V3 × V3 =>
      ‖p.1 - p.2‖ ^ s * ((1 + ‖p.1‖) ^ n * (1 + ‖p.2‖) ^ n *
        Real.exp (-β * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)))).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have htri : 1 + ‖p.2‖ ≤ (1 + ‖p.1‖) * (1 + ‖p.1 - p.2‖) := by
    have : ‖p.2‖ ≤ ‖p.1‖ + ‖p.1 - p.2‖ := by
      have h := norm_add_le (p.2 - p.1) p.1
      rw [sub_add_cancel, norm_sub_rev] at h
      linarith only [h]
    nlinarith [norm_nonneg p.1, norm_nonneg (p.1 - p.2)]
  have hexp : -β * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ≤
      -(β / 2) * ‖p.1‖ ^ 2 + -(β / 4) * ‖p.1 - p.2‖ ^ 2 := by
    have hsq : ‖p.1 - p.2‖ ^ 2 ≤ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le p.1 p.2) 2
      nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖)]
    nlinarith
  have hpow : (1 + ‖p.1‖) ^ n * (1 + ‖p.2‖) ^ n ≤
      (1 + ‖p.1‖) ^ (n + n) * (1 + ‖p.1 - p.2‖) ^ n := by
    rw [pow_add]
    calc (1 + ‖p.1‖) ^ n * (1 + ‖p.2‖) ^ n
        ≤ (1 + ‖p.1‖) ^ n * ((1 + ‖p.1‖) * (1 + ‖p.1 - p.2‖)) ^ n := by gcongr
      _ = (1 + ‖p.1‖) ^ n * (1 + ‖p.1‖) ^ n * (1 + ‖p.1 - p.2‖) ^ n := by
          rw [mul_pow]; ring
  calc ‖p.1 - p.2‖ ^ s * ((1 + ‖p.1‖) ^ n * (1 + ‖p.2‖) ^ n *
          Real.exp (-β * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)))
      ≤ ‖p.1 - p.2‖ ^ s * ((1 + ‖p.1‖) ^ (n + n) * (1 + ‖p.1 - p.2‖) ^ n *
          Real.exp (-(β / 2) * ‖p.1‖ ^ 2 + -(β / 4) * ‖p.1 - p.2‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hpow (Real.exp_le_exp.2 hexp) (Real.exp_nonneg _) (by positivity))
          (Real.rpow_nonneg (norm_nonneg _) _)
    _ = g1 p.1 * g2 (p.1 - p.2) := by
        simp only [g1, g2, Real.exp_add]; ring

/-! ### Equilibrium witness: standard Gaussian Maxwellian -/

/-- The standard 3D Gaussian Maxwellian (`ρ = 1`, `u = 0`, `T = 1`). -/
def stdGaussian : V3 → ℝ := maxwellian 1 (0 : V3) 1

theorem stdGaussian_pos (v : V3) : 0 < stdGaussian v :=
  maxwellian_pos one_pos 0 one_pos v

theorem stdGaussian_contDiff : ContDiff ℝ 1 stdGaussian := by
  unfold stdGaussian maxwellian
  have heq : ∀ v : V3, ‖v - 0‖ ^ 2 = ∑ i : Fin 3, v i ^ 2 := fun v => by
    rw [sub_zero, EuclideanSpace.real_norm_sq_eq]
  simp_rw [heq]
  have hsum : ContDiff ℝ 1 (fun v : V3 => ∑ i : Fin 3, v i ^ 2) :=
    ContDiff.sum fun i _ => ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).pow 2
  exact contDiff_const.mul (hsum.neg.div_const (2 * 1)).exp

theorem stdGaussian_integrable : Integrable stdGaussian :=
  integrable_maxwellian 1 0 one_pos

theorem mass_stdGaussian : mass stdGaussian = 1 :=
  mass_maxwellian 1 0 one_pos

theorem meanVelocity_stdGaussian : meanVelocity stdGaussian = 0 :=
  meanVelocity_maxwellian one_pos 0 one_pos

theorem temperature_stdGaussian : temperature stdGaussian = 1 :=
  temperature_maxwellian one_pos 0 one_pos

theorem energy_stdGaussian : energy stdGaussian = 3 := by
  have hT := temperature_stdGaussian
  rw [temperature, mass_stdGaussian, meanVelocity_stdGaussian, finrank_euclideanSpace_fin] at hT
  have heq : ∫ v : V3, stdGaussian v * ‖v - 0‖ ^ 2 = energy stdGaussian := by
    unfold energy
    exact integral_congr_ae (ae_of_all _ fun v => by simp [mul_comm])
  rw [heq] at hT
  norm_num at hT
  linarith

theorem stdGaussian_energy_integrable : Integrable fun v : V3 => ‖v‖ ^ 2 * stdGaussian v := by
  refine (integrable_one_add_norm_pow_mul_maxwellian 1 (0 : V3) one_pos 2).mono'
    ((continuous_norm.pow 2).mul (continuous_maxwellian 1 (0 : V3) 1)).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (stdGaussian_pos v).le)]
  exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg v]) (stdGaussian_pos v).le

theorem stdGaussian_entropy_integrable :
    Integrable fun v : V3 => stdGaussian v * Real.log (stdGaussian v) := by
  set c : ℝ := |Real.log (1 / (2 * Real.pi * 1) ^ (finrank ℝ V3 / 2 : ℝ))| + 1
  refine ((integrable_one_add_norm_pow_mul_maxwellian 1 (0 : V3) one_pos 2).const_mul c).mono'
    ((continuous_maxwellian 1 (0 : V3) 1).mul
      ((continuous_maxwellian 1 (0 : V3) 1).log fun v => (stdGaussian_pos v).ne')).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussian_pos v)]
  have hlog : Real.log (stdGaussian v) =
      Real.log (1 / (2 * Real.pi * 1) ^ (finrank ℝ V3 / 2 : ℝ)) - ‖v‖ ^ 2 / 2 := by
    unfold stdGaussian maxwellian
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]
    simp only [sub_zero, mul_one]; ring
  have hbd : |Real.log (stdGaussian v)| ≤ c * (1 + ‖v‖) ^ 2 := by
    rw [hlog]
    calc |Real.log (1 / (2 * Real.pi * 1) ^ (finrank ℝ V3 / 2 : ℝ)) - ‖v‖ ^ 2 / 2|
        ≤ |Real.log (1 / (2 * Real.pi * 1) ^ (finrank ℝ V3 / 2 : ℝ))| + |‖v‖ ^ 2 / 2| :=
          abs_sub _ _
      _ = |Real.log (1 / (2 * Real.pi * 1) ^ (finrank ℝ V3 / 2 : ℝ))| + ‖v‖ ^ 2 / 2 := by
          rw [abs_of_nonneg (div_nonneg (sq_nonneg ‖v‖) (by norm_num))]
      _ ≤ c * (1 + ‖v‖) ^ 2 := by
          have : 0 ≤ |Real.log (1 / (2 * Real.pi * 1) ^ (finrank ℝ V3 / 2 : ℝ))| := abs_nonneg _
          simp only [c]; nlinarith [norm_nonneg v, sq_nonneg ‖v‖]
  calc stdGaussian v * |Real.log (stdGaussian v)|
      ≤ stdGaussian v * (c * (1 + ‖v‖) ^ 2) := mul_le_mul_of_nonneg_left hbd (stdGaussian_pos v).le
    _ = c * ((1 + ‖v‖) ^ 2 * stdGaussian v) := by ring

theorem fisherInfo_stdGaussian : fisherInfo stdGaussian = 3 := by
  unfold fisherInfo
  have hfun : (fun v : V3 => ‖gradient stdGaussian v‖ ^ 2 / stdGaussian v) =
      fun v : V3 => ‖v‖ ^ 2 * stdGaussian v := by
    ext v
    rw [norm_sq_gradient_div_eq_mul_log (stdGaussian_contDiff.differentiable one_ne_zero v)
      (stdGaussian_pos v)]
    change stdGaussian v * ‖gradient (fun w => Real.log (maxwellian 1 0 1 w)) v‖ ^ 2 = _
    rw [gradient_log_maxwellian 1 one_pos 0 one_pos v]
    simp [mul_comm]
  rw [hfun]
  exact energy_stdGaussian

theorem relativeFisherInfo_stdGaussian : relativeFisherInfo stdGaussian = 0 := by
  rw [relativeFisherInfo, fisherInfo_stdGaussian, mass_stdGaussian, temperature_stdGaussian]
  norm_num

theorem landauEntropyDissipation_stdGaussian (γ : ℝ) :
    landauEntropyDissipation γ stdGaussian = 0 :=
  landauEntropyDissipation_maxwellian γ one_pos 0 one_pos

theorem landauEntropyDissipationENN_stdGaussian (γ : ℝ) :
    landauEntropyDissipationENN γ stdGaussian = 0 :=
  landauEntropyDissipationENN_maxwellian γ one_pos 0 one_pos

/-- Non-vacuous witness of Proposition 4 (`dv_matrix_coercivity_isotropic`) on `stdGaussian`. -/
theorem stdGaussian_coercivity_witness {γ : ℝ} (hγ : IsLandauExponent γ) (v ξ : V3) :
    dvCoercivityConst 1 3 (entropy stdGaussian) γ * (1 + ‖v‖) ^ γ * ‖ξ‖ ^ 2 ≤
      convolvedLandauQuadForm γ stdGaussian v ξ := by
  have hconv : Integrable fun w : V3 => landauQuadForm γ (v - w) ξ * stdGaussian w := by
    have hs : -3 < γ + 2 := by linarith [hγ.1]
    have hdom := (integrable_norm_rpow_mul_one_add_norm_pow_mul_exp hs (by norm_num : (0 : ℝ) < 1 / 4) 0).const_mul
      (‖ξ‖ ^ 2 * (1 / (2 * Real.pi * 1) ^ (finrank ℝ V3 / 2 : ℝ)) * Real.exp (‖v‖ ^ 2 / 2))
    have hdom' : Integrable fun w : V3 =>
        ‖ξ‖ ^ 2 * (1 / (2 * Real.pi * 1) ^ (finrank ℝ V3 / 2 : ℝ)) * Real.exp (‖v‖ ^ 2 / 2) *
          (‖v - w‖ ^ (γ + 2) * ((1 + ‖v - w‖) ^ 0 * Real.exp (-(1 / 4) * ‖v - w‖ ^ 2))) :=
      (measurePreserving_sub_left_V3 v).integrable_comp_emb
        (MeasurableEquiv.subLeft v).measurableEmbedding |>.2 hdom
    have hq_meas : Measurable fun w : V3 => landauQuadForm γ (v - w) ξ := by
      have heq : (fun w : V3 => landauQuadForm γ (v - w) ξ) = fun w : V3 =>
          ‖v - w‖ ^ γ * (‖v - w‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪v - w, ξ⟫ ^ 2) :=
        funext fun w => landauQuadForm_eq_norm γ (v - w) ξ
      rw [heq]
      have hsub : Continuous fun w : V3 => v - w := continuous_const.sub continuous_id
      exact (hsub.norm.measurable.pow_const γ).mul
        (((hsub.norm.pow 2).mul continuous_const).sub
          ((hsub.inner continuous_const).pow 2)).measurable
    refine hdom'.mono'
      (hq_meas.mul (continuous_maxwellian 1 (0 : V3) 1).measurable).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (landauQuadForm_nonneg _ _ _) (stdGaussian_pos w).le)]
    have hq := landauQuadForm_le γ (v - w) ξ
    have hexp : -(‖w‖ ^ 2 / 2) ≤ ‖v‖ ^ 2 / 2 + -(1 / 4) * ‖v - w‖ ^ 2 := by
      have hsq : ‖v - w‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v w) 2
        nlinarith [sq_nonneg (‖v‖ - ‖w‖)]
      linarith
    have hM : stdGaussian w ≤ (1 / (2 * Real.pi * 1) ^ (finrank ℝ V3 / 2 : ℝ)) *
        Real.exp (‖v‖ ^ 2 / 2) * Real.exp (-(1 / 4) * ‖v - w‖ ^ 2) := by
      unfold stdGaussian maxwellian
      simp only [sub_zero, mul_one]
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      linarith only [hexp]
    calc landauQuadForm γ (v - w) ξ * stdGaussian w
        ≤ (‖v - w‖ ^ (γ + 2) * ‖ξ‖ ^ 2) *
            ((1 / (2 * Real.pi * 1) ^ (finrank ℝ V3 / 2 : ℝ)) *
              Real.exp (‖v‖ ^ 2 / 2) * Real.exp (-(1 / 4) * ‖v - w‖ ^ 2)) :=
          mul_le_mul hq hM (stdGaussian_pos w).le (by positivity)
      _ = ‖ξ‖ ^ 2 * (1 / (2 * Real.pi * 1) ^ (finrank ℝ V3 / 2 : ℝ)) * Real.exp (‖v‖ ^ 2 / 2) *
            (‖v - w‖ ^ (γ + 2) * ((1 + ‖v - w‖) ^ 0 * Real.exp (-(1 / 4) * ‖v - w‖ ^ 2))) := by
          simp only [pow_zero, one_mul]; ring
  exact dv_matrix_coercivity_isotropic γ (fun w => (stdGaussian_pos w).le)
    stdGaussian_integrable stdGaussian_energy_integrable stdGaussian_entropy_integrable
    one_pos (by norm_num) (by rw [mass_stdGaussian]) (by rw [energy_stdGaussian]) le_rfl
    v ξ hconv

/-! ### Non-equilibrium witness: anisotropic Gaussian -/

/-- Explicit anisotropic Gaussian density `exp (-(v₀² + v₁² + 2 v₂²) / 2)`. -/
def anisoGaussian (v : V3) : ℝ :=
  Real.exp (-(v 0 ^ 2 + v 1 ^ 2 + 2 * v 2 ^ 2) / 2)

theorem anisoGaussian_pos (v : V3) : 0 < anisoGaussian v := Real.exp_pos _

theorem anisoGaussian_contDiff : ContDiff ℝ 1 anisoGaussian := by
  unfold anisoGaussian
  have h0 : ContDiff ℝ 1 (fun v : V3 => v 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have h1 : ContDiff ℝ 1 (fun v : V3 => v 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 : ContDiff ℝ 1 (fun v : V3 => v 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  exact ((((h0.pow 2).add (h1.pow 2)).add (contDiff_const.mul (h2.pow 2))).neg.div_const 2).exp

theorem anisoGaussian_le_exp (v : V3) :
    anisoGaussian v ≤ Real.exp (-(2⁻¹ : ℝ) * ‖v‖ ^ 2) := by
  unfold anisoGaussian
  apply Real.exp_le_exp.2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  nlinarith [sq_nonneg (v 2)]

theorem gradient_log_anisoGaussian (v : V3) :
    gradient (fun w : V3 => Real.log (anisoGaussian w)) v =
      WithLp.toLp 2 ![-v 0, -v 1, -2 * v 2] := by
  have heq : (fun w : V3 => Real.log (anisoGaussian w)) =
      fun w : V3 => -(w 0 ^ 2 + w 1 ^ 2 + 2 * w 2 ^ 2) / 2 := by
    ext w; exact Real.log_exp _
  rw [heq]
  have hgrad : HasGradientAt (fun w : V3 => -(w 0 ^ 2 + w 1 ^ 2 + 2 * w 2 ^ 2) / 2)
      (WithLp.toLp 2 ![-v 0, -v 1, -2 * v 2]) v := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h0 := ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt (x := v)).pow 2
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt (x := v)).pow 2
    have h2 := (((EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivAt (x := v)).pow 2).const_mul 2
    have hd := (((h0.add h1).add h2).neg).mul_const (2⁻¹ : ℝ)
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp [div_eq_mul_inv])).congr_fderiv ?_
    ext x
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_three,
      add_apply, smul_apply, neg_apply, PiLp.proj_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  exact hgrad.gradient

theorem norm_gradient_log_anisoGaussian_le (v : V3) :
    ‖gradient (fun w : V3 => Real.log (anisoGaussian w)) v‖ ≤ 2 * (1 + ‖v‖) := by
  rw [gradient_log_anisoGaussian]
  have hsq : ‖(WithLp.toLp 2 ![-v 0, -v 1, -2 * v 2] : V3)‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    change (-v 0) ^ 2 + (-v 1) ^ 2 + (-2 * v 2) ^ 2 ≤ 2 ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![-v 0, -v 1, -2 * v 2] : V3), norm_nonneg v]

theorem norm_gradient_anisoGaussian_le (v : V3) :
    ‖gradient anisoGaussian v‖ ≤ 2 * (1 + ‖v‖) * Real.exp (-(2⁻¹ : ℝ) * ‖v‖ ^ 2) := by
  have heq : gradient anisoGaussian v =
      anisoGaussian v • gradient (fun w : V3 => Real.log (anisoGaussian w)) v := by
    rw [gradient_log_eq (anisoGaussian_contDiff.differentiable one_ne_zero v) (anisoGaussian_pos v).ne',
      smul_smul, mul_inv_cancel₀ (anisoGaussian_pos v).ne', one_smul]
  rw [heq, norm_smul, Real.norm_of_nonneg (anisoGaussian_pos v).le]
  calc anisoGaussian v * ‖gradient (fun w : V3 => Real.log (anisoGaussian w)) v‖
      ≤ Real.exp (-(2⁻¹ : ℝ) * ‖v‖ ^ 2) * (2 * (1 + ‖v‖)) :=
        mul_le_mul (anisoGaussian_le_exp v) (norm_gradient_log_anisoGaussian_le v)
          (norm_nonneg _) (Real.exp_nonneg _)
    _ = _ := by ring

theorem anisoGaussian_integrable : Integrable anisoGaussian := by
  refine (integrable_exp_neg_mul_norm_sub_sq (E := V3) (by norm_num : (0 : ℝ) < 2⁻¹) 0).mono'
    anisoGaussian_contDiff.continuous.aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (anisoGaussian_pos v).le, sub_zero]
  exact anisoGaussian_le_exp v

theorem anisoGaussian_energy_integrable : Integrable fun v : V3 => ‖v‖ ^ 2 * anisoGaussian v := by
  refine (integrable_one_add_norm_pow_mul_exp (E := V3) (by norm_num : (0 : ℝ) < 2⁻¹) 0 2).mono'
    (continuous_norm.pow 2 |>.mul anisoGaussian_contDiff.continuous).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (anisoGaussian_pos v).le), sub_zero]
  exact mul_le_mul (by nlinarith [norm_nonneg v]) (anisoGaussian_le_exp v)
    (anisoGaussian_pos v).le (by positivity)

theorem anisoGaussian_entropy_integrable :
    Integrable fun v : V3 => anisoGaussian v * Real.log (anisoGaussian v) := by
  refine (integrable_one_add_norm_pow_mul_exp (E := V3) (by norm_num : (0 : ℝ) < 2⁻¹) 0 2).mono'
    (anisoGaussian_contDiff.continuous.mul
      (anisoGaussian_contDiff.continuous.log fun v => (anisoGaussian_pos v).ne')).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (anisoGaussian_pos v), sub_zero]
  have hlog : |Real.log (anisoGaussian v)| ≤ (1 + ‖v‖) ^ 2 := by
    unfold anisoGaussian
    rw [Real.log_exp, abs_div, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
      abs_of_nonneg (by positivity : 0 ≤ v 0 ^ 2 + v 1 ^ 2 + 2 * v 2 ^ 2)]
    have hv2 : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    nlinarith [hv2, sq_nonneg (v 0), sq_nonneg (v 1), norm_nonneg v]
  calc anisoGaussian v * |Real.log (anisoGaussian v)|
      ≤ Real.exp (-(2⁻¹ : ℝ) * ‖v‖ ^ 2) * (1 + ‖v‖) ^ 2 :=
        mul_le_mul (anisoGaussian_le_exp v) hlog (abs_nonneg _) (Real.exp_nonneg _)
    _ = _ := by ring

theorem anisoGaussian_weightedFisher_integrable {γ : ℝ} (hγ : γ ≤ 1) :
    Integrable fun v : V3 =>
      (1 + ‖v‖ ^ 2) ^ (γ / 2) * (‖gradient anisoGaussian v‖ ^ 2 / anisoGaussian v) := by
  refine ((integrable_one_add_norm_pow_mul_exp (E := V3) (by norm_num : (0 : ℝ) < 2⁻¹) 0 4).const_mul 4).mono'
    (((contDiff_one_add_norm_sq_rpow (γ / 2)).continuous).mul
      (((InnerProductSpace.toDual ℝ V3).symm.continuous.comp
        (anisoGaussian_contDiff.continuous_fderiv one_ne_zero)).norm.pow 2 |>.div
          anisoGaussian_contDiff.continuous fun v => (anisoGaussian_pos v).ne')).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one (sq_nonneg ‖v‖)) _)
    (div_nonneg (sq_nonneg _) (anisoGaussian_pos v).le)),
    norm_sq_gradient_div_eq_mul_log (anisoGaussian_contDiff.differentiable one_ne_zero v)
      (anisoGaussian_pos v), sub_zero]
  have hw : (1 + ‖v‖ ^ 2) ^ (γ / 2) ≤ (1 + ‖v‖) ^ 2 := by
    calc (1 + ‖v‖ ^ 2) ^ (γ / 2)
        ≤ (1 + ‖v‖ ^ 2) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖v‖]) (by linarith)
      _ = 1 + ‖v‖ ^ 2 := Real.rpow_one _
      _ ≤ (1 + ‖v‖) ^ 2 := by nlinarith [norm_nonneg v]
  have hg : ‖gradient (fun w : V3 => Real.log (anisoGaussian w)) v‖ ^ 2 ≤ 4 * (1 + ‖v‖) ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_log_anisoGaussian_le v) 2
    linarith
  calc (1 + ‖v‖ ^ 2) ^ (γ / 2) * (anisoGaussian v * ‖gradient (fun w => Real.log (anisoGaussian w)) v‖ ^ 2)
      ≤ (1 + ‖v‖) ^ 2 * (Real.exp (-(2⁻¹ : ℝ) * ‖v‖ ^ 2) * (4 * (1 + ‖v‖) ^ 2)) :=
        mul_le_mul hw (mul_le_mul (anisoGaussian_le_exp v) hg (sq_nonneg _) (Real.exp_nonneg _))
          (mul_nonneg (anisoGaussian_pos v).le (sq_nonneg _)) (by positivity)
    _ = 4 * ((1 + ‖v‖) ^ 4 * Real.exp (-(2⁻¹ : ℝ) * ‖v‖ ^ 2)) := by ring

theorem anisoGaussian_dissipation_integrable {γ : ℝ} (hγ : IsLandauExponent γ) :
    Integrable (landauDissipationDensity γ anisoGaussian) := by
  have hs : -3 < γ + 2 := by linarith [hγ.1]
  refine ((integrable_norm_sub_rpow_mul_gauss hs (by norm_num : (0 : ℝ) < 2⁻¹) 2).const_mul 16).mono'
    (measurable_landauDissipationDensity_of_pos γ anisoGaussian_contDiff anisoGaussian_pos).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (landauDissipationDensity_nonneg γ (fun v => (anisoGaussian_pos v).le) p)]
  unfold landauDissipationDensity
  have hq := landauQuadForm_le γ (p.1 - p.2)
    (gradient (fun v => Real.log (anisoGaussian v)) p.1 -
      gradient (fun v => Real.log (anisoGaussian v)) p.2)
  have hg : ‖gradient (fun v => Real.log (anisoGaussian v)) p.1 -
      gradient (fun v => Real.log (anisoGaussian v)) p.2‖ ^ 2 ≤
      16 * (1 + ‖p.1‖) ^ 2 * (1 + ‖p.2‖) ^ 2 := by
    have htr : ‖gradient (fun v => Real.log (anisoGaussian v)) p.1 -
        gradient (fun v => Real.log (anisoGaussian v)) p.2‖ ≤
        4 * (1 + ‖p.1‖) * (1 + ‖p.2‖) := by
      calc _ ≤ ‖gradient (fun v => Real.log (anisoGaussian v)) p.1‖ +
              ‖gradient (fun v => Real.log (anisoGaussian v)) p.2‖ := norm_sub_le _ _
        _ ≤ 2 * (1 + ‖p.1‖) + 2 * (1 + ‖p.2‖) := add_le_add
            (norm_gradient_log_anisoGaussian_le p.1) (norm_gradient_log_anisoGaussian_le p.2)
        _ ≤ 4 * (1 + ‖p.1‖) * (1 + ‖p.2‖) := by
            nlinarith [norm_nonneg p.1, norm_nonneg p.2]
    have := pow_le_pow_left₀ (norm_nonneg _) htr 2
    linarith
  have hff : anisoGaussian p.1 * anisoGaussian p.2 ≤
      Real.exp (-(2⁻¹ : ℝ) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) := by
    calc anisoGaussian p.1 * anisoGaussian p.2
        ≤ Real.exp (-(2⁻¹ : ℝ) * ‖p.1‖ ^ 2) * Real.exp (-(2⁻¹ : ℝ) * ‖p.2‖ ^ 2) :=
          mul_le_mul (anisoGaussian_le_exp p.1) (anisoGaussian_le_exp p.2)
            (anisoGaussian_pos p.2).le (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  calc landauQuadForm γ (p.1 - p.2) _ * (anisoGaussian p.1 * anisoGaussian p.2)
      ≤ (‖p.1 - p.2‖ ^ (γ + 2) * (16 * (1 + ‖p.1‖) ^ 2 * (1 + ‖p.2‖) ^ 2)) *
          Real.exp (-(2⁻¹ : ℝ) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) :=
        mul_le_mul (hq.trans (mul_le_mul_of_nonneg_left hg (by positivity))) hff
          (mul_pos (anisoGaussian_pos p.1) (anisoGaussian_pos p.2)).le (by positivity)
    _ = _ := by ring

/-- Strict positivity of the Landau entropy dissipation of `anisoGaussian` in `ℝ≥0∞`
for every exponent `γ : ℝ`. -/
theorem landauEntropyDissipationENN_anisoGaussian_pos (γ : ℝ) :
    0 < landauEntropyDissipationENN γ anisoGaussian := by
  let p0 : V3 × V3 := (WithLp.toLp 2 ![1, 0, 1], 0)
  have hne : p0.1 ≠ p0.2 := by
    intro h
    have h0 := congrArg (fun x : V3 => x 0) h
    simp [p0] at h0
  have hd_pos : 0 < landauDissipationDensity γ anisoGaussian p0 := by
    unfold landauDissipationDensity
    refine mul_pos ?_ (mul_pos (anisoGaussian_pos p0.1) (anisoGaussian_pos p0.2))
    rw [landauQuadForm_eq_sum_lt, gradient_log_anisoGaussian, gradient_log_anisoGaussian]
    have hnorm : 0 < ‖p0.1 - p0.2‖ ^ γ := Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) γ
    have hcross : crossComp (p0.1 - p0.2)
        ((WithLp.toLp 2 ![-p0.1 0, -p0.1 1, -2 * p0.1 2] : V3) -
          WithLp.toLp 2 ![-p0.2 0, -p0.2 1, -2 * p0.2 2]) 0 2 = -1 := by
      simp [crossComp, p0]
      norm_num
    refine mul_pos hnorm ?_
    rw [hcross]
    nlinarith [sq_nonneg (crossComp (p0.1 - p0.2)
        ((WithLp.toLp 2 ![-p0.1 0, -p0.1 1, -2 * p0.1 2] : V3) -
          WithLp.toLp 2 ![-p0.2 0, -p0.2 1, -2 * p0.2 2]) 0 1),
      sq_nonneg (crossComp (p0.1 - p0.2)
        ((WithLp.toLp 2 ![-p0.1 0, -p0.1 1, -2 * p0.1 2] : V3) -
          WithLp.toLp 2 ![-p0.2 0, -p0.2 1, -2 * p0.2 2]) 1 2)]
  have hcont : ContinuousAt (landauDissipationDensity γ anisoGaussian) p0 := by
    have hlog := continuous_gradient_log anisoGaussian_contDiff anisoGaussian_pos
    have hfc := anisoGaussian_contDiff.continuous
    have hpow : ContinuousAt (fun p : V3 × V3 => ‖p.1 - p.2‖ ^ γ) p0 :=
      ((continuous_fst.sub continuous_snd).norm.continuousAt).rpow_const
        (Or.inl (norm_ne_zero_iff.2 (sub_ne_zero.2 hne)))
    unfold landauDissipationDensity
    simp_rw [landauQuadForm_eq_norm]
    exact (hpow.mul (by fun_prop : ContinuousAt (fun p : V3 × V3 =>
      ‖p.1 - p.2‖ ^ 2 * ‖gradient (fun v => Real.log (anisoGaussian v)) p.1 -
          gradient (fun v => Real.log (anisoGaussian v)) p.2‖ ^ 2 -
        ⟪p.1 - p.2, gradient (fun v => Real.log (anisoGaussian v)) p.1 -
          gradient (fun v => Real.log (anisoGaussian v)) p.2⟫ ^ 2) p0)).mul
      (hfc.comp continuous_fst |>.mul (hfc.comp continuous_snd) |>.continuousAt)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (hcont.eventually (lt_mem_nhds (half_lt_self hd_pos)))
  have hpos_int : 0 < ∫⁻ p : V3 × V3, ENNReal.ofReal (landauDissipationDensity γ anisoGaussian p) := by
    calc (0 : ℝ≥0∞)
        < ENNReal.ofReal (landauDissipationDensity γ anisoGaussian p0 / 2) *
            volume (ball p0 r) :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.2 (half_pos hd_pos)).ne'
            (measure_ball_pos volume p0 hr).ne'
      _ = ∫⁻ _ in ball p0 r,
            ENNReal.ofReal (landauDissipationDensity γ anisoGaussian p0 / 2) := by simp
      _ ≤ ∫⁻ p in ball p0 r, ENNReal.ofReal (landauDissipationDensity γ anisoGaussian p) :=
          setLIntegral_mono' measurableSet_ball fun p hp =>
            ENNReal.ofReal_le_ofReal (hball hp).le
      _ ≤ _ := setLIntegral_le_lintegral _ _
  unfold landauEntropyDissipationENN
  exact ENNReal.mul_pos (by simp) hpos_int.ne'

/-- Strict positivity of the real-valued Landau entropy dissipation of `anisoGaussian` for every
physical exponent `γ ∈ [-3, 1]`. -/
theorem landauEntropyDissipation_anisoGaussian_pos {γ : ℝ} (hγ : IsLandauExponent γ) :
    0 < landauEntropyDissipation γ anisoGaussian := by
  have hdiss := anisoGaussian_dissipation_integrable hγ
  rw [landauEntropyDissipation_eq_toReal (fun v => (anisoGaussian_pos v).le) hdiss]
  exact ENNReal.toReal_pos (landauEntropyDissipationENN_anisoGaussian_pos γ).ne'
    (landauEntropyDissipationENN_ne_top hdiss)

theorem anisoGaussian_ne_localMaxwellian : anisoGaussian ≠ localMaxwellian anisoGaussian := by
  intro h
  have h0 := (landauEntropyDissipationENN_eq_zero_iff 0 anisoGaussian_contDiff
    anisoGaussian_pos anisoGaussian_integrable).2 h
  exact (landauEntropyDissipationENN_anisoGaussian_pos 0).ne' h0

theorem relativeFisherInfo_anisoGaussian_pos : 0 < relativeFisherInfo anisoGaussian := by
  have hI0 : Integrable fun v : V3 => ‖gradient anisoGaussian v‖ ^ 2 / anisoGaussian v := by
    simpa using anisoGaussian_weightedFisher_integrable (γ := 0) (by norm_num)
  have hnn := relativeFisherInfo_nonneg anisoGaussian_contDiff anisoGaussian_pos
    anisoGaussian_integrable anisoGaussian_energy_integrable hI0
  refine lt_of_le_of_ne hnn fun heq => anisoGaussian_ne_localMaxwellian ?_
  have hrel := relativeFisherInfo_eq_integral_log_ratio anisoGaussian_contDiff anisoGaussian_pos
    anisoGaussian_integrable anisoGaussian_energy_integrable hI0
  rw [← heq] at hrel
  have hm := mass_pos_of_cont_pos anisoGaussian_integrable anisoGaussian_contDiff.continuous
    anisoGaussian_pos
  have hvar_int : Integrable fun v : V3 =>
      anisoGaussian v * ‖v - meanVelocity anisoGaussian‖ ^ 2 := by
    refine ((anisoGaussian_integrable.add anisoGaussian_energy_integrable).const_mul
      (2 + 2 * ‖meanVelocity anisoGaussian‖ ^ 2)).mono'
      (anisoGaussian_contDiff.continuous.mul
        ((continuous_id.sub continuous_const).norm.pow 2)).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (anisoGaussian_pos v).le (sq_nonneg _))]
    have hsq : ‖v - meanVelocity anisoGaussian‖ ^ 2 ≤
        (2 + 2 * ‖meanVelocity anisoGaussian‖ ^ 2) * (1 + ‖v‖ ^ 2) := by
      have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v (meanVelocity anisoGaussian)) 2
      nlinarith [sq_nonneg (‖v‖ - ‖meanVelocity anisoGaussian‖), sq_nonneg ‖v‖,
        sq_nonneg ‖meanVelocity anisoGaussian‖,
        mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖meanVelocity anisoGaussian‖)]
    simp only [Pi.add_apply]
    calc anisoGaussian v * ‖v - meanVelocity anisoGaussian‖ ^ 2
        ≤ anisoGaussian v * ((2 + 2 * ‖meanVelocity anisoGaussian‖ ^ 2) * (1 + ‖v‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq (anisoGaussian_pos v).le
      _ = (2 + 2 * ‖meanVelocity anisoGaussian‖ ^ 2) * (anisoGaussian v + ‖v‖ ^ 2 * anisoGaussian v) := by
          ring
  have hT := temperature_pos_of_cont_pos anisoGaussian_integrable hvar_int
    anisoGaussian_contDiff.continuous anisoGaussian_pos
  have hM_c1 : ContDiff ℝ 1 (localMaxwellian anisoGaussian) := by
    unfold localMaxwellian maxwellian
    have heq' : ∀ v : V3, ‖v - meanVelocity anisoGaussian‖ ^ 2 =
        ∑ i : Fin 3, (v i - meanVelocity anisoGaussian i) ^ 2 := fun v => by
      simp [EuclideanSpace.real_norm_sq_eq]
    simp_rw [heq']
    have hsum : ContDiff ℝ 1
        (fun v : V3 => ∑ i : Fin 3, (v i - meanVelocity anisoGaussian i) ^ 2) :=
      ContDiff.sum fun i _ =>
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.sub contDiff_const).pow 2
    exact contDiff_const.mul (hsum.neg.div_const (2 * temperature anisoGaussian)).exp
  have hM_pos : ∀ v, 0 < localMaxwellian anisoGaussian v := fun v =>
    maxwellian_pos hm _ hT v
  have hq_int : Integrable fun v : V3 =>
      anisoGaussian v *
        ‖gradient (fun w => Real.log (anisoGaussian w / localMaxwellian anisoGaussian w)) v‖ ^ 2 := by
    have hlog_grad : ∀ v,
        gradient (fun w => Real.log (anisoGaussian w / localMaxwellian anisoGaussian w)) v =
          gradient (fun w => Real.log (anisoGaussian w)) v +
            (temperature anisoGaussian)⁻¹ • (v - meanVelocity anisoGaussian) := by
      intro v
      have hfun : (fun w => Real.log (anisoGaussian w / localMaxwellian anisoGaussian w)) =
          fun w => Real.log (anisoGaussian w) - Real.log (localMaxwellian anisoGaussian w) := by
        ext w; exact Real.log_div (anisoGaussian_pos w).ne' (hM_pos w).ne'
      rw [hfun]
      have h1 := ((anisoGaussian_contDiff.differentiable one_ne_zero v).log
        (anisoGaussian_pos v).ne').hasGradientAt
      have h2 := ((hM_c1.differentiable one_ne_zero v).log (hM_pos v).ne').hasGradientAt
      have hsub : HasGradientAt
          (fun w => Real.log (anisoGaussian w) - Real.log (localMaxwellian anisoGaussian w))
          (gradient (fun w => Real.log (anisoGaussian w)) v -
            gradient (fun w => Real.log (localMaxwellian anisoGaussian w)) v) v := by
        rw [hasGradientAt_iff_hasFDerivAt] at h1 h2 ⊢
        exact (h1.sub h2).congr_fderiv (by rw [map_sub])
      rw [hsub.gradient]
      change _ - gradient (fun w => Real.log (maxwellian (mass anisoGaussian)
        (meanVelocity anisoGaussian) (temperature anisoGaussian) w)) v = _
      rw [gradient_log_maxwellian (mass anisoGaussian) hm _ hT v, neg_smul, sub_neg_eq_add]
    refine ((hI0.const_mul 2).add (hvar_int.const_mul (2 * (temperature anisoGaussian)⁻¹ ^ 2))).mono'
      (anisoGaussian_contDiff.continuous.mul
        ((continuous_gradient_log (anisoGaussian_contDiff.div hM_c1 fun v => (hM_pos v).ne')
          fun v => div_pos (anisoGaussian_pos v) (hM_pos v)).norm.pow 2)).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (anisoGaussian_pos v).le (sq_nonneg _)), hlog_grad v]
    have htr : ‖gradient (fun w => Real.log (anisoGaussian w)) v +
        (temperature anisoGaussian)⁻¹ • (v - meanVelocity anisoGaussian)‖ ^ 2 ≤
        2 * ‖gradient (fun w => Real.log (anisoGaussian w)) v‖ ^ 2 +
        2 * (temperature anisoGaussian)⁻¹ ^ 2 * ‖v - meanVelocity anisoGaussian‖ ^ 2 := by
      have h1 := norm_add_le (gradient (fun w => Real.log (anisoGaussian w)) v)
        ((temperature anisoGaussian)⁻¹ • (v - meanVelocity anisoGaussian))
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hT.le)] at h2
      nlinarith [sq_nonneg (‖gradient (fun w => Real.log (anisoGaussian w)) v‖ -
        (temperature anisoGaussian)⁻¹ * ‖v - meanVelocity anisoGaussian‖)]
    simp only [Pi.add_apply]
    have hIeq := norm_sq_gradient_div_eq_mul_log
      (anisoGaussian_contDiff.differentiable one_ne_zero v) (anisoGaussian_pos v)
    nlinarith [anisoGaussian_pos v]
  have hae0 : (fun v : V3 =>
      anisoGaussian v *
        ‖gradient (fun w => Real.log (anisoGaussian w / localMaxwellian anisoGaussian w)) v‖ ^ 2)
      =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun v => mul_nonneg (anisoGaussian_pos v).le (sq_nonneg _))
      hq_int).1 hrel.symm
  have hcont_g := continuous_gradient_log (anisoGaussian_contDiff.div hM_c1 fun v => (hM_pos v).ne')
    fun v => div_pos (anisoGaussian_pos v) (hM_pos v)
  have hcont_q : Continuous fun v : V3 =>
      anisoGaussian v *
        ‖gradient (fun w => Real.log (anisoGaussian w / localMaxwellian anisoGaussian w)) v‖ ^ 2 :=
    anisoGaussian_contDiff.continuous.mul (hcont_g.norm.pow 2)
  have hall : ∀ v : V3,
      gradient (fun w => Real.log (anisoGaussian w / localMaxwellian anisoGaussian w)) v = 0 := by
    intro v
    have hv := congrFun ((hcont_q.ae_eq_iff_eq volume continuous_const).1 hae0) v
    have h0 : anisoGaussian v *
        ‖gradient (fun w => Real.log (anisoGaussian w / localMaxwellian anisoGaussian w)) v‖ ^ 2 = 0 := hv
    rw [mul_eq_zero, or_iff_right (anisoGaussian_pos v).ne', sq_eq_zero_iff, norm_eq_zero] at h0
    exact h0
  have hconst : ∀ v : V3,
      Real.log (anisoGaussian v / localMaxwellian anisoGaussian v) =
        Real.log (anisoGaussian 0 / localMaxwellian anisoGaussian 0) := fun v =>
    is_const_of_fderiv_eq_zero
      (((anisoGaussian_contDiff.div hM_c1 fun w => (hM_pos w).ne').log
        fun w => (div_pos (anisoGaussian_pos w) (hM_pos w)).ne').differentiable one_ne_zero)
      (fun w => by
        have := congrArg (InnerProductSpace.toDual ℝ V3) (hall w)
        simpa [gradient] using this)
      v (0 : V3)
  set c : ℝ := anisoGaussian 0 / localMaxwellian anisoGaussian 0
  have hc_pos : 0 < c := div_pos (anisoGaussian_pos 0) (hM_pos 0)
  have hrel_eq : ∀ v : V3, anisoGaussian v = c * localMaxwellian anisoGaussian v := by
    intro v
    have hv := congrArg Real.exp (hconst v)
    rw [Real.exp_log (div_pos (anisoGaussian_pos v) (hM_pos v)), Real.exp_log hc_pos] at hv
    exact (div_eq_iff (hM_pos v).ne').1 hv
  have hmass_eq : mass anisoGaussian = c * mass anisoGaussian := by
    calc mass anisoGaussian = ∫ v, c * localMaxwellian anisoGaussian v :=
          integral_congr_ae (ae_of_all _ hrel_eq)
      _ = c * mass (localMaxwellian anisoGaussian) := integral_const_mul _ _
      _ = c * mass anisoGaussian := by rw [localMaxwellian, mass_maxwellian _ _ hT]
  have hc1 : c = 1 := by nlinarith
  ext v
  rw [hrel_eq v, hc1, one_mul]

/-- Non-vacuous instantiation of `dv_fisher_coercivity_soft_coulomb` on `anisoGaussian` for all
`γ ∈ [-3, 0]` (including true Coulomb `γ = -3`). -/
theorem anisoGaussian_soft_coulomb_witness {γ : ℝ} (hγ_lo : -3 ≤ γ) (hγ_hi : γ ≤ 0) :
    let m := mass anisoGaussian
    let E := energy anisoGaussian
    let H := entropy anisoGaussian
    softCoercivityC1 m m E H γ * weightedFisherInfo γ anisoGaussian -
        softCoercivityC2 m m E H γ ≤
      landauEntropyDissipation γ anisoGaussian := by
  have hm := mass_pos_of_cont_pos anisoGaussian_integrable anisoGaussian_contDiff.continuous
    anisoGaussian_pos
  have hE0 : 0 ≤ energy anisoGaussian :=
    integral_nonneg fun v => mul_nonneg (sq_nonneg _) (anisoGaussian_pos v).le
  exact (dv_fisher_coercivity_soft_coulomb hγ_lo hγ_hi anisoGaussian_contDiff anisoGaussian_pos
    anisoGaussian_integrable anisoGaussian_energy_integrable anisoGaussian_entropy_integrable
    (anisoGaussian_dissipation_integrable ⟨hγ_lo, by linarith⟩)
    hm hm hE0 le_rfl le_rfl le_rfl le_rfl).2

/-- True Coulomb (`γ = -3`) witness of weighted Fisher-information coercivity with strictly
positive entropy dissipation. -/
theorem anisoGaussian_coulomb_witness :
    let m := mass anisoGaussian
    let E := energy anisoGaussian
    let H := entropy anisoGaussian
    0 < landauEntropyDissipation (-3) anisoGaussian ∧
      softCoercivityC1 m m E H (-3) * weightedFisherInfo (-3) anisoGaussian -
          softCoercivityC2 m m E H (-3) ≤
        landauEntropyDissipation (-3) anisoGaussian :=
  ⟨landauEntropyDissipation_anisoGaussian_pos isLandauExponent_coulomb,
    anisoGaussian_soft_coulomb_witness le_rfl (by norm_num)⟩

/-! ### Private integrability helpers for `anisoGaussian_hard_witness` -/

private lemma anisoGaussian_1d_rpow_integrable {s : ℝ} (hs : -3 < s) (v : V3) (n : ℕ) :
    Integrable fun w : V3 => ‖v - w‖ ^ s * ((1 + ‖w‖) ^ n * anisoGaussian w) := by
  have hdom := (integrable_norm_rpow_mul_one_add_norm_pow_mul_exp hs
    (by norm_num : (0 : ℝ) < 1 / 4) n).const_mul ((1 + ‖v‖) ^ n * Real.exp (‖v‖ ^ 2 / 2))
  have hdom' := (measurePreserving_sub_left_V3 v).integrable_comp_emb
    (MeasurableEquiv.subLeft v).measurableEmbedding |>.2 hdom
  refine hdom'.mono'
    (by have := anisoGaussian_contDiff.continuous; fun_prop :
      Measurable fun w : V3 => ‖v - w‖ ^ s * ((1 + ‖w‖) ^ n * anisoGaussian w)).aestronglyMeasurable
    (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (mul_nonneg (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _) (anisoGaussian_pos w).le))]
  have htr : 1 + ‖w‖ ≤ (1 + ‖v‖) * (1 + ‖v - w‖) := by
    have : ‖w‖ ≤ ‖v‖ + ‖v - w‖ := by
      have h := norm_add_le (w - v) v
      rw [sub_add_cancel, norm_sub_rev] at h
      linarith only [h]
    nlinarith [norm_nonneg v, norm_nonneg (v - w)]
  have hexp : -(2⁻¹ : ℝ) * ‖w‖ ^ 2 ≤ ‖v‖ ^ 2 / 2 + -(1 / 4) * ‖v - w‖ ^ 2 := by
    have hsq : ‖v - w‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v w) 2
      nlinarith [sq_nonneg (‖v‖ - ‖w‖)]
    linarith
  calc ‖v - w‖ ^ s * ((1 + ‖w‖) ^ n * anisoGaussian w)
      ≤ ‖v - w‖ ^ s * (((1 + ‖v‖) * (1 + ‖v - w‖)) ^ n *
          Real.exp (‖v‖ ^ 2 / 2 + -(1 / 4) * ‖v - w‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (pow_le_pow_left₀ (by positivity) htr n)
            ((anisoGaussian_le_exp w).trans (Real.exp_le_exp.2 hexp))
            (anisoGaussian_pos w).le (by positivity))
          (Real.rpow_nonneg (norm_nonneg _) _)
    _ = ((fun x : V3 => (1 + ‖v‖) ^ n * Real.exp (‖v‖ ^ 2 / 2) *
          (‖x‖ ^ s * ((1 + ‖x‖) ^ n * Real.exp (-(1 / 4) * ‖x‖ ^ 2)))) ∘
          fun w => v - w) w := by
        dsimp only [Function.comp_apply]
        rw [mul_pow, Real.exp_add]; ring

private lemma abs_fderiv_landauMatrix_entry_le_nonneg {γ : ℝ} (hγ_lo : 0 ≤ γ) (z : V3)
    (i j : Fin 3) :
    |fderiv ℝ (fun z : V3 => landauMatrix γ z i j) z (EuclideanSpace.single j 1)| ≤
      (2 * |γ| + 4) * ‖z‖ ^ (γ + 1) := by
  by_cases hz : z = 0
  · rw [hz, (hasFDerivAt_landauMatrix_entry_zero hγ_lo i j).fderiv]
    simp only [zero_apply, abs_zero, norm_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
  · have hle := ContinuousLinearMap.le_opNorm
      (fderiv ℝ (fun z : V3 => landauMatrix γ z i j) z) (EuclideanSpace.single j 1)
    rw [norm_single_V3 j, mul_one, Real.norm_eq_abs] at hle
    exact hle.trans (opNorm_fderiv_landauMatrix_entry_le hz i j)

private lemma abs_fderiv_landauDrift_coord_le_nonneg {γ : ℝ} (hγ_lo : 0 ≤ γ) (z : V3)
    (i : Fin 3) :
    |fderiv ℝ (fun z : V3 => landauDrift γ z i) z (EuclideanSpace.single i 1)| ≤
      (2 * |γ| + 2) * ‖z‖ ^ γ := by
  by_cases hz : z = 0
  · rcases eq_or_lt_of_le hγ_lo with rfl | hpos
    · rw [hz]
      have heq : (fun z : V3 => landauDrift 0 z i) = fun z : V3 => (-2 : ℝ) * z i := by
        ext z; simp [landauDrift]
      have hd : HasFDerivAt (fun z : V3 => (-2 : ℝ) * z i)
          ((-2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) i) 0 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := 0)).const_mul (-2)
      rw [heq, hd.fderiv]
      simp
    · rw [hz, (hasFDerivAt_landauDrift_coord_zero hpos i).fderiv]
      simp only [zero_apply, abs_zero, norm_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
  · have hle := ContinuousLinearMap.le_opNorm
      (fderiv ℝ (fun z : V3 => landauDrift γ z i) z) (EuclideanSpace.single i 1)
    rw [norm_single_V3 i, mul_one, Real.norm_eq_abs] at hle
    exact hle.trans (opNorm_fderiv_landauDrift_coord_le hz i)

private lemma anisoGaussian_hard_cross_integrable {γ : ℝ} (hγ_lo : 0 ≤ γ) :
    Integrable fun p : V3 × V3 =>
      anisoGaussian p.1 * anisoGaussian p.2 *
        ⟪gradient (fun v => Real.log (anisoGaussian v)) p.1,
          landauMatrixVec γ (p.1 - p.2) (gradient (fun v => Real.log (anisoGaussian v)) p.2)⟫ := by
  have hfc := anisoGaussian_contDiff.continuous
  have hlogc := continuous_gradient_log anisoGaussian_contDiff anisoGaussian_pos
  have hsub_c : Continuous fun p : V3 × V3 => p.1 - p.2 := continuous_fst.sub continuous_snd
  have hlog2_c : Continuous fun p : V3 × V3 => gradient (fun v => Real.log (anisoGaussian v)) p.2 :=
    hlogc.comp continuous_snd
  have hpow : Continuous fun p : V3 × V3 => ‖p.1 - p.2‖ ^ γ :=
    hsub_c.norm.rpow_const fun _ => Or.inr hγ_lo
  have ht1 : Continuous fun p : V3 × V3 =>
      ‖p.1 - p.2‖ ^ 2 • gradient (fun v => Real.log (anisoGaussian v)) p.2 :=
    (hsub_c.norm.pow 2).smul hlog2_c
  have ht2 : Continuous fun p : V3 × V3 =>
      ⟪p.1 - p.2, gradient (fun v => Real.log (anisoGaussian v)) p.2⟫ • (p.1 - p.2) :=
    (Continuous.inner (𝕜 := ℝ) hsub_c hlog2_c).smul hsub_c
  have hmv_cont : Continuous fun p : V3 × V3 =>
      landauMatrixVec γ (p.1 - p.2) (gradient (fun v => Real.log (anisoGaussian v)) p.2) :=
    (hpow.smul (ht1.sub ht2)).congr fun p => (landauMatrixVec_eq γ _ _).symm
  have hpair2 := integrable_norm_sub_rpow_mul_gauss (by linarith : -3 < γ + 2)
    (by norm_num : (0 : ℝ) < 2⁻¹) 2
  have hff_le : ∀ p : V3 × V3, anisoGaussian p.1 * anisoGaussian p.2 ≤
      Real.exp (-(2⁻¹ : ℝ) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) := fun p => by
    calc anisoGaussian p.1 * anisoGaussian p.2
        ≤ Real.exp (-(2⁻¹ : ℝ) * ‖p.1‖ ^ 2) * Real.exp (-(2⁻¹ : ℝ) * ‖p.2‖ ^ 2) :=
          mul_le_mul (anisoGaussian_le_exp p.1) (anisoGaussian_le_exp p.2)
            (anisoGaussian_pos p.2).le (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  refine (hpair2.const_mul 8).mono'
    (((hfc.comp continuous_fst).mul (hfc.comp continuous_snd)).mul
      ((hlogc.comp continuous_fst).inner hmv_cont)).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (anisoGaussian_pos p.1) (anisoGaussian_pos p.2))]
  have hmv : ‖landauMatrixVec γ (p.1 - p.2) (gradient (fun v => Real.log (anisoGaussian v)) p.2)‖ ≤
      2 * ‖p.1 - p.2‖ ^ (γ + 2) * ‖gradient (fun v => Real.log (anisoGaussian v)) p.2‖ := by
    by_cases hz : p.1 - p.2 = 0
    · rw [hz, landauMatrixVec_eq]
      simp [Real.zero_rpow (by linarith : γ + 2 ≠ 0)]
    · have hzn : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 hz
      rw [landauMatrixVec_eq, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hzn.le γ)]
      have hsub : ‖‖p.1 - p.2‖ ^ 2 • gradient (fun v => Real.log (anisoGaussian v)) p.2 -
          ⟪p.1 - p.2, gradient (fun v => Real.log (anisoGaussian v)) p.2⟫ • (p.1 - p.2)‖ ≤
          2 * ‖p.1 - p.2‖ ^ 2 * ‖gradient (fun v => Real.log (anisoGaussian v)) p.2‖ := by
        have htri := norm_sub_le
          (‖p.1 - p.2‖ ^ 2 • gradient (fun v => Real.log (anisoGaussian v)) p.2)
          (⟪p.1 - p.2, gradient (fun v => Real.log (anisoGaussian v)) p.2⟫ • (p.1 - p.2))
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg ‖p.1 - p.2‖),
          Real.norm_eq_abs] at htri
        have hip := abs_real_inner_le_norm (p.1 - p.2)
          (gradient (fun v => Real.log (anisoGaussian v)) p.2)
        calc _ ≤ ‖p.1 - p.2‖ ^ 2 * ‖gradient (fun v => Real.log (anisoGaussian v)) p.2‖ +
                |⟪p.1 - p.2, gradient (fun v => Real.log (anisoGaussian v)) p.2⟫| * ‖p.1 - p.2‖ :=
              htri
          _ ≤ ‖p.1 - p.2‖ ^ 2 * ‖gradient (fun v => Real.log (anisoGaussian v)) p.2‖ +
                (‖p.1 - p.2‖ * ‖gradient (fun v => Real.log (anisoGaussian v)) p.2‖) *
                  ‖p.1 - p.2‖ :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right hip (norm_nonneg _))
          _ = _ := by ring
      calc ‖p.1 - p.2‖ ^ γ * _ ≤ ‖p.1 - p.2‖ ^ γ *
            (2 * ‖p.1 - p.2‖ ^ 2 * ‖gradient (fun v => Real.log (anisoGaussian v)) p.2‖) := by gcongr
        _ = 2 * ‖p.1 - p.2‖ ^ (γ + 2) * ‖gradient (fun v => Real.log (anisoGaussian v)) p.2‖ := by
            rw [Real.rpow_add hzn, Real.rpow_two]; ring
  have hip : |⟪gradient (fun v => Real.log (anisoGaussian v)) p.1,
      landauMatrixVec γ (p.1 - p.2) (gradient (fun v => Real.log (anisoGaussian v)) p.2)⟫| ≤
      ‖gradient (fun v => Real.log (anisoGaussian v)) p.1‖ *
        (2 * ‖p.1 - p.2‖ ^ (γ + 2) * ‖gradient (fun v => Real.log (anisoGaussian v)) p.2‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hmv (norm_nonneg _))
  have h1 := norm_gradient_log_anisoGaussian_le p.1
  have h2 := norm_gradient_log_anisoGaussian_le p.2
  calc _ ≤ Real.exp (-(2⁻¹ : ℝ) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) *
          ((2 * (1 + ‖p.1‖)) * (2 * ‖p.1 - p.2‖ ^ (γ + 2) * (2 * (1 + ‖p.2‖)))) :=
        mul_le_mul (hff_le p) (hip.trans (by gcongr)) (abs_nonneg _) (Real.exp_nonneg _)
    _ ≤ 8 * (‖p.1 - p.2‖ ^ (γ + 2) * ((1 + ‖p.1‖) ^ 2 * (1 + ‖p.2‖) ^ 2 *
          Real.exp (-(2⁻¹ : ℝ) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)))) := by
        have h1sq : 1 + ‖p.1‖ ≤ (1 + ‖p.1‖) ^ 2 := by nlinarith [norm_nonneg p.1]
        have h2sq : 1 + ‖p.2‖ ≤ (1 + ‖p.2‖) ^ 2 := by nlinarith [norm_nonneg p.2]
        have hp : (1 + ‖p.1‖) * (1 + ‖p.2‖) ≤ (1 + ‖p.1‖) ^ 2 * (1 + ‖p.2‖) ^ 2 :=
          mul_le_mul h1sq h2sq (by positivity) (by positivity)
        have hfac : 0 ≤ 8 * (‖p.1 - p.2‖ ^ (γ + 2) *
            Real.exp (-(2⁻¹ : ℝ) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))) := by positivity
        calc Real.exp (-(2⁻¹ : ℝ) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) *
              ((2 * (1 + ‖p.1‖)) * (2 * ‖p.1 - p.2‖ ^ (γ + 2) * (2 * (1 + ‖p.2‖))))
            = (8 * (‖p.1 - p.2‖ ^ (γ + 2) * Real.exp (-(2⁻¹ : ℝ) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)))) *
                ((1 + ‖p.1‖) * (1 + ‖p.2‖)) := by ring
          _ ≤ (8 * (‖p.1 - p.2‖ ^ (γ + 2) * Real.exp (-(2⁻¹ : ℝ) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)))) *
                ((1 + ‖p.1‖) ^ 2 * (1 + ‖p.2‖) ^ 2) := mul_le_mul_of_nonneg_left hp hfac
          _ = _ := by ring

/-- Non-vacuous instantiation of `dv_fisher_coercivity_hard` on `anisoGaussian` for all
`γ ∈ [0, 1]`, verifying every integrability hypothesis of `landau_dissipation_eq_convolved_sub_drift`. -/
theorem anisoGaussian_hard_witness {γ : ℝ} (hγ_lo : 0 ≤ γ) (hγ_hi : γ ≤ 1) :
    let m := mass anisoGaussian
    let E := energy anisoGaussian
    let H := entropy anisoGaussian
    dvCoercivityConst m E H γ * weightedFisherInfo γ anisoGaussian -
        2 * (γ + 3) * (m ^ 2 + 4 * m * E) ≤
      landauEntropyDissipation γ anisoGaussian := by
  have hm := mass_pos_of_cont_pos anisoGaussian_integrable anisoGaussian_contDiff.continuous
    anisoGaussian_pos
  have hE0 : 0 ≤ energy anisoGaussian :=
    integral_nonneg fun v => mul_nonneg (sq_nonneg _) (anisoGaussian_pos v).le
  have hs0 : -3 < γ := by linarith
  have hs1 : -3 < γ + 1 := by linarith
  have hs2 : -3 < γ + 2 := by linarith
  have hpair2 := integrable_norm_sub_rpow_mul_gauss hs2 (by norm_num : (0 : ℝ) < 2⁻¹) 2
  have hpair1 := integrable_norm_sub_rpow_mul_gauss hs1 (by norm_num : (0 : ℝ) < 2⁻¹) 2
  have hpair0 := integrable_norm_sub_rpow_mul_gauss hs0 (by norm_num : (0 : ℝ) < 2⁻¹) 2
  have h1d : ∀ (s : ℝ), -3 < s → ∀ (v : V3) (n : ℕ),
      Integrable fun w : V3 => ‖v - w‖ ^ s * ((1 + ‖w‖) ^ n * anisoGaussian w) :=
    fun _ hs v n => anisoGaussian_1d_rpow_integrable hs v n
  have hfc := anisoGaussian_contDiff.continuous
  have hlogc := continuous_gradient_log anisoGaussian_contDiff anisoGaussian_pos
  have hgfc : Continuous (gradient anisoGaussian) :=
    (InnerProductSpace.toDual ℝ V3).symm.continuous.comp
      (anisoGaussian_contDiff.continuous_fderiv one_ne_zero)
  have hgf_le : ∀ v i, |gradient anisoGaussian v i| ≤
      2 * (1 + ‖v‖) * Real.exp (-(2⁻¹ : ℝ) * ‖v‖ ^ 2) := fun v i => by
    have h1 : |gradient anisoGaussian v i| ≤ ‖gradient anisoGaussian v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient anisoGaussian v) i
    exact h1.trans (norm_gradient_anisoGaussian_le v)
  have hgf_le2 : ∀ v i, |gradient anisoGaussian v i| ≤
      2 * (1 + ‖v‖) ^ 2 * Real.exp (-(2⁻¹ : ℝ) * ‖v‖ ^ 2) := fun v i =>
    (hgf_le v i).trans (by
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
      nlinarith [norm_nonneg v])
  have hf_le2 : ∀ v, anisoGaussian v ≤
      (1 + ‖v‖) ^ 2 * Real.exp (-(2⁻¹ : ℝ) * ‖v‖ ^ 2) := fun v =>
    (anisoGaussian_le_exp v).trans (le_mul_of_one_le_left (Real.exp_nonneg _)
      (by nlinarith [norm_nonneg v]))
  have hff_le : ∀ p : V3 × V3, anisoGaussian p.1 * anisoGaussian p.2 ≤
      Real.exp (-(2⁻¹ : ℝ) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) := fun p => by
    calc anisoGaussian p.1 * anisoGaussian p.2
        ≤ Real.exp (-(2⁻¹ : ℝ) * ‖p.1‖ ^ 2) * Real.exp (-(2⁻¹ : ℝ) * ‖p.2‖ ^ 2) :=
          mul_le_mul (anisoGaussian_le_exp p.1) (anisoGaussian_le_exp p.2)
            (anisoGaussian_pos p.2).le (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hq_cont : Continuous fun p : V3 × V3 =>
      landauQuadForm γ (p.1 - p.2) (gradient (fun v => Real.log (anisoGaussian v)) p.1) := by
    have hpow : Continuous fun p : V3 × V3 => ‖p.1 - p.2‖ ^ γ :=
      ((continuous_fst.sub continuous_snd).norm).rpow_const fun _ => Or.inr hγ_lo
    have hmid : Continuous fun p : V3 × V3 =>
        ‖p.1 - p.2‖ ^ 2 * ‖gradient (fun v => Real.log (anisoGaussian v)) p.1‖ ^ 2 -
        ⟪p.1 - p.2, gradient (fun v => Real.log (anisoGaussian v)) p.1⟫ ^ 2 :=
      (((continuous_fst.sub continuous_snd).norm.pow 2).mul
        ((hlogc.comp continuous_fst).norm.pow 2)).sub
        (((continuous_fst.sub continuous_snd).inner (hlogc.comp continuous_fst)).pow 2)
    exact (hpow.mul hmid).congr fun p => (landauQuadForm_eq_norm γ _ _).symm
  have hconv : ∀ v : V3, Integrable fun w : V3 =>
      landauQuadForm γ (v - w) (gradient (fun z => Real.log (anisoGaussian z)) v) *
        anisoGaussian w := fun v => by
    refine ((h1d (γ + 2) hs2 v 0).const_mul
      (‖gradient (fun z => Real.log (anisoGaussian z)) v‖ ^ 2)).mono'
      ((hq_cont.comp (continuous_const.prodMk continuous_id)).mul hfc).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (landauQuadForm_nonneg _ _ _) (anisoGaussian_pos w).le)]
    have hq := landauQuadForm_le γ (v - w) (gradient (fun z => Real.log (anisoGaussian z)) v)
    simp only [pow_zero, one_mul]
    nlinarith [anisoGaussian_pos w]
  have hdiag : Integrable fun p : V3 × V3 =>
      anisoGaussian p.1 * anisoGaussian p.2 *
        landauQuadForm γ (p.1 - p.2) (gradient (fun v => Real.log (anisoGaussian v)) p.1) := by
    refine (hpair2.const_mul 4).mono'
      (((hfc.comp continuous_fst).mul (hfc.comp continuous_snd)).mul hq_cont).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_pos (anisoGaussian_pos p.1) (anisoGaussian_pos p.2)).le
      (landauQuadForm_nonneg _ _ _))]
    have hq := landauQuadForm_le γ (p.1 - p.2) (gradient (fun v => Real.log (anisoGaussian v)) p.1)
    have hg : ‖gradient (fun v => Real.log (anisoGaussian v)) p.1‖ ^ 2 ≤ 4 * (1 + ‖p.1‖) ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_log_anisoGaussian_le p.1) 2
      linarith
    calc _ ≤ Real.exp (-(2⁻¹ : ℝ) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) *
            (‖p.1 - p.2‖ ^ (γ + 2) * (4 * (1 + ‖p.1‖) ^ 2)) :=
          mul_le_mul (hff_le p) (hq.trans (mul_le_mul_of_nonneg_left hg (by positivity)))
            (landauQuadForm_nonneg _ _ _) (Real.exp_nonneg _)
      _ ≤ _ := by
          have : (1 : ℝ) ≤ (1 + ‖p.2‖) ^ 2 := by nlinarith [norm_nonneg p.2]
          have : 0 ≤ ‖p.1 - p.2‖ ^ (γ + 2) * (1 + ‖p.1‖) ^ 2 *
              Real.exp (-(2⁻¹ : ℝ) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) := by positivity
          nlinarith
  have hconv_v : Integrable fun v : V3 =>
      anisoGaussian v * convolvedLandauQuadForm γ anisoGaussian v
        (gradient (fun z => Real.log (anisoGaussian z)) v) :=
    hdiag.integral_prod_left.congr (ae_of_all _ fun v => by
      dsimp only
      unfold convolvedLandauQuadForm
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun w => by ring))
  have hcross := anisoGaussian_hard_cross_integrable hγ_lo
  have hcoord_gc : ∀ k : Fin 3, Continuous fun v : V3 => gradient anisoGaussian v k :=
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hgfc
  have hda_bd := abs_fderiv_landauMatrix_entry_le_nonneg hγ_lo
  have hdb_bd := abs_fderiv_landauDrift_coord_le_nonneg hγ_lo
  have hprod_a : ∀ (v : V3) (i j : Fin 3),
      Integrable fun w : V3 => landauMatrix γ (v - w) i j * anisoGaussian w := fun v i j =>
    ((h1d (γ + 2) hs2 v 0).const_mul 2).mono'
      (((contDiff_landauMatrix_entry_of_nonneg hγ_lo i j).continuous.comp
        (continuous_const.sub continuous_id)).mul hfc).aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (anisoGaussian_pos w)]
        simp only [pow_zero, one_mul]
        calc |landauMatrix γ (v - w) i j| * anisoGaussian w
            ≤ (2 * ‖v - w‖ ^ (γ + 2)) * anisoGaussian w :=
              mul_le_mul_of_nonneg_right (abs_landauMatrix_le_all γ (v - w) i j)
                (anisoGaussian_pos w).le
          _ = 2 * (‖v - w‖ ^ (γ + 2) * anisoGaussian w) := by ring)
  have hda_f : ∀ (v : V3) (i j : Fin 3),
      Integrable fun w : V3 =>
        fderiv ℝ (fun z : V3 => landauMatrix γ z i j) (v - w)
          (EuclideanSpace.single j 1) * anisoGaussian w := fun v i j =>
    ((h1d (γ + 1) hs1 v 0).const_mul (2 * |γ| + 4)).mono'
      ((((contDiff_landauMatrix_entry_of_nonneg hγ_lo i j).continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id) |>.clm_apply continuous_const).mul
          hfc).aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (anisoGaussian_pos w)]
        simp only [pow_zero, one_mul]
        calc _ ≤ ((2 * |γ| + 4) * ‖v - w‖ ^ (γ + 1)) * anisoGaussian w :=
              mul_le_mul_of_nonneg_right (hda_bd (v - w) i j) (anisoGaussian_pos w).le
          _ = (2 * |γ| + 4) * (‖v - w‖ ^ (γ + 1) * anisoGaussian w) := by ring)
  have hprod_b : ∀ (w : V3) (i : Fin 3),
      Integrable fun v : V3 => landauDrift γ (v - w) i * anisoGaussian v := fun w i => by
    have hsub := ((measurePreserving_sub_right_V3 w).integrable_comp_emb
      (MeasurableEquiv.subRight w).measurableEmbedding).2
      ((integrable_norm_rpow_mul_one_add_norm_pow_mul_exp hs1
        (by norm_num : (0 : ℝ) < 1 / 4) 0).const_mul (2 * Real.exp (‖w‖ ^ 2 / 2)))
    refine hsub.mono'
      (((contDiff_landauDrift_coord_of_nonneg hγ_lo i).continuous.comp
        (continuous_id.sub continuous_const)).mul hfc).aestronglyMeasurable
      (ae_of_all _ fun v => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (anisoGaussian_pos v)]
        have hexp : -(2⁻¹ : ℝ) * ‖v‖ ^ 2 ≤ ‖w‖ ^ 2 / 2 + -(1 / 4) * ‖v - w‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v w) 2
          nlinarith [sq_nonneg (‖v‖ - ‖w‖)]
        calc |landauDrift γ (v - w) i| * anisoGaussian v
            ≤ (2 * ‖v - w‖ ^ (γ + 1)) * Real.exp (‖w‖ ^ 2 / 2 + -(1 / 4) * ‖v - w‖ ^ 2) :=
              mul_le_mul (abs_landauDrift_coord_le γ (v - w) i)
                ((anisoGaussian_le_exp v).trans (Real.exp_le_exp.2 hexp))
                (anisoGaussian_pos v).le (by positivity)
          _ = 2 * Real.exp (‖w‖ ^ 2 / 2) *
                (‖v - w‖ ^ (γ + 1) * ((1 + ‖v - w‖) ^ 0 * Real.exp (-(1 / 4) * ‖v - w‖ ^ 2))) := by
              rw [Real.exp_add]; simp only [pow_zero, one_mul]; ring)
  have hdb_f : ∀ (w : V3) (i : Fin 3),
      Integrable fun v : V3 =>
        fderiv ℝ (fun z : V3 => landauDrift γ z i) (v - w)
          (EuclideanSpace.single i 1) * anisoGaussian v := fun w i => by
    have hsub := ((measurePreserving_sub_right_V3 w).integrable_comp_emb
      (MeasurableEquiv.subRight w).measurableEmbedding).2
      ((integrable_norm_rpow_mul_one_add_norm_pow_mul_exp hs0
        (by norm_num : (0 : ℝ) < 1 / 4) 0).const_mul ((2 * |γ| + 2) * Real.exp (‖w‖ ^ 2 / 2)))
    refine hsub.mono'
      ((((contDiff_landauDrift_coord_of_nonneg hγ_lo i).continuous_fderiv one_ne_zero).comp
        (continuous_id.sub continuous_const) |>.clm_apply continuous_const).mul
          hfc).aestronglyMeasurable
      (ae_of_all _ fun v => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (anisoGaussian_pos v)]
        have hexp : -(2⁻¹ : ℝ) * ‖v‖ ^ 2 ≤ ‖w‖ ^ 2 / 2 + -(1 / 4) * ‖v - w‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v w) 2
          nlinarith [sq_nonneg (‖v‖ - ‖w‖)]
        calc _ ≤ ((2 * |γ| + 2) * ‖v - w‖ ^ γ) *
                Real.exp (‖w‖ ^ 2 / 2 + -(1 / 4) * ‖v - w‖ ^ 2) :=
              mul_le_mul (hdb_bd (v - w) i)
                ((anisoGaussian_le_exp v).trans (Real.exp_le_exp.2 hexp))
                (anisoGaussian_pos v).le (by positivity)
          _ = (2 * |γ| + 2) * Real.exp (‖w‖ ^ 2 / 2) *
                (‖v - w‖ ^ γ * ((1 + ‖v - w‖) ^ 0 * Real.exp (-(1 / 4) * ‖v - w‖ ^ 2))) := by
              rw [Real.exp_add]; simp only [pow_zero, one_mul]; ring)
  have hcross_entry : ∀ i j : Fin 3,
      Integrable fun p : V3 × V3 =>
        gradient anisoGaussian p.1 i * (landauMatrix γ (p.1 - p.2) i j * gradient anisoGaussian p.2 j) :=
    fun i j => (hpair2.const_mul 8).mono'
      (((hcoord_gc i).comp continuous_fst).mul
        (((contDiff_landauMatrix_entry_of_nonneg hγ_lo i j).continuous.comp
          (continuous_fst.sub continuous_snd)).mul ((hcoord_gc j).comp continuous_snd))).aestronglyMeasurable
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |gradient anisoGaussian p.1 i| * (|landauMatrix γ (p.1 - p.2) i j| *
                |gradient anisoGaussian p.2 j|)
            ≤ (2 * (1 + ‖p.1‖) ^ 2 * Real.exp (-(2⁻¹ : ℝ) * ‖p.1‖ ^ 2)) *
                ((2 * ‖p.1 - p.2‖ ^ (γ + 2)) *
                  (2 * (1 + ‖p.2‖) ^ 2 * Real.exp (-(2⁻¹ : ℝ) * ‖p.2‖ ^ 2))) :=
              mul_le_mul (hgf_le2 p.1 i)
                (mul_le_mul (abs_landauMatrix_le_all γ (p.1 - p.2) i j) (hgf_le2 p.2 j)
                  (abs_nonneg _) (by positivity))
                (by positivity) (by positivity)
          _ = 8 * (‖p.1 - p.2‖ ^ (γ + 2) * ((1 + ‖p.1‖) ^ 2 * (1 + ‖p.2‖) ^ 2 *
                Real.exp (-(2⁻¹ : ℝ) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)))) := by
              rw [show -(2⁻¹ : ℝ) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) =
                -(2⁻¹ : ℝ) * ‖p.1‖ ^ 2 + -(2⁻¹ : ℝ) * ‖p.2‖ ^ 2 by ring, Real.exp_add]; ring)
  have hcross_da : ∀ i j : Fin 3,
      Integrable fun p : V3 × V3 =>
        gradient anisoGaussian p.1 i *
          (fderiv ℝ (fun z : V3 => landauMatrix γ z i j) (p.1 - p.2)
            (EuclideanSpace.single j 1) * anisoGaussian p.2) :=
    fun i j => (hpair1.const_mul (2 * (2 * |γ| + 4))).mono'
      (((hcoord_gc i).comp continuous_fst).mul
        ((((contDiff_landauMatrix_entry_of_nonneg hγ_lo i j).continuous_fderiv one_ne_zero).comp
          (continuous_fst.sub continuous_snd) |>.clm_apply continuous_const).mul
          (hfc.comp continuous_snd))).aestronglyMeasurable
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (anisoGaussian_pos p.2)]
        calc _ ≤ (2 * (1 + ‖p.1‖) ^ 2 * Real.exp (-(2⁻¹ : ℝ) * ‖p.1‖ ^ 2)) *
                (((2 * |γ| + 4) * ‖p.1 - p.2‖ ^ (γ + 1)) *
                  ((1 + ‖p.2‖) ^ 2 * Real.exp (-(2⁻¹ : ℝ) * ‖p.2‖ ^ 2))) :=
              mul_le_mul (hgf_le2 p.1 i)
                (mul_le_mul (hda_bd (p.1 - p.2) i j) (hf_le2 p.2)
                  (anisoGaussian_pos p.2).le (by positivity))
                (mul_nonneg (abs_nonneg _) (anisoGaussian_pos p.2).le) (by positivity)
          _ = 2 * (2 * |γ| + 4) * (‖p.1 - p.2‖ ^ (γ + 1) * ((1 + ‖p.1‖) ^ 2 * (1 + ‖p.2‖) ^ 2 *
                Real.exp (-(2⁻¹ : ℝ) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)))) := by
              rw [show -(2⁻¹ : ℝ) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) =
                -(2⁻¹ : ℝ) * ‖p.1‖ ^ 2 + -(2⁻¹ : ℝ) * ‖p.2‖ ^ 2 by ring, Real.exp_add]; ring)
  have hdrift_entry : ∀ i : Fin 3,
      Integrable fun p : V3 × V3 =>
        gradient anisoGaussian p.1 i * (landauDrift γ (p.1 - p.2) i * anisoGaussian p.2) :=
    fun i => (hpair1.const_mul 4).mono'
      (((hcoord_gc i).comp continuous_fst).mul
        (((contDiff_landauDrift_coord_of_nonneg hγ_lo i).continuous.comp
          (continuous_fst.sub continuous_snd)).mul (hfc.comp continuous_snd))).aestronglyMeasurable
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (anisoGaussian_pos p.2)]
        calc _ ≤ (2 * (1 + ‖p.1‖) ^ 2 * Real.exp (-(2⁻¹ : ℝ) * ‖p.1‖ ^ 2)) *
                ((2 * ‖p.1 - p.2‖ ^ (γ + 1)) *
                  ((1 + ‖p.2‖) ^ 2 * Real.exp (-(2⁻¹ : ℝ) * ‖p.2‖ ^ 2))) :=
              mul_le_mul (hgf_le2 p.1 i)
                (mul_le_mul (abs_landauDrift_coord_le γ (p.1 - p.2) i) (hf_le2 p.2)
                  (anisoGaussian_pos p.2).le (by positivity))
                (mul_nonneg (abs_nonneg _) (anisoGaussian_pos p.2).le) (by positivity)
          _ = 4 * (‖p.1 - p.2‖ ^ (γ + 1) * ((1 + ‖p.1‖) ^ 2 * (1 + ‖p.2‖) ^ 2 *
                Real.exp (-(2⁻¹ : ℝ) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)))) := by
              rw [show -(2⁻¹ : ℝ) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) =
                -(2⁻¹ : ℝ) * ‖p.1‖ ^ 2 + -(2⁻¹ : ℝ) * ‖p.2‖ ^ 2 by ring, Real.exp_add]; ring)
  have hdb_p : ∀ i : Fin 3,
      Integrable fun p : V3 × V3 =>
        fderiv ℝ (fun z : V3 => landauDrift γ z i) (p.1 - p.2)
          (EuclideanSpace.single i 1) * (anisoGaussian p.1 * anisoGaussian p.2) :=
    fun i => (hpair0.const_mul (2 * |γ| + 2)).mono'
      ((((contDiff_landauDrift_coord_of_nonneg hγ_lo i).continuous_fderiv one_ne_zero).comp
        (continuous_fst.sub continuous_snd) |>.clm_apply continuous_const).mul
          ((hfc.comp continuous_fst).mul (hfc.comp continuous_snd))).aestronglyMeasurable
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (anisoGaussian_pos p.1) (anisoGaussian_pos p.2))]
        calc _ ≤ ((2 * |γ| + 2) * ‖p.1 - p.2‖ ^ γ) *
                ((1 + ‖p.1‖) ^ 2 * (1 + ‖p.2‖) ^ 2 *
                  Real.exp (-(2⁻¹ : ℝ) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))) := by
              refine mul_le_mul (hdb_bd (p.1 - p.2) i) ?_
                (mul_pos (anisoGaussian_pos p.1) (anisoGaussian_pos p.2)).le (by positivity)
              have : (1 : ℝ) ≤ (1 + ‖p.1‖) ^ 2 * (1 + ‖p.2‖) ^ 2 := by
                nlinarith [norm_nonneg p.1, norm_nonneg p.2,
                  mul_nonneg (norm_nonneg p.1) (norm_nonneg p.2)]
              exact (hff_le p).trans (le_mul_of_one_le_left (Real.exp_nonneg _) this)
          _ = _ := by ring)
  have hpow_int : Integrable fun p : V3 × V3 =>
      ‖p.1 - p.2‖ ^ γ * (anisoGaussian p.1 * anisoGaussian p.2) :=
    hpair0.mono'
      ((((continuous_fst.sub continuous_snd).norm).rpow_const fun p => Or.inr hγ_lo).mul
        ((hfc.comp continuous_fst).mul (hfc.comp continuous_snd))).aestronglyMeasurable
      (ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (mul_pos (anisoGaussian_pos p.1) (anisoGaussian_pos p.2)).le)]
        have : (1 : ℝ) ≤ (1 + ‖p.1‖) ^ 2 * (1 + ‖p.2‖) ^ 2 := by
          nlinarith [norm_nonneg p.1, norm_nonneg p.2,
            mul_nonneg (norm_nonneg p.1) (norm_nonneg p.2)]
        exact mul_le_mul_of_nonneg_left
          ((hff_le p).trans (le_mul_of_one_le_left (Real.exp_nonneg _) this))
          (Real.rpow_nonneg (norm_nonneg _) _))
  exact (dv_fisher_coercivity_hard hγ_lo hγ_hi anisoGaussian_contDiff anisoGaussian_pos
    anisoGaussian_integrable anisoGaussian_energy_integrable anisoGaussian_entropy_integrable
    hm hE0 le_rfl le_rfl le_rfl le_rfl
    hconv hconv_v hdiag hcross hprod_a hda_f hprod_b hdb_f hcross_entry hcross_da hdrift_entry
    hdb_p hpow_int).2

/-- Non-vacuous instantiation of `dv_maxwell_fisher_coercivity` (`γ = 0`) on `anisoGaussian` with
strictly positive relative Fisher information and entropy dissipation. -/
theorem anisoGaussian_maxwell_witness :
    let m := mass anisoGaussian
    let E := energy anisoGaussian
    let H := entropy anisoGaussian
    0 < 2⁻¹ * m * covEigLower m m E H 0 * relativeFisherInfo anisoGaussian ∧
      2⁻¹ * m * covEigLower m m E H 0 * relativeFisherInfo anisoGaussian ≤
        landauEntropyDissipation 0 anisoGaussian := by
  have hm := mass_pos_of_cont_pos anisoGaussian_integrable anisoGaussian_contDiff.continuous
    anisoGaussian_pos
  have hE0 : 0 ≤ energy anisoGaussian :=
    integral_nonneg fun v => mul_nonneg (sq_nonneg _) (anisoGaussian_pos v).le
  refine ⟨?_, ?_⟩
  · have hc := covEigLower_pos (M₀ := mass anisoGaussian) (M₁ := mass anisoGaussian)
      (E₀ := energy anisoGaussian) (H₀ := entropy anisoGaussian) (α := 0) hm hm
    have hr := relativeFisherInfo_anisoGaussian_pos
    positivity
  · exact (dv_maxwell_fisher_coercivity anisoGaussian_contDiff anisoGaussian_pos
      anisoGaussian_integrable anisoGaussian_energy_integrable anisoGaussian_entropy_integrable
      (anisoGaussian_dissipation_integrable isLandauExponent_maxwell)
      hm hm hE0 le_rfl le_rfl le_rfl le_rfl).2

end TruthMines.Core.Analysis.FluidKinetic.LandauCoulomb
