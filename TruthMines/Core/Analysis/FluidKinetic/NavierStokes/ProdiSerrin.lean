module

public import TruthMines.Core.Analysis.FluidKinetic.NavierStokes.SobolevInterp
public import TruthMines.Core.Analysis.FluidKinetic.NavierStokes.StrongBKM

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prodi–Serrin Regularity, Continuation, and Weak–Strong Uniqueness on `𝕋³`

This module establishes the classical Prodi–Serrin regularity, continuation, blow-up, and
`L^p_t L^q_x` weak–strong uniqueness theorems for the 3D periodic incompressible Navier–Stokes
equations on `𝕋³ = (ℝ/ℤ)³`, building on the `L^q` interpolation, Agmon, and Serrin trilinear
estimates in `SobolevInterp.lean` and the local strong well-posedness and BKM criterion in
`StrongBKM.lean`:

* `IsStrongSolution.hasDerivWithinAt_h1` and `IsStrongSolution.enstrophy_eq`: exact `H¹`
  differential equation and enstrophy balance identity for strong `H^m` solutions (`m ≥ 3`).
* `prodi_serrin_h1_bound` and `prodi_serrin_l2_h2_bound`: uniform `H¹(𝕋³)³` enstrophy bound and
  `L²([0, T); H²(𝕋³)³)` dissipation bound under `HasProdiSerrinNorm p q T` for any Prodi–Serrin
  pair `(p, q)` (`2 ≤ p < ∞`, `3 < q ≤ ∞`, `2/p + 3/q = 1`).
* `conv_h1_le_agmon` and `conv_h2_le_tame`: bilinear convective estimates
  `‖B(u, u)‖_{H¹} ≤ C ‖u‖_{H¹}^{1/2} ‖u‖_{H²}^{3/2}` and `‖B(u, u)‖_{H²} ≤ C ‖u‖_{H²} ‖u‖_{H³}`.
* `prodi_serrin_h2_bound`, `prodi_serrin_h3_bound`, and `prodi_serrin_hm_bound`: unconditional
  heat-semigroup smoothing bootstrap `H¹ → H² → H³ → H^m` (the final step via
  `bkm_bound_of_integrable_vorticity`).
* `prodi_serrin_continuation` and `prodi_serrin_blowup`: classical Prodi–Serrin continuation
  past `T` and contrapositive blow-up criterion `∫⁻₀^{T*} ‖u(t)‖_{L^q}^p dt = ⊤` when
  `T* = maximalStrongTime < ⊤`.
* `prodi_serrin_weak_is_strong`, `prodi_serrin_weak_strong_uniqueness`, and
  `prodi_serrin_energy_eq`: for initial data `u₀ ∈ H^m(𝕋³)³` (`m ≥ 3`), any Leray–Hopf weak
  solution satisfying the Prodi–Serrin `L^p_t L^q_x` condition on `[0, T]` coincides with the
  unique strong solution, equals every other Leray–Hopf weak solution sharing `u₀`, and obeys
  exact `L²` energy equality on `[0, T]`.
* `hasProdiSerrinNorm_singleMode`, `prodi_serrin_witness_singleMode`, and
  `exists_prodi_serrin_crossMode`: non-vacuous concrete instantiations including the exponent
  pairs `(2, ⊤)`, `(4, 6)`, and `(8, 4)` and the nonlinear cross-mode flow.

References:
* G. Prodi, *Un teorema di unicità per le equazioni di Navier–Stokes*, Ann. Mat. Pura Appl. 48
  (1959), 173–182.
* J. Serrin, *On the interior regularity of weak solutions of the Navier–Stokes equations*,
  Arch. Ration. Mech. Anal. 9 (1962), 187–195.
* O. A. Ladyzhenskaya, *Uniqueness and smoothness of generalized solutions of Navier–Stokes
  equations*, Zap. Nauchn. Sem. LOMI 5 (1967), 169–185.
* J. C. Robinson, J. L. Rodrigo, and W. Sadowski, *The Three-Dimensional Navier–Stokes Equations:
  Classical Theory*, Ch. 6 and Ch. 8.
-/

@[expose] public section

namespace TruthMines.Core.Analysis.FluidKinetic.NavierStokes

noncomputable section

open Filter Topology Set MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace TruthMines.Core.Geometry.EuclideanPeriodization

/-! ## Local Helpers -/

private theorem eLpNorm_eq_lintegral_rpow {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} {f : α → E} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ = (∫⁻ a, ‖f a‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_eLpNorm' hp0 hptop hf, eLpNorm'_eq_lintegral_enorm]

private theorem isRealValued_inclusionCLM {s t : ℝ} (hst : t ≤ s)
    {f : PeriodicSobolev 3 s} (hf : PeriodicSobolev.IsRealValued f) :
    PeriodicSobolev.IsRealValued (PeriodicSobolev.inclusionCLM hst f) := fun k => by
  simpa only [PeriodicSobolev.coeff_inclusionCLM] using hf k

private theorem isRealVec_inclusionVec {s t : ℝ} (hst : t ≤ s)
    {u : PeriodicSobolevVec 3 s} (hu : IsRealVec u) :
    IsRealVec (inclusionVec hst u) := fun i k => by
  simpa only [coeff_inclusionVec] using hu i k

private theorem norm_inclusionVec_le {s t : ℝ} (hst : t ≤ s) (u : PeriodicSobolevVec 3 s) :
    ‖inclusionVec hst u‖ ≤ ‖u‖ := by
  have hsq : ‖inclusionVec hst u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (PeriodicSobolev.norm_inclusionCLM_le hst (u i)) 2
  exact le_of_sq_le_sq hsq (norm_nonneg u)

private noncomputable def sobolevCoeffCLM (s : ℝ) (k : Fin 3 → ℤ) :
    PeriodicSobolev 3 s →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => f.coeff k
      map_add' := fun f g => PeriodicSobolev.coeff_add f g k
      map_smul' := fun c f => PeriodicSobolev.coeff_smul c f k }
    (sobolevWeight (-s) k)
    (fun f => by
      have hsq : ‖f.coeff k‖ ^ 2 ≤ (sobolevWeight (-s) k * ‖f‖) ^ 2 := by
        rw [mul_pow, PeriodicSobolev.norm_sq_eq_tsum, sobolevWeight_sq]
        have hle := f.summable_norm_sq.le_tsum k (fun _ _ => by positivity)
        have hmul := mul_le_mul_of_nonneg_left hle
          (Real.rpow_nonneg (one_add_norm_torusFreq_sq_pos k).le (-s))
        rw [← mul_assoc, ← Real.rpow_add (one_add_norm_torusFreq_sq_pos k), neg_add_cancel,
            Real.rpow_zero, one_mul] at hmul
        exact hmul
      exact le_of_sq_le_sq hsq (mul_nonneg (sobolevWeight_pos (-s) k).le (norm_nonneg f)))

private theorem coeff_modeVec (s : ℝ) (i j : Fin 3) (k m : Fin 3 → ℤ) :
    (modeVec s i k j).coeff m = if j = i ∧ m = k then 1 else 0 := by
  dsimp only [modeVec]
  split_ifs with h1 h2 h3
  · rw [PeriodicSobolev.coeff_mode]; exact ite_eq_left h2.2
  · rw [PeriodicSobolev.coeff_mode]; exact ite_eq_right fun hm => h2 ⟨h1, hm⟩
  · exact absurd h3.1 h1
  · exact PeriodicSobolev.coeff_zero m

private theorem intervalIntegrable_duhamel_of_continuousOn {ν : ℝ} (hν : 0 < ν) {m : ℕ}
    {r : ℝ} (hr : 0 ≤ r) {f : ℝ → PeriodicSobolevVec 3 ((m : ℝ) - 1)}
    (hf_cont : ContinuousOn f (Icc 0 r)) :
    IntervalIntegrable (fun s => heatSemigroupSmoothHm ν (r - s) m (f s)) volume 0 r := by
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  set B : ℝ := max B₀ 0
  have hB_nn : 0 ≤ B := le_max_right B₀ 0
  have hf_bd : ∀ s ∈ Icc 0 r, ‖f s‖ ≤ B := fun s hs => (hB₀ s hs).trans (le_max_left B₀ 0)
  have hmeas_Ioc : AEStronglyMeasurable (fun s => heatSemigroupSmoothHm ν (r - s) m (f s))
      (volume.restrict (Ioc 0 r)) := by
    let g : ℕ → ℝ → PeriodicSobolevVec 3 m := fun R s =>
      freqCutoffVec m m R (heatSemigroupSmoothHm ν (r - s) m (f s))
    have hpt_lim : ∀ᵐ s ∂(volume.restrict (Ioc 0 r)),
        Tendsto (fun R : ℕ => g R s) atTop (𝓝 (heatSemigroupSmoothHm ν (r - s) m (f s))) :=
      ae_of_all _ fun s => tendsto_freqCutoffVec _
    have hgm : ∀ R : ℕ, AEStronglyMeasurable (g R) (volume.restrict (Ioc 0 r)) := fun R => by
      have hae : (fun s => g R s) =ᵐ[volume.restrict (Ioc 0 r)]
          fun s => ∑ i : Fin 3, ∑ k ∈ freqCube 3 R,
            ((heatKernel ν (r - s) k : ℂ) * (f s i).coeff k) • modeVec m i k := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae (show ∀ᵐ s : ℝ, s ≠ r by rw [ae_iff]; simp)] with s hs hne
        have hsr : s < r := lt_of_le_of_ne hs.2 hne
        apply PiLp.ext; intro j; apply PeriodicSobolev.ext_coeff; intro q
        change (freqCutoffCLM m m R (heatSemigroupSmoothHm ν (r - s) m (f s) j)).coeff q = _
        rw [coeff_freqCutoffCLM, coeff_heatSemigroupSmoothHm hν (sub_pos.mpr hsr)]
        have hsum : (∑ i : Fin 3, ∑ k ∈ freqCube 3 R,
            ((heatKernel ν (r - s) k : ℂ) * (f s i).coeff k) • modeVec m i k) j =
            ∑ i : Fin 3, ∑ k ∈ freqCube 3 R,
              ((heatKernel ν (r - s) k : ℂ) * (f s i).coeff k) • (modeVec m i k j) := by
          simp [Finset.sum_apply]
        rw [hsum, PeriodicSobolev.coeff_sum]
        simp_rw [PeriodicSobolev.coeff_sum, PeriodicSobolev.coeff_smul, coeff_modeVec]
        by_cases hq : q ∈ freqCube 3 R
        · rw [ite_eq_left hq, Finset.sum_eq_single j]
          · rw [Finset.sum_eq_single q]
            · simp
            · intro k _ hkq; simp [hkq.symm]
            · intro hq'; exact absurd hq hq'
          · intro i _ hij; refine Finset.sum_eq_zero fun k _ => ?_; simp [hij.symm]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · rw [ite_eq_right hq]
          refine (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k hk => ?_).symm
          simp [show q ≠ k from fun h => hq (h ▸ hk)]
      refine AEStronglyMeasurable.congr ?_ hae.symm
      refine Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
      have hc_ker : AEStronglyMeasurable (fun s : ℝ => (heatKernel ν (r - s) k : ℂ))
          (volume.restrict (Ioc 0 r)) :=
        (Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))).aestronglyMeasurable
      have hc_cf : AEStronglyMeasurable (fun s : ℝ => (f s i).coeff k)
          (volume.restrict (Ioc 0 r)) :=
        (((sobolevCoeffCLM ((m : ℝ) - 1) k).continuous.comp
          (PiLp.continuous_apply 2 (fun _ : Fin 3 => PeriodicSobolev 3 ((m : ℝ) - 1)) i)).comp_continuousOn
          hf_cont).aestronglyMeasurable measurableSet_Icc |>.mono_set Ioc_subset_Icc_self
      exact (hc_ker.mul hc_cf).smul_const (modeVec m i k)
    exact aestronglyMeasurable_of_tendsto_ae atTop hgm hpt_lim
  have hpow : IntervalIntegrable (fun s : ℝ => (r - s) ^ (-(1 / 2 : ℝ))) volume 0 r := by
    have h0 : IntervalIntegrable (fun τ : ℝ => τ ^ (-(1 / 2 : ℝ))) volume 0 r :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    simpa [sub_zero, sub_self] using (h0.comp_sub_left r).symm
  have hdom : IntervalIntegrable (fun s : ℝ => B * (1 + ν ^ (-(1 / 2 : ℝ)) * (r - s) ^ (-(1 / 2 : ℝ))))
      volume 0 r :=
    ((intervalIntegrable_const (c := (1 : ℝ))).add (hpow.const_mul (ν ^ (-(1 / 2 : ℝ))))).const_mul B
  refine IntervalIntegrable.mono_fun' hdom (by rw [uIoc_of_le hr]; exact hmeas_Ioc) ?_
  rw [uIoc_of_le hr]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (show ∀ᵐ s : ℝ, s ≠ r by rw [ae_iff]; simp)] with s hs hne
  have hst : 0 < r - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
  calc ‖heatSemigroupSmoothHm ν (r - s) m (f s)‖
      ≤ (1 + (ν * (r - s)) ^ (-(1 / 2 : ℝ))) * ‖f s‖ := norm_heatSemigroupSmoothHm_le hν hst m (f s)
    _ ≤ (1 + (ν * (r - s)) ^ (-(1 / 2 : ℝ))) * B :=
        mul_le_mul_of_nonneg_left (hf_bd s (Ioc_subset_Icc_self hs)) (by positivity)
    _ = B * (1 + ν ^ (-(1 / 2 : ℝ)) * (r - s) ^ (-(1 / 2 : ℝ))) := by
        rw [Real.mul_rpow hν.le hst.le]; ring

/-! ## Elementary Singular Beta-Type Integral Bounds -/

private theorem integral_rpow_neg_half_neg_three_quarter_le {r : ℝ} (hr : 0 < r) :
    ∫ s in (0 : ℝ)..r, (r - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(3 / 4 : ℝ)) ≤
      12 * r ^ (-(1 / 4 : ℝ)) := by
  have hmid : 0 < r / 2 := half_pos hr
  have h1_int : IntervalIntegrable (fun s => (r - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(3 / 4 : ℝ)))
      volume 0 (r / 2) := by
    have hpow : IntervalIntegrable (fun s : ℝ => s ^ (-(3 / 4 : ℝ))) volume 0 (r / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    refine (hpow.const_mul ((r / 2) ^ (-(1 / 2 : ℝ)))).mono_fun' ?_ ?_
    · rw [uIoc_of_le hmid.le]
      exact (((continuous_const.sub continuous_id).measurable.pow_const _).mul
        (measurable_id.pow_const _)).aestronglyMeasurable
    · rw [uIoc_of_le hmid.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (by linarith [hs.2] : s ≤ r)) _) (Real.rpow_nonneg hs.1.le _))]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hs.1.le _)
      exact Real.rpow_le_rpow_of_nonpos hmid (by linarith [hs.2]) (by norm_num)
  have h2_int : IntervalIntegrable (fun s => (r - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(3 / 4 : ℝ)))
      volume (r / 2) r := by
    have hpow : IntervalIntegrable (fun s : ℝ => (r - s) ^ (-(1 / 2 : ℝ))) volume (r / 2) r := by
      have h0 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 (r / 2) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have := h0.comp_sub_left r
      simpa [show r - r / 2 = r / 2 by ring, sub_self] using this.symm
    refine (hpow.const_mul ((r / 2) ^ (-(3 / 4 : ℝ)))).mono_fun' ?_ ?_
    · rw [uIoc_of_le (by linarith : r / 2 ≤ r)]
      exact (((continuous_const.sub continuous_id).measurable.pow_const _).mul
        (measurable_id.pow_const _)).aestronglyMeasurable
    · rw [uIoc_of_le (by linarith : r / 2 ≤ r)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _) (Real.rpow_nonneg (by linarith [hs.1] : 0 ≤ s) _)), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
      exact Real.rpow_le_rpow_of_nonpos hmid hs.1.le (by norm_num)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1_int h2_int]
  have hb1 : ∫ s in (0 : ℝ)..(r / 2), (r - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(3 / 4 : ℝ)) ≤
      8 * r ^ (-(1 / 4 : ℝ)) := by
    have hle : ∫ s in (0 : ℝ)..(r / 2), (r - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(3 / 4 : ℝ)) ≤
        ∫ s in (0 : ℝ)..(r / 2), (r / 2) ^ (-(1 / 2 : ℝ)) * s ^ (-(3 / 4 : ℝ)) := by
      rw [intervalIntegral.integral_of_le hmid.le, intervalIntegral.integral_of_le hmid.le]
      refine MeasureTheory.integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hmid.le).mp h1_int)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hmid.le).mp
          ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(3 / 4))).const_mul _)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hmid (by linarith [hs.2]) (by norm_num))
        (Real.rpow_nonneg hs.1.le _)
    have heval : ∫ s in (0 : ℝ)..(r / 2), (r / 2) ^ (-(1 / 2 : ℝ)) * s ^ (-(3 / 4 : ℝ)) =
        4 * (r / 2) ^ (-(1 / 4 : ℝ)) := by
      rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(3 / 4)))]
      simp only [show -(3 / 4 : ℝ) + 1 = 1 / 4 by norm_num,
        Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), sub_zero]
      rw [show (r / 2) ^ (-(1 / 2 : ℝ)) * ((r / 2) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ)) =
            4 * ((r / 2) ^ (-(1 / 2 : ℝ)) * (r / 2) ^ (1 / 4 : ℝ)) by ring,
          ← Real.rpow_add hmid]
      norm_num
    have h2pow : (r / 2) ^ (-(1 / 4 : ℝ)) ≤ 2 * r ^ (-(1 / 4 : ℝ)) := by
      rw [Real.div_rpow hr.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]
      have h2le : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      nlinarith [Real.rpow_nonneg hr.le (-(1 / 4 : ℝ))]
    linarith
  have hb2 : ∫ s in (r / 2)..r, (r - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(3 / 4 : ℝ)) ≤
      4 * r ^ (-(1 / 4 : ℝ)) := by
    have hle : ∫ s in (r / 2)..r, (r - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(3 / 4 : ℝ)) ≤
        ∫ s in (r / 2)..r, (r / 2) ^ (-(3 / 4 : ℝ)) * (r - s) ^ (-(1 / 2 : ℝ)) := by
      have hpow : IntervalIntegrable (fun s : ℝ => (r - s) ^ (-(1 / 2 : ℝ))) volume (r / 2) r := by
        have h0 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 (r / 2) :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num)
        simpa [show r - r / 2 = r / 2 by ring, sub_self] using (h0.comp_sub_left r).symm
      rw [intervalIntegral.integral_of_le (by linarith : r / 2 ≤ r),
          intervalIntegral.integral_of_le (by linarith : r / 2 ≤ r)]
      refine MeasureTheory.integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : r / 2 ≤ r)).mp h2_int)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : r / 2 ≤ r)).mp (hpow.const_mul _)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hmid hs.1.le (by norm_num))
        (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
    have heval : ∫ s in (r / 2)..r, (r / 2) ^ (-(3 / 4 : ℝ)) * (r - s) ^ (-(1 / 2 : ℝ)) =
        2 * (r / 2) ^ (-(1 / 4 : ℝ)) := by
      rw [intervalIntegral.integral_const_mul]
      have hcomp := intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) r
        (a := r / 2) (b := r)
      simp only [sub_self, show r - r / 2 = r / 2 by ring] at hcomp
      rw [hcomp, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2)))]
      simp only [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
        Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero]
      rw [show (r / 2) ^ (-(3 / 4 : ℝ)) * ((r / 2) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ)) =
            2 * ((r / 2) ^ (-(3 / 4 : ℝ)) * (r / 2) ^ (1 / 2 : ℝ)) by ring,
          ← Real.rpow_add hmid]
      norm_num
    have h2pow : (r / 2) ^ (-(1 / 4 : ℝ)) ≤ 2 * r ^ (-(1 / 4 : ℝ)) := by
      rw [Real.div_rpow hr.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]
      have h2le : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      nlinarith [Real.rpow_nonneg hr.le (-(1 / 4 : ℝ))]
    linarith
  linarith

private theorem integral_rpow_neg_half_neg_half_le {r : ℝ} (hr : 0 < r) :
    ∫ s in (0 : ℝ)..r, (r - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) ≤ 4 := by
  have hmid : 0 < r / 2 := half_pos hr
  have h1_int : IntervalIntegrable (fun s => (r - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)))
      volume 0 (r / 2) := by
    have hpow : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) volume 0 (r / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    refine (hpow.const_mul ((r / 2) ^ (-(1 / 2 : ℝ)))).mono_fun' ?_ ?_
    · rw [uIoc_of_le hmid.le]
      exact (((continuous_const.sub continuous_id).measurable.pow_const _).mul
        (measurable_id.pow_const _)).aestronglyMeasurable
    · rw [uIoc_of_le hmid.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (by linarith [hs.2] : s ≤ r)) _) (Real.rpow_nonneg hs.1.le _))]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hmid (by linarith [hs.2]) (by norm_num))
        (Real.rpow_nonneg hs.1.le _)
  have h2_int : IntervalIntegrable (fun s => (r - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)))
      volume (r / 2) r := by
    have hpow : IntervalIntegrable (fun s : ℝ => (r - s) ^ (-(1 / 2 : ℝ))) volume (r / 2) r := by
      have h0 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 (r / 2) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      simpa [show r - r / 2 = r / 2 by ring, sub_self] using (h0.comp_sub_left r).symm
    refine (hpow.const_mul ((r / 2) ^ (-(1 / 2 : ℝ)))).mono_fun' ?_ ?_
    · rw [uIoc_of_le (by linarith : r / 2 ≤ r)]
      exact (((continuous_const.sub continuous_id).measurable.pow_const _).mul
        (measurable_id.pow_const _)).aestronglyMeasurable
    · rw [uIoc_of_le (by linarith : r / 2 ≤ r)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _) (Real.rpow_nonneg (by linarith [hs.1] : 0 ≤ s) _)), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hmid hs.1.le (by norm_num))
        (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1_int h2_int]
  have hb1 : ∫ s in (0 : ℝ)..(r / 2), (r - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) ≤ 2 := by
    have hle : ∫ s in (0 : ℝ)..(r / 2), (r - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) ≤
        ∫ s in (0 : ℝ)..(r / 2), (r / 2) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) := by
      rw [intervalIntegral.integral_of_le hmid.le, intervalIntegral.integral_of_le hmid.le]
      refine MeasureTheory.integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hmid.le).mp h1_int)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hmid.le).mp
          ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul _)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hmid (by linarith [hs.2]) (by norm_num))
        (Real.rpow_nonneg hs.1.le _)
    have heval : ∫ s in (0 : ℝ)..(r / 2), (r / 2) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) = 2 := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2)))]
      simp only [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
        Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero]
      rw [show (r / 2) ^ (-(1 / 2 : ℝ)) * ((r / 2) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ)) =
            2 * ((r / 2) ^ (-(1 / 2 : ℝ)) * (r / 2) ^ (1 / 2 : ℝ)) by ring,
          ← Real.rpow_add hmid]
      norm_num
    linarith
  have hb2 : ∫ s in (r / 2)..r, (r - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) ≤ 2 := by
    have hpow : IntervalIntegrable (fun s : ℝ => (r - s) ^ (-(1 / 2 : ℝ))) volume (r / 2) r := by
      have h0 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 (r / 2) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      simpa [show r - r / 2 = r / 2 by ring, sub_self] using (h0.comp_sub_left r).symm
    have hle : ∫ s in (r / 2)..r, (r - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) ≤
        ∫ s in (r / 2)..r, (r / 2) ^ (-(1 / 2 : ℝ)) * (r - s) ^ (-(1 / 2 : ℝ)) := by
      rw [intervalIntegral.integral_of_le (by linarith : r / 2 ≤ r),
          intervalIntegral.integral_of_le (by linarith : r / 2 ≤ r)]
      refine MeasureTheory.integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : r / 2 ≤ r)).mp h2_int)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : r / 2 ≤ r)).mp (hpow.const_mul _)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hmid hs.1.le (by norm_num))
        (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
    have heval : ∫ s in (r / 2)..r, (r / 2) ^ (-(1 / 2 : ℝ)) * (r - s) ^ (-(1 / 2 : ℝ)) = 2 := by
      rw [intervalIntegral.integral_const_mul]
      have hcomp := intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) r
        (a := r / 2) (b := r)
      simp only [sub_self, show r - r / 2 = r / 2 by ring] at hcomp
      rw [hcomp, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2)))]
      simp only [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
        Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero]
      rw [show (r / 2) ^ (-(1 / 2 : ℝ)) * ((r / 2) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ)) =
            2 * ((r / 2) ^ (-(1 / 2 : ℝ)) * (r / 2) ^ (1 / 2 : ℝ)) by ring,
          ← Real.rpow_add hmid]
      norm_num
    linarith
  linarith

/-! ## Step 1: `H¹` Enstrophy Balance and `L²(0, T; H²)` Control -/

private theorem inclusionVec_lerayConvHm_eq {m : ℕ} (hm : 3 ≤ m)
    (u v : PeriodicSobolevVec 3 m) :
    inclusionVec (by linarith [show (3 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm] :
        (3 : ℝ) - 1 ≤ (m : ℝ) - 1) (lerayConvHm m hm u v) =
      lerayConvHm 3 le_rfl (inclusionVec (by exact_mod_cast hm : (3 : ℝ) ≤ m) u)
        (inclusionVec (by exact_mod_cast hm : (3 : ℝ) ≤ m) v) := by
  have h1 := inclusionVec_lerayConvHm m hm u v
  have h2 := inclusionVec_lerayConvHm 3 le_rfl
    (inclusionVec (by exact_mod_cast hm : (3 : ℝ) ≤ m) u)
    (inclusionVec (by exact_mod_cast hm : (3 : ℝ) ≤ m) v)
  simp only [inclusionVec_comp] at h2
  have h3 := h1.trans h2.symm
  apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
  have hk := congrArg (fun w : PeriodicSobolevVec 3 (-3) => (w i).coeff k) h3
  simpa only [coeff_inclusionVec] using hk

private theorem re_inner_h1_eq {a b : PeriodicSobolevVec 3 1} :
    (⟪a, b⟫_ℂ).re =
      (⟪inclusionVec (by norm_num : (0 : ℝ) ≤ 1) a,
        inclusionVec (by norm_num : (0 : ℝ) ≤ 1) b⟫_ℂ).re +
        ∑ i : Fin 3, ∑ j : Fin 3,
          (⟪partialDerivH1 j (a i), partialDerivH1 j (b i)⟫_ℂ).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 := PeriodicSobolev.hasSum_inner_eq (a i) (b i)
  have h1 := PeriodicSobolev.hasSum_inner_eq
    (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1) (a i))
    (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1) (b i))
  have hj : ∀ j : Fin 3, HasSum (fun k : Fin 3 → ℤ =>
      (((1 + ‖torusFreq k‖ ^ 2) ^ (0 : ℝ) : ℝ) : ℂ) *
        conj ((partialDerivH1 j (a i)).coeff k) * (partialDerivH1 j (b i)).coeff k)
      ⟪partialDerivH1 j (a i), partialDerivH1 j (b i)⟫_ℂ :=
    fun j => PeriodicSobolev.hasSum_inner_eq (partialDerivH1 j (a i)) (partialDerivH1 j (b i))
  have htot := h1.add (hasSum_sum (s := Finset.univ) fun j _ => hj j)
  have heq : ⟪a i, b i⟫_ℂ =
      ⟪PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1) (a i),
        PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1) (b i)⟫_ℂ +
      ∑ j : Fin 3, ⟪partialDerivH1 j (a i), partialDerivH1 j (b i)⟫_ℂ := by
    refine h0.unique (htot.congr_fun fun k => ?_)
    have hfreq : ∑ j : Fin 3, ((torusFreq k j : ℂ) ^ 2) = ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) := by
      rw [norm_torusFreq_sq]; push_cast
      exact Finset.sum_congr rfl fun j _ => by simp [torusFreq_apply]
    simp only [Real.rpow_one, Real.rpow_zero, Complex.ofReal_one, one_mul,
      PeriodicSobolev.coeff_inclusionCLM, coeff_partialDerivH1, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    have hsumj : ∑ j : Fin 3,
        (-Complex.I * (torusFreq k j : ℂ) * conj ((a i).coeff k)) *
          (Complex.I * (torusFreq k j : ℂ) * (b i).coeff k) =
        ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) * conj ((a i).coeff k) * (b i).coeff k := by
      calc _ = ∑ j : Fin 3, (torusFreq k j : ℂ) ^ 2 * conj ((a i).coeff k) * (b i).coeff k :=
            Finset.sum_congr rfl fun j _ => by ring_nf; rw [Complex.I_sq]; ring
        _ = (∑ j : Fin 3, (torusFreq k j : ℂ) ^ 2) * conj ((a i).coeff k) * (b i).coeff k := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
        _ = _ := by rw [hfreq]
    rw [hsumj]; push_cast; ring
  have := congrArg Complex.re heq
  have hinc : ∀ w : PeriodicSobolevVec 3 1,
      inclusionVec (by norm_num : (0 : ℝ) ≤ 1) w i =
        PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1) (w i) := fun w => by
    apply PeriodicSobolev.ext_coeff; intro k; simp
  rw [hinc a, hinc b]
  simpa only [Complex.add_re, Complex.re_sum] using this

private theorem sum_inner_partialDeriv_eq_inner_negLaplacian
    (a : PeriodicSobolevVec 3 1) (b : PeriodicSobolevVec 3 2) :
    ∑ i : Fin 3, ∑ j : Fin 3,
        (⟪partialDerivH1 j (a i), partialDerivH1 j (inclusionVec (by norm_num : (1 : ℝ) ≤ 2) b i)⟫_ℂ).re =
      (⟪inclusionVec (by norm_num : (0 : ℝ) ≤ 1) a, negLaplacianH2 b⟫_ℂ).re := by
  rw [PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hj : ∀ j : Fin 3, HasSum (fun k : Fin 3 → ℤ =>
      conj ((partialDerivH1 j (a i)).coeff k) * (partialDerivH1 j (inclusionVec (by norm_num : (1 : ℝ) ≤ 2) b i)).coeff k)
      ⟪partialDerivH1 j (a i), partialDerivH1 j (inclusionVec (by norm_num : (1 : ℝ) ≤ 2) b i)⟫_ℂ :=
    fun j => (PeriodicSobolev.hasSum_inner_eq _ _).congr_fun fun k => by
      simp [Real.rpow_zero]
  have hR : HasSum (fun k : Fin 3 → ℤ =>
      conj ((inclusionVec (by norm_num : (0 : ℝ) ≤ 1) a i).coeff k) * (negLaplacianH2 b i).coeff k)
      ⟪inclusionVec (by norm_num : (0 : ℝ) ≤ 1) a i, negLaplacianH2 b i⟫_ℂ :=
    (PeriodicSobolev.hasSum_inner_eq
      (inclusionVec (by norm_num : (0 : ℝ) ≤ 1) a i) (negLaplacianH2 b i)).congr_fun fun k => by
      simp [Real.rpow_zero]
  have heq : ∑ j : Fin 3, ⟪partialDerivH1 j (a i), partialDerivH1 j (inclusionVec (by norm_num : (1 : ℝ) ≤ 2) b i)⟫_ℂ =
      ⟪inclusionVec (by norm_num : (0 : ℝ) ≤ 1) a i, negLaplacianH2 b i⟫_ℂ := by
    refine (hasSum_sum fun j _ => hj j).unique (hR.congr_fun fun k => ?_)
    have hfreq : ∑ j : Fin 3, ((torusFreq k j : ℂ) ^ 2) = ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) := by
      rw [norm_torusFreq_sq]; push_cast
      exact Finset.sum_congr rfl fun j _ => by simp [torusFreq_apply]
    simp only [coeff_partialDerivH1, coeff_inclusionVec, coeff_negLaplacianH2, map_mul, Complex.conj_I, Complex.conj_ofReal]
    calc ∑ j : Fin 3, (-Complex.I * (torusFreq k j : ℂ) * conj ((a i).coeff k)) *
            (Complex.I * (torusFreq k j : ℂ) * (b i).coeff k)
        = (∑ j : Fin 3, (torusFreq k j : ℂ) ^ 2) * conj ((a i).coeff k) * (b i).coeff k := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring_nf; rw [Complex.I_sq]; ring
      _ = ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) * conj ((a i).coeff k) * (b i).coeff k := by rw [hfreq]
      _ = conj ((a i).coeff k) * (((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) * (b i).coeff k) := by ring
  have := congrArg Complex.re heq
  simpa only [Complex.re_sum] using this

private theorem gradNormSq_add_l2_eq_h1_sq (u : PeriodicSobolevVec 3 1) :
    ‖inclusionVec (by norm_num : (0 : ℝ) ≤ 1) u‖ ^ 2 +
        gradNormSq (inclusionVec (by norm_num : (0 : ℝ) ≤ 1) u) =
      ‖u‖ ^ 2 := by
  have h := re_inner_h1_eq (a := u) (b := u)
  have hself : ∀ {s : ℝ} (w : PeriodicSobolevVec 3 s), (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := fun w => by
    rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
  have hpd : ∑ i : Fin 3, ∑ j : Fin 3, (⟪partialDerivH1 j (u i), partialDerivH1 j (u i)⟫_ℂ).re =
      gradNormSq (inclusionVec (by norm_num : (0 : ℝ) ≤ 1) u) := by
    rw [gradNormSq_eq_sum_partialDeriv]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
  rw [hself u, hself (inclusionVec (by norm_num : (0 : ℝ) ≤ 1) u), hpd] at h
  linarith

/-- Every strong solution `u ∈ C([0, T]; H^m)` (`m ≥ 3`) satisfies the exact Navier–Stokes ODE
`u'(t) = -ν (-Δ) u(t) - B(u(t), u(t))` in `H¹(𝕋³)³`. -/
theorem IsStrongSolution.hasDerivWithinAt_h1 {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → PeriodicSobolevVec 3 m} (hu : IsStrongSolution ν u₀ hm T u) :
    ∀ t ∈ Icc 0 T,
      HasDerivWithinAt
        (fun s => inclusionVec (by exact_mod_cast (by omega : 1 ≤ m) : (1 : ℝ) ≤ m) (u s))
        (-ν • negLaplacianH3 (inclusionVec (by exact_mod_cast hm : (3 : ℝ) ≤ m) (u t)) -
          inclusionVec (by linarith [show (3 : ℝ) ≤ m by exact_mod_cast hm] : (1 : ℝ) ≤ (m : ℝ) - 1)
            (lerayConvHm m hm (u t) (u t)))
        (Icc 0 T) t := by
  have h1m : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have h3m : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h1m1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  let rhs : ℝ → PeriodicSobolevVec 3 1 := fun t =>
    -ν • negLaplacianH3 (inclusionVec h3m (u t)) -
      inclusionVec h1m1 (lerayConvHm m hm (u t) (u t))
  have hlap_cont : ContinuousOn (fun t => negLaplacianH3 (inclusionVec h3m (u t))) (Icc 0 T) :=
    (negLaplacianH3.comp (inclusionVec h3m)).continuous.comp_continuousOn hu.continuousOn
  have hconv_cont : ContinuousOn (fun t => inclusionVec h1m1 (lerayConvHm m hm (u t) (u t))) (Icc 0 T) :=
    ((inclusionVec h1m1).continuous.comp_continuousOn
      (((lerayConvHm m hm).continuous.comp_continuousOn hu.continuousOn).clm_apply hu.continuousOn))
  have hrhs_cont : ContinuousOn rhs (Icc 0 T) :=
    ((continuous_const_smul (-ν)).comp_continuousOn hlap_cont).sub hconv_cont
  have hmode_deriv : ∀ (i : Fin 3) (k : Fin 3 → ℤ) (t : ℝ), t ∈ Icc 0 T →
      HasDerivWithinAt (fun s => (u s i).coeff k) ((rhs t i).coeff k) (Icc 0 T) t := by
    intro i k t ht
    have hcoeff_l2 : HasDerivWithinAt (fun s => (u s i).coeff k)
        (-((ν * ‖torusFreq k‖ ^ 2 : ℝ) : ℂ) * (u t i).coeff k -
          (lerayConvHm m hm (u t) (u t) i).coeff k) (Icc 0 T) t := by
      have hd := hu.hasDerivWithinAt_l2 hν hT t ht
      let L : PeriodicSobolevVec 3 0 →L[ℂ] ℂ :=
        (sobolevCoeffCLM 0 k).comp (PiLp.proj 2 (fun _ : Fin 3 => PeriodicSobolev 3 0) i)
      have hL0_apply : ∀ w : PeriodicSobolevVec 3 0, L w = (w i).coeff k := fun _ => rfl
      refine (((L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd).congr
        (fun s _ => (coeff_inclusionVec (by positivity : (0 : ℝ) ≤ m) (u s) i k).symm)
        (coeff_inclusionVec (by positivity : (0 : ℝ) ≤ m) (u t) i k).symm).congr_deriv ?_
      change L _ = _; rw [hL0_apply]
      rw [PiLp.sub_apply, PeriodicSobolev.coeff_sub, PiLp.smul_apply, coeff_smul_real,
          coeff_negLaplacianH2, coeff_inclusionVec, coeff_inclusionVec]
      push_cast; ring
    refine hcoeff_l2.congr_deriv ?_
    dsimp only [rhs]
    rw [PiLp.sub_apply, PeriodicSobolev.coeff_sub, PiLp.smul_apply, coeff_smul_real,
        coeff_negLaplacianH3, coeff_inclusionVec, coeff_inclusionVec]
    push_cast; ring
  have heq_int : ∀ t ∈ Icc 0 T,
      inclusionVec h1m (u t) = inclusionVec h1m u₀ + ∫ s in (0 : ℝ)..t, rhs s := fun t ht => by
    apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
    let L : PeriodicSobolevVec 3 1 →L[ℂ] ℂ :=
      (sobolevCoeffCLM 1 k).comp (PiLp.proj 2 (fun _ : Fin 3 => PeriodicSobolev 3 1) i)
    have hL_apply : ∀ w : PeriodicSobolevVec 3 1, L w = (w i).coeff k := fun _ => rfl
    have hL_comm : L (inclusionVec h1m u₀ + ∫ s in (0 : ℝ)..t, rhs s) =
        (u₀ i).coeff k + ∫ s in (0 : ℝ)..t, (rhs s i).coeff k := by
      rw [map_add, hL_apply, coeff_inclusionVec]
      congr 1
      have hcomp := (L.restrictScalars ℝ).intervalIntegral_comp_comm
        ((hrhs_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1)
      change L (∫ s in (0 : ℝ)..t, rhs s) = ∫ s in (0 : ℝ)..t, (rhs s i).coeff k
      exact hcomp.symm
    rw [← hL_apply (inclusionVec h1m (u t)), ← hL_apply (inclusionVec h1m u₀ + ∫ s in (0 : ℝ)..t, rhs s), hL_comm]
    have hc_rhs : ContinuousOn (fun s => (rhs s i).coeff k) (Icc 0 t) :=
      L.continuous.comp_continuousOn (hrhs_cont.mono (Icc_subset_Icc_right ht.2))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (fun s hs => (hmode_deriv i k s ⟨hs.1, hs.2.trans ht.2⟩).continuousWithinAt.mono (Icc_subset_Icc_right ht.2))
      (fun s hs => (hmode_deriv i k s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
      (hc_rhs.intervalIntegrable_of_Icc (μ := volume) ht.1)
    rw [hu.init_eq] at hftc
    rw [hL_apply, coeff_inclusionVec, hftc]; ring
  intro t ht
  have hcont_int_deriv : HasDerivWithinAt (fun s => ∫ τ in (0 : ℝ)..s, rhs τ) (rhs t) (Icc 0 T) t := by
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hrhs_cont.continuousWithinAt ht) (ε / 2) (half_pos hε)
    refine ⟨δ, hδ_pos, fun s hs hds => ?_⟩
    have hs_mem : s ∈ Icc 0 T := hs.1
    have hne : s - t ≠ 0 := sub_ne_zero.mpr hs.2
    rw [Real.dist_eq] at hds
    have h2 : IntervalIntegrable rhs volume t s := by
      rcases le_total t s with hts | hst
      · exact (hrhs_cont.mono (Icc_subset_Icc ht.1 hs_mem.2)).intervalIntegrable_of_Icc (μ := volume) hts
      · exact ((hrhs_cont.mono (Icc_subset_Icc hs_mem.1 ht.2)).intervalIntegrable_of_Icc (μ := volume) hst).symm
    have hsplit : (∫ τ in (0 : ℝ)..s, rhs τ) - (∫ τ in (0 : ℝ)..t, rhs τ) = ∫ τ in t..s, rhs τ := by
      have h1 := (hrhs_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1
      exact (eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h1 h2)).symm
    have hdiff : ∫ τ in t..s, (rhs τ - rhs t) = (∫ τ in t..s, rhs τ) - (s - t) • rhs t := by
      rw [intervalIntegral.integral_sub h2 intervalIntegrable_const, intervalIntegral.integral_const]
    have hbound : ‖∫ τ in t..s, (rhs τ - rhs t)‖ ≤ (ε / 2) * |s - t| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => ?_
      have hτ_mem : τ ∈ Icc 0 T := by
        rcases le_total t s with hts | hst
        · rw [uIoc_of_le hts] at hτ; exact ⟨ht.1.trans hτ.1.le, hτ.2.trans hs_mem.2⟩
        · rw [uIoc_of_ge hst] at hτ; exact ⟨hs_mem.1.trans hτ.1.le, hτ.2.trans ht.2⟩
      have hτ_dist : dist τ t < δ := by
        rw [Real.dist_eq]
        rcases le_total t s with hts | hst
        · rw [uIoc_of_le hts] at hτ
          rw [abs_of_nonneg (sub_nonneg.mpr hτ.1.le)]
          rw [abs_of_nonneg (sub_nonneg.mpr hts)] at hds
          linarith [hτ.2]
        · rw [uIoc_of_ge hst] at hτ
          rw [abs_of_nonpos (sub_nonpos.mpr hτ.2)]
          rw [abs_of_nonpos (sub_nonpos.mpr hst)] at hds
          linarith [hτ.1]
      rw [← dist_eq_norm]; exact (hδ hτ_mem hτ_dist).le
    rw [dist_eq_norm, slope_def_module, hsplit,
        show (s - t)⁻¹ • (∫ τ in t..s, rhs τ) - rhs t = (s - t)⁻¹ • ∫ τ in t..s, (rhs τ - rhs t) by
          rw [hdiff, smul_sub, inv_smul_smul₀ hne],
        norm_smul, norm_inv, Real.norm_eq_abs]
    calc |s - t|⁻¹ * ‖∫ τ in t..s, (rhs τ - rhs t)‖
        ≤ |s - t|⁻¹ * ((ε / 2) * |s - t|) := mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = ε / 2 := by field_simp [abs_ne_zero.mpr hne]
      _ < ε := half_lt_self hε
  exact (hcont_int_deriv.const_add (inclusionVec h1m u₀)).congr_of_mem (fun s hs => heq_int s hs) ht

/-- Exact `H¹` enstrophy balance identity for any strong solution `u ∈ C([0, T]; H^m)` (`m ≥ 3`). -/
theorem IsStrongSolution.enstrophy_eq {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → PeriodicSobolevVec 3 m} (hu : IsStrongSolution ν u₀ hm T u)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let h0m : (0 : ℝ) ≤ m := by positivity
    let h1m : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    let h2m : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
    let h3m : (3 : ℝ) ≤ m := by exact_mod_cast hm
    let h02 : (0 : ℝ) ≤ (3 : ℝ) - 1 := by norm_num
    (1 / 2 : ℝ) * ‖inclusionVec h1m (u t)‖ ^ 2 +
        ν * ∫ s in (0 : ℝ)..t,
          (gradNormSq (inclusionVec h0m (u s)) + ‖negLaplacianH2 (inclusionVec h2m (u s))‖ ^ 2) =
      (1 / 2 : ℝ) * ‖inclusionVec h1m u₀‖ ^ 2 -
        ∫ s in (0 : ℝ)..t,
          (⟪inclusionVec h02 (lerayConvHm 3 le_rfl (inclusionVec h3m (u s)) (inclusionVec h3m (u s))),
            negLaplacianH2 (inclusionVec h2m (u s))⟫_ℂ).re := by
  intro h0m h1m h2m h3m h02
  have h1m1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  have h0m1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  let v : ℝ → PeriodicSobolevVec 3 1 := fun s => inclusionVec h1m (u s)
  let rhs : ℝ → PeriodicSobolevVec 3 1 := fun s =>
    -ν • negLaplacianH3 (inclusionVec h3m (u s)) -
      inclusionVec h1m1 (lerayConvHm m hm (u s) (u s))
  let _inst : InnerProductSpace ℝ (PeriodicSobolevVec 3 1) := InnerProductSpace.rclikeToReal ℂ _
  have hd : ∀ s ∈ Icc 0 t,
      HasDerivWithinAt (fun τ => (1 / 2 : ℝ) * ‖v τ‖ ^ 2)
        (-ν * (gradNormSq (inclusionVec h0m (u s)) + ‖negLaplacianH2 (inclusionVec h2m (u s))‖ ^ 2) -
          (⟪inclusionVec h02 (lerayConvHm 3 le_rfl (inclusionVec h3m (u s)) (inclusionVec h3m (u s))),
            negLaplacianH2 (inclusionVec h2m (u s))⟫_ℂ).re) (Icc 0 t) s := fun s hs => by
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hv_d : HasDerivWithinAt v (rhs s) (Icc 0 t) s :=
      (hu.hasDerivWithinAt_h1 hν hT s hsT).mono (Icc_subset_Icc_right ht.2)
    have hn := (hv_d.inner ℝ hv_d).congr_of_mem
      (fun τ _ => (@real_inner_self_eq_norm_sq (PeriodicSobolevVec 3 1) _ _ (v τ)).symm) hs
    have hreal : HasDerivWithinAt (fun τ => ‖v τ‖ ^ 2) (2 * (⟪rhs s, v s⟫_ℂ).re) (Icc 0 t) s :=
      hn.congr_deriv (by
        change (⟪v s, rhs s⟫_ℂ).re + (⟪rhs s, v s⟫_ℂ).re = _
        rw [← inner_conj_symm (v s) (rhs s), Complex.conj_re]; ring)
    refine (hreal.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    have hlap_eq : (⟪negLaplacianH3 (inclusionVec h3m (u s)), v s⟫_ℂ).re =
        gradNormSq (inclusionVec h0m (u s)) + ‖negLaplacianH2 (inclusionVec h2m (u s))‖ ^ 2 := by
      rw [re_inner_h1_eq]
      have h0 : (⟪inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (negLaplacianH3 (inclusionVec h3m (u s))),
          inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (v s)⟫_ℂ).re =
          gradNormSq (inclusionVec h0m (u s)) := by
        have h1 : inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (negLaplacianH3 (inclusionVec h3m (u s))) =
            negLaplacianH2 (inclusionVec h2m (u s)) := by
          apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
          simp [coeff_negLaplacianH3, coeff_negLaplacianH2]
        have h2 : inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (v s) = inclusionVec h0m (u s) :=
          inclusionVec_comp (by norm_num : (0 : ℝ) ≤ 1) h1m (u s)
        rw [h1, h2, ← inner_conj_symm, Complex.conj_re]
        have h3 := gradNormSq_eq_re_inner_negLaplacian (inclusionVec h2m (u s))
        simpa only [inclusionVec_comp] using h3.symm
      have h1 := sum_inner_partialDeriv_eq_inner_negLaplacian
        (negLaplacianH3 (inclusionVec h3m (u s))) (inclusionVec h2m (u s))
      have hveq : inclusionVec (by norm_num : (1 : ℝ) ≤ 2) (inclusionVec h2m (u s)) = v s :=
        inclusionVec_comp (by norm_num : (1 : ℝ) ≤ 2) h2m (u s)
      have hneq : inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (negLaplacianH3 (inclusionVec h3m (u s))) =
          negLaplacianH2 (inclusionVec h2m (u s)) := by
        apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
        simp [coeff_negLaplacianH3, coeff_negLaplacianH2]
      have hself : (⟪negLaplacianH2 (inclusionVec h2m (u s)), negLaplacianH2 (inclusionVec h2m (u s))⟫_ℂ).re =
          ‖negLaplacianH2 (inclusionVec h2m (u s))‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
      have hsum_eq : ∑ i : Fin 3, ∑ j : Fin 3,
            (⟪partialDerivH1 j (negLaplacianH3 (inclusionVec h3m (u s)) i),
              partialDerivH1 j (v s i)⟫_ℂ).re =
          ‖negLaplacianH2 (inclusionVec h2m (u s))‖ ^ 2 := by
        rw [← hveq]
        simpa only [hneq, hself] using h1
      rw [h0, hsum_eq]
    have hconv_eq : (⟪inclusionVec h1m1 (lerayConvHm m hm (u s) (u s)), v s⟫_ℂ).re =
        (⟪inclusionVec h02 (lerayConvHm 3 le_rfl (inclusionVec h3m (u s)) (inclusionVec h3m (u s))),
          negLaplacianH2 (inclusionVec h2m (u s))⟫_ℂ).re := by
      rw [re_inner_h1_eq]
      have h0 : (⟪inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (inclusionVec h1m1 (lerayConvHm m hm (u s) (u s))),
          inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (v s)⟫_ℂ).re = 0 := by
        have hL : inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (inclusionVec h1m1 (lerayConvHm m hm (u s) (u s))) =
            inclusionVec h0m1 (lerayConvHm m hm (u s) (u s)) :=
          inclusionVec_comp (by norm_num : (0 : ℝ) ≤ 1) h1m1 _
        have hR : inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (v s) =
            inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (inclusionVec h3m (u s)) := by
          dsimp only [v]; rw [inclusionVec_comp, inclusionVec_comp]
        rw [hL, hR]
        have hinc : lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3) (inclusionVec h0m (u s)) (inclusionVec h0m (u s)) =
            inclusionVec (by linarith : (-3 : ℝ) ≤ (m : ℝ) - 1) (lerayConvHm m hm (u s) (u s)) := by
          simpa only [inclusionVec_comp] using (inclusionVec_lerayConvHm m hm (u s) (u s)).symm
        have hpair : (⟪inclusionVec h0m1 (lerayConvHm m hm (u s) (u s)),
            inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (inclusionVec h3m (u s))⟫_ℂ).re =
            convectiveTrilinDiv (inclusionVec h0m (u s)) (inclusionVec h0m (u s)) (inclusionVec h3m (u s)) := by
          rw [convectiveTrilinDiv_eq_pairing _ _ (isDivFree_inclusionVec h3m (hu.isDivFree s hsT)),
              hinc, ← inner_conj_symm, Complex.conj_re]
          congr 1; rw [PiLp.inner_apply]; unfold sobolevPairing
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [PeriodicSobolev.inner_eq_tsum]; refine tsum_congr fun k => by simp
        rw [hpair]
        have hself := convectiveTrilinDiv_self_eq_zero
          (isDivFree_inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (isDivFree_inclusionVec h3m (hu.isDivFree s hsT)))
          (isRealVec_inclusionVec h3m (hu.isReal s hsT))
        simpa only [inclusionVec_comp] using hself
      have h1 := sum_inner_partialDeriv_eq_inner_negLaplacian
        (inclusionVec h1m1 (lerayConvHm m hm (u s) (u s))) (inclusionVec h2m (u s))
      have hveq : inclusionVec (by norm_num : (1 : ℝ) ≤ 2) (inclusionVec h2m (u s)) = v s :=
        inclusionVec_comp (by norm_num : (1 : ℝ) ≤ 2) h2m (u s)
      have hceq : inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (inclusionVec h1m1 (lerayConvHm m hm (u s) (u s))) =
          inclusionVec h02 (lerayConvHm 3 le_rfl (inclusionVec h3m (u s)) (inclusionVec h3m (u s))) := by
        rw [← inclusionVec_lerayConvHm_eq hm (u s) (u s), inclusionVec_comp, inclusionVec_comp]
      rw [h0, zero_add, ← hveq, h1, hceq]
    dsimp only [rhs]
    rw [inner_sub_left, Complex.sub_re, hconv_eq]
    have hsm : (-ν : ℝ) • negLaplacianH3 (inclusionVec h3m (u s)) =
        ((-ν : ℝ) : ℂ) • negLaplacianH3 (inclusionVec h3m (u s)) := (Complex.coe_smul _ _).symm
    rw [hsm, inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hlap_eq]
    ring
  have hg_cont : ContinuousOn (fun s =>
      gradNormSq (inclusionVec h0m (u s)) + ‖negLaplacianH2 (inclusionVec h2m (u s))‖ ^ 2) (Icc 0 t) := by
    have h1_c : ContinuousOn (fun s => gradNormSq (inclusionVec h0m (u s))) (Icc 0 t) := by
      have heq : EqOn (fun s => gradNormSq (inclusionVec h0m (u s)))
          (fun s => ∑ i : Fin 3, ∑ j : Fin 3, ‖partialDerivH1 j (inclusionVec h1m (u s) i)‖ ^ 2) (Icc 0 t) :=
        fun s _ => by simpa only [inclusionVec_comp] using gradNormSq_eq_sum_partialDeriv (inclusionVec h1m (u s))
      exact ContinuousOn.congr (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        ((partialDerivH1 j).continuous.comp_continuousOn
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 => PeriodicSobolev 3 1) i).comp_continuousOn
            ((inclusionVec h1m).continuous.comp_continuousOn
              (hu.continuousOn.mono (Icc_subset_Icc_right ht.2))))).norm.pow 2) heq
    have h2_c : ContinuousOn (fun s => ‖negLaplacianH2 (inclusionVec h2m (u s))‖ ^ 2) (Icc 0 t) :=
      ((negLaplacianH2.comp (inclusionVec h2m)).continuous.comp_continuousOn
        (hu.continuousOn.mono (Icc_subset_Icc_right ht.2))).norm.pow 2
    exact h1_c.add h2_c
  have hc_cont : ContinuousOn (fun s =>
      (⟪inclusionVec h02 (lerayConvHm 3 le_rfl (inclusionVec h3m (u s)) (inclusionVec h3m (u s))),
        negLaplacianH2 (inclusionVec h2m (u s))⟫_ℂ).re) (Icc 0 t) := by
    have hu3 : ContinuousOn (fun s => inclusionVec h3m (u s)) (Icc 0 t) :=
      (inclusionVec h3m).continuous.comp_continuousOn (hu.continuousOn.mono (Icc_subset_Icc_right ht.2))
    have hB : ContinuousOn (fun s =>
        inclusionVec h02 (lerayConvHm 3 le_rfl (inclusionVec h3m (u s)) (inclusionVec h3m (u s)))) (Icc 0 t) :=
      (inclusionVec h02).continuous.comp_continuousOn
        (((lerayConvHm 3 le_rfl).continuous.comp_continuousOn hu3).clm_apply hu3)
    have hL : ContinuousOn (fun s => negLaplacianH2 (inclusionVec h2m (u s))) (Icc 0 t) :=
      (negLaplacianH2.comp (inclusionVec h2m)).continuous.comp_continuousOn
        (hu.continuousOn.mono (Icc_subset_Icc_right ht.2))
    exact Complex.continuous_re.comp_continuousOn (hB.inner hL)
  have hi1 : IntervalIntegrable (fun s => -ν * (gradNormSq (inclusionVec h0m (u s)) +
      ‖negLaplacianH2 (inclusionVec h2m (u s))‖ ^ 2)) volume 0 t :=
    (continuousOn_const.mul hg_cont).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hi2 := hc_cont.intervalIntegrable_of_Icc (μ := volume) ht.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    (hi1.sub hi2)
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul] at hftc
  have hv0 : v 0 = inclusionVec h1m u₀ := by simp only [v, hu.init_eq]
  rw [hv0] at hftc
  dsimp only [v] at hftc
  linarith

/-- **Prodi–Serrin Uniform `H¹` Enstrophy and `L²_t H²` Dissipation Bound**:
if a strong `H^m` solution (`m ≥ 3`) on `[0, T)` (`T > 0`) satisfies `HasProdiSerrinNorm p q T`,
then `‖u(t)‖_{H¹}` is uniformly bounded on `[0, T)` and `∫₀^t ‖-Δ u(s)‖_{L²}² ds` is uniformly
bounded on `[0, T)`. -/
theorem prodi_serrin_h1_bound {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m} {T : ℝ} (hT : 0 < T)
    {u : ℝ → PeriodicSobolevVec 3 m}
    (hu : IsStrongSolutionOnIco ν u₀ hm (ENNReal.ofReal T) u)
    {p : ℝ} {q : ℝ≥0∞} (hpq : IsProdiSerrinPair p q)
    (hPS : HasProdiSerrinNorm p q T (fun t => inclusionVec (by positivity : (0 : ℝ) ≤ m) (u t))) :
    let h1m : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    let h2m : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
    ∃ (M₁ M₂ : ℝ), 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ t ∈ Ico 0 T, ‖inclusionVec h1m (u t)‖ ≤ M₁) ∧
      (∀ t ∈ Ico 0 T, ∫ s in (0 : ℝ)..t, ‖negLaplacianH2 (inclusionVec h2m (u s))‖ ^ 2 ≤ M₂) := by
  intro h1m h2m
  have h0m : (0 : ℝ) ≤ m := by positivity
  have h3m : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h02 : (0 : ℝ) ≤ (3 : ℝ) - 1 := by norm_num
  have h03 : (0 : ℝ) ≤ 3 := by norm_num
  have h23 : (2 : ℝ) ≤ 3 := by norm_num
  have hq1 : 1 ≤ q := le_trans (by norm_num) hpq.2.1.le
  have hp_pos : 0 < p := by linarith [hpq.1]
  set C : ℝ := 2 * serrinYoungConst p q (ν / 2)
  have hC_pos : 0 < C := mul_pos two_pos (serrinYoungConst_pos hpq (half_pos hν))
  set IPS : ℝ := (∫⁻ s in Ico (0 : ℝ) T, (velELqNorm q (inclusionVec h0m (u s))) ^ p).toReal
  have hIPS_nn : 0 ≤ IPS := ENNReal.toReal_nonneg
  set M₁ : ℝ := ‖inclusionVec h1m u₀‖ * Real.exp ((1 / 2 : ℝ) * C * IPS)
  set M₂ : ℝ := (‖inclusionVec h1m u₀‖ ^ 2 + C * IPS * M₁ ^ 2) / ν
  have hM₁_nn : 0 ≤ M₁ := by positivity
  have hM₂_nn : 0 ≤ M₂ := by positivity
  have hI_le : ∀ r ∈ Ico 0 T,
      ∫ s in (0 : ℝ)..r, (velELqNorm q (inclusionVec h0m (u s))).toReal ^ p ≤ IPS := fun r hr => by
    have hlt : ENNReal.ofReal r < ENNReal.ofReal T := (ENNReal.ofReal_lt_ofReal_iff hT).mpr hr.2
    have hur := hu.2 r hr.1 hlt
    have hcont_r : ContinuousOn (fun s => (velELqNorm q (inclusionVec h0m (u s))).toReal ^ p) (Icc 0 r) :=
      ((continuous_velELqNorm_toReal_of_sobolev hq1 (by exact_mod_cast (by omega : 3 < 2 * m) : (3 : ℝ) < 2 * m)).comp_continuousOn
        hur.continuousOn).rpow_const fun _ _ => Or.inr hp_pos.le
    rw [intervalIntegral.integral_of_le hr.1]
    have hofReal : ENNReal.ofReal (∫ s in Ioc (0 : ℝ) r, (velELqNorm q (inclusionVec h0m (u s))).toReal ^ p) ≤
        ∫⁻ s in Ico (0 : ℝ) T, (velELqNorm q (inclusionVec h0m (u s))) ^ p := by
      rw [ofReal_integral_eq_lintegral_ofReal (hcont_r.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (ae_of_all _ fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg p)]
      calc ∫⁻ s in Ioc (0 : ℝ) r, ENNReal.ofReal ((velELqNorm q (inclusionVec h0m (u s))).toReal ^ p)
          ≤ ∫⁻ s in Ioc (0 : ℝ) r, (velELqNorm q (inclusionVec h0m (u s))) ^ p :=
            lintegral_mono fun s => by
              have hfin : velELqNorm q (inclusionVec h0m (u s)) ≠ ⊤ :=
                ((velELqNorm_le_linfNormVec (by exact_mod_cast (by omega : 3 < 2 * m) : (3 : ℝ) < 2 * m) (u s)).trans_lt ENNReal.ofReal_lt_top).ne
              rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_pos.le, ENNReal.ofReal_toReal hfin]
        _ ≤ ∫⁻ s in Ico (0 : ℝ) T, (velELqNorm q (inclusionVec h0m (u s))) ^ p :=
            MeasureTheory.lintegral_mono_set fun s hs => ⟨hs.1.le, hs.2.trans_lt hr.2⟩
    exact (ENNReal.toReal_mono hPS.ne hofReal).trans_eq' (ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun _ _ => Real.rpow_nonneg ENNReal.toReal_nonneg p))
  have hmain : ∀ t ∈ Ico 0 T,
      ‖inclusionVec h1m (u t)‖ ≤ M₁ ∧
        ∫ s in (0 : ℝ)..t, ‖negLaplacianH2 (inclusionVec h2m (u s))‖ ^ 2 ≤ M₂ := fun t ht => by
    have hlt : ENNReal.ofReal t < ENNReal.ofReal T := (ENNReal.ofReal_lt_ofReal_iff hT).mpr ht.2
    have hut := hu.2 t ht.1 hlt
    let y : ℝ → ℝ := fun s => ‖inclusionVec h1m (u s)‖ ^ 2
    let g : ℝ → ℝ := fun s => C * (velELqNorm q (inclusionVec h0m (u s))).toReal ^ p
    have hy_cont : ContinuousOn y (Icc 0 t) :=
      ((inclusionVec h1m).continuous.comp_continuousOn hut.continuousOn).norm.pow 2
    have hg_cont : ContinuousOn g (Icc 0 t) :=
      continuousOn_const.mul
        (((continuous_velELqNorm_toReal_of_sobolev hq1
            (by exact_mod_cast (by omega : 3 < 2 * m) : (3 : ℝ) < 2 * m)).comp_continuousOn
          hut.continuousOn).rpow_const fun _ _ => Or.inr hp_pos.le)
    have hbase : ∀ r ∈ Icc 0 t,
        y r + ν * ∫ s in (0 : ℝ)..r, ‖negLaplacianH2 (inclusionVec h2m (u s))‖ ^ 2 ≤
          ‖inclusionVec h1m u₀‖ ^ 2 + ∫ s in (0 : ℝ)..r, g s * y s := fun r hr => by
      have hen := hut.enstrophy_eq hν ht.1 hr
      have hgrad_nn : 0 ≤ ∫ s in (0 : ℝ)..r, gradNormSq (inclusionVec h0m (u s)) :=
        intervalIntegral.integral_nonneg hr.1 fun _ _ => gradNormSq_nonneg _
      have hlap_c : ContinuousOn (fun s => ‖negLaplacianH2 (inclusionVec h2m (u s))‖ ^ 2) (Icc 0 r) :=
        ((negLaplacianH2.comp (inclusionVec h2m)).continuous.comp_continuousOn
          (hut.continuousOn.mono (Icc_subset_Icc_right hr.2))).norm.pow 2
      have hgr_c : ContinuousOn (fun s => gradNormSq (inclusionVec h0m (u s))) (Icc 0 r) := by
        have heq : EqOn (fun s => gradNormSq (inclusionVec h0m (u s)))
            (fun s => ∑ i : Fin 3, ∑ j : Fin 3, ‖partialDerivH1 j (inclusionVec h1m (u s) i)‖ ^ 2) (Icc 0 r) :=
          fun s _ => by simpa only [inclusionVec_comp] using gradNormSq_eq_sum_partialDeriv (inclusionVec h1m (u s))
        exact ContinuousOn.congr (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
          ((partialDerivH1 j).continuous.comp_continuousOn
            ((PiLp.continuous_apply 2 (fun _ : Fin 3 => PeriodicSobolev 3 1) i).comp_continuousOn
              ((inclusionVec h1m).continuous.comp_continuousOn
                (hut.continuousOn.mono (Icc_subset_Icc_right hr.2))))).norm.pow 2) heq
      have hconv_c : ContinuousOn (fun s =>
          (⟪inclusionVec h02 (lerayConvHm 3 le_rfl (inclusionVec h3m (u s)) (inclusionVec h3m (u s))),
            negLaplacianH2 (inclusionVec h2m (u s))⟫_ℂ).re) (Icc 0 r) :=
        Complex.continuous_re.comp_continuousOn
          (((inclusionVec h02).continuous.comp_continuousOn
            ((((lerayConvHm 3 le_rfl).continuous.comp_continuousOn
              ((inclusionVec h3m).continuous.comp_continuousOn
                (hut.continuousOn.mono (Icc_subset_Icc_right hr.2)))).clm_apply
              ((inclusionVec h3m).continuous.comp_continuousOn
                (hut.continuousOn.mono (Icc_subset_Icc_right hr.2)))))).inner
            ((negLaplacianH2.comp (inclusionVec h2m)).continuous.comp_continuousOn
              (hut.continuousOn.mono (Icc_subset_Icc_right hr.2))))
      have hconv_bd : -2 * ∫ s in (0 : ℝ)..r,
            (⟪inclusionVec h02 (lerayConvHm 3 le_rfl (inclusionVec h3m (u s)) (inclusionVec h3m (u s))),
              negLaplacianH2 (inclusionVec h2m (u s))⟫_ℂ).re ≤
          ν * (∫ s in (0 : ℝ)..r, ‖negLaplacianH2 (inclusionVec h2m (u s))‖ ^ 2) +
            ∫ s in (0 : ℝ)..r, g s * y s := by
        have h1 : -(∫ s in (0 : ℝ)..r,
              (⟪inclusionVec h02 (lerayConvHm 3 le_rfl (inclusionVec h3m (u s)) (inclusionVec h3m (u s))),
                negLaplacianH2 (inclusionVec h2m (u s))⟫_ℂ).re) ≤
            ∫ s in (0 : ℝ)..r,
              |(⟪inclusionVec h02 (lerayConvHm 3 le_rfl (inclusionVec h3m (u s)) (inclusionVec h3m (u s))),
                negLaplacianH2 (inclusionVec h2m (u s))⟫_ℂ).re| :=
          (neg_le_abs _).trans (intervalIntegral.abs_integral_le_integral_abs hr.1)
        have h2 : 2 * ∫ s in (0 : ℝ)..r,
              |(⟪inclusionVec h02 (lerayConvHm 3 le_rfl (inclusionVec h3m (u s)) (inclusionVec h3m (u s))),
                negLaplacianH2 (inclusionVec h2m (u s))⟫_ℂ).re| ≤
            ∫ s in (0 : ℝ)..r, (ν * ‖negLaplacianH2 (inclusionVec h2m (u s))‖ ^ 2 + g s * y s) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hr.1
            ((continuousOn_const.mul hconv_c.abs).intervalIntegrable_of_Icc hr.1)
            (((continuousOn_const.mul hlap_c).add
              ((hg_cont.mono (Icc_subset_Icc_right hr.2)).mul (hy_cont.mono (Icc_subset_Icc_right hr.2)))).intervalIntegrable_of_Icc hr.1)
            fun s hs => by
              have hs_t : s ∈ Icc 0 t := ⟨hs.1, hs.2.trans hr.2⟩
              have habs := abs_re_inner_lerayConvHm_negLaplacian_young hpq (half_pos hν)
                (isRealVec_inclusionVec h3m (hut.isReal s hs_t))
                (isDivFree_inclusionVec h3m (hut.isDivFree s hs_t))
              dsimp only at habs
              rw [inclusionVec_comp, inclusionVec_comp] at habs
              have hgr_le_h1 : gradNormSq (inclusionVec h0m (u s)) ≤ y s := by
                dsimp only [y]
                have h := gradNormSq_add_l2_eq_h1_sq (inclusionVec h1m (u s))
                simp only [inclusionVec_comp] at h
                linarith [sq_nonneg ‖inclusionVec h0m (u s)‖]
              have hgy_nn : 0 ≤ C * (velELqNorm q (inclusionVec h0m (u s))).toReal ^ p := by positivity
              dsimp only [g, C] at habs ⊢
              nlinarith [habs, hgr_le_h1, hgy_nn]
        rw [intervalIntegral.integral_add
            (f := fun s => ν * ‖negLaplacianH2 (inclusionVec h2m (u s))‖ ^ 2)
            (g := fun s => g s * y s)
            ((continuousOn_const.mul hlap_c).intervalIntegrable_of_Icc hr.1)
            (((hg_cont.mono (Icc_subset_Icc_right hr.2)).mul (hy_cont.mono (Icc_subset_Icc_right hr.2))).intervalIntegrable_of_Icc hr.1),
            intervalIntegral.integral_const_mul] at h2
        linarith
      dsimp only at hen
      rw [intervalIntegral.integral_add
          (f := fun s => gradNormSq (inclusionVec h0m (u s)))
          (g := fun s => ‖negLaplacianH2 (inclusionVec h2m (u s))‖ ^ 2)
          (hgr_c.intervalIntegrable_of_Icc hr.1)
          (hlap_c.intervalIntegrable_of_Icc hr.1)] at hen
      dsimp only [y] at ⊢
      nlinarith [hen, hgrad_nn, hconv_bd, hν]
    have hgr := gronwall_continuous_le ht.1 hy_cont hg_cont (y0 := ‖inclusionVec h1m u₀‖ ^ 2)
      (fun s _ => by dsimp only [g]; positivity)
      (fun r hr => by
        have hlap_nn : 0 ≤ ∫ s in (0 : ℝ)..r, ‖negLaplacianH2 (inclusionVec h2m (u s))‖ ^ 2 :=
          intervalIntegral.integral_nonneg hr.1 fun _ _ => sq_nonneg _
        nlinarith [hbase r hr, hlap_nn, hν])
    have hy_bd : ∀ s ∈ Icc 0 t, y s ≤ M₁ ^ 2 := fun s hs => by
      have hsT : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
      have hIg : ∫ τ in (0 : ℝ)..s, g τ ≤ C * IPS := by
        dsimp only [g]; rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hI_le s hsT) hC_pos.le
      calc y s ≤ ‖inclusionVec h1m u₀‖ ^ 2 * Real.exp (∫ τ in (0 : ℝ)..s, g τ) := hgr s hs
        _ ≤ ‖inclusionVec h1m u₀‖ ^ 2 * Real.exp (C * IPS) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hIg) (sq_nonneg _)
        _ = M₁ ^ 2 := by
            dsimp only [M₁]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    refine ⟨le_of_sq_le_sq (hy_bd t ⟨ht.1, le_rfl⟩) hM₁_nn, ?_⟩
    have hgy_bd : ∫ s in (0 : ℝ)..t, g s * y s ≤ C * IPS * M₁ ^ 2 := by
      calc ∫ s in (0 : ℝ)..t, g s * y s
          ≤ ∫ s in (0 : ℝ)..t, g s * M₁ ^ 2 :=
            intervalIntegral.integral_mono_on ht.1
              ((hg_cont.mul hy_cont).intervalIntegrable_of_Icc ht.1)
              ((hg_cont.mul continuousOn_const).intervalIntegrable_of_Icc ht.1)
              fun s hs => mul_le_mul_of_nonneg_left (hy_bd s hs) (by dsimp only [g]; positivity)
        _ = (∫ s in (0 : ℝ)..t, g s) * M₁ ^ 2 := intervalIntegral.integral_mul_const _ _
        _ ≤ (C * IPS) * M₁ ^ 2 := by
            dsimp only [g]; rw [intervalIntegral.integral_const_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hI_le t ht) hC_pos.le) (sq_nonneg _)
    have hb_t := hbase t ⟨ht.1, le_rfl⟩
    exact (le_div_iff₀' hν).mpr (by linarith [sq_nonneg ‖inclusionVec h1m (u t)‖, hb_t, hgy_bd])
  exact ⟨M₁, M₂, hM₁_nn, hM₂_nn, fun t ht => (hmain t ht).1, fun t ht => (hmain t ht).2⟩

/-- **Prodi–Serrin `L²(0, T; H²(𝕋³)³)` Bound**: direct consequence of `prodi_serrin_h1_bound`. -/
theorem prodi_serrin_l2_h2_bound {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m} {T : ℝ} (hT : 0 < T)
    {u : ℝ → PeriodicSobolevVec 3 m}
    (hu : IsStrongSolutionOnIco ν u₀ hm (ENNReal.ofReal T) u)
    {p : ℝ} {q : ℝ≥0∞} (hpq : IsProdiSerrinPair p q)
    (hPS : HasProdiSerrinNorm p q T (fun t => inclusionVec (by positivity : (0 : ℝ) ≤ m) (u t))) :
    let h2m : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
    ∫⁻ t in Ico (0 : ℝ) T, ENNReal.ofReal (‖inclusionVec h2m (u t)‖ ^ 2) < ⊤ := by
  intro h2m
  have h1m : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  obtain ⟨M₁, M₂, hM₁_nn, hM₂_nn, hH1, hLap⟩ := prodi_serrin_h1_bound hν hT hu hpq hPS
  have hpt : ∀ t ∈ Ico 0 T, ‖inclusionVec h2m (u t)‖ ^ 2 ≤
      2 * (M₁ ^ 2 + ‖negLaplacianH2 (inclusionVec h2m (u t))‖ ^ 2) := fun t ht => by
    have hsq : ‖inclusionVec h2m (u t)‖ ^ 2 ≤
        2 * (‖inclusionVec h1m (u t)‖ ^ 2 + ‖negLaplacianH2 (inclusionVec h2m (u t))‖ ^ 2) := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
          ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [PeriodicSobolev.norm_sq_eq_tsum, PeriodicSobolev.norm_sq_eq_tsum,
          PeriodicSobolev.norm_sq_eq_tsum,
          ← Summable.tsum_add (inclusionVec h1m (u t) i).summable_norm_sq
              (negLaplacianH2 (inclusionVec h2m (u t)) i).summable_norm_sq,
          ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun k => ?_) (inclusionVec h2m (u t) i).summable_norm_sq
        (((inclusionVec h1m (u t) i).summable_norm_sq.add
          (negLaplacianH2 (inclusionVec h2m (u t)) i).summable_norm_sq).mul_left 2)
      simp only [coeff_inclusionVec, coeff_negLaplacianH2, Real.rpow_two, Real.rpow_one,
        Real.rpow_zero, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_pow]
      have hnonneg : 0 ≤ ‖torusFreq k‖ ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg ‖(u t i).coeff k‖]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hH1 t ht) 2
    linarith
  let r : ℕ → ℝ := fun n => T * (1 - 1 / ((n : ℝ) + 2))
  have hr_mem : ∀ n : ℕ, r n ∈ Ico 0 T := fun n => by
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlt1 : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hpos).mpr (by linarith)
    refine ⟨mul_nonneg hT.le (by linarith), ?_⟩
    have : 1 - 1 / ((n : ℝ) + 2) < 1 := by linarith [div_pos one_pos hpos]
    nlinarith
  have hr_mono : Monotone r := fun a b hab => by
    dsimp only [r]
    have : 1 / ((b : ℝ) + 2) ≤ 1 / ((a : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : a + 2 ≤ b + 2))
    nlinarith
  have hcov : Ico (0 : ℝ) T = ⋃ n : ℕ, Ioc (0 : ℝ) (r n) ∪ {0} := by
    ext t; simp only [mem_Ico, mem_iUnion, mem_union, mem_Ioc, mem_singleton_iff]
    constructor
    · rintro ⟨ht0, htT⟩
      rcases eq_or_lt_of_le ht0 with rfl | hpos
      · exact ⟨0, Or.inr rfl⟩
      · have hlim : Tendsto r atTop (𝓝 T) := by
          have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
              dsimp only [Function.comp_def]; push_cast; ring
          simpa [r] using (tendsto_const_nhds (x := (1 : ℝ)).sub this).const_mul T
        obtain ⟨n, hn⟩ := (hlim.eventually (Ioi_mem_nhds htT)).exists
        exact ⟨n, Or.inl ⟨hpos, hn.le⟩⟩
    · rintro ⟨n, ⟨ht0, htr⟩ | rfl⟩
      · exact ⟨ht0.le, htr.trans_lt (hr_mem n).2⟩
      · exact ⟨le_rfl, hT⟩
  have hbd_n : ∀ n : ℕ,
      ∫⁻ t in Ioc (0 : ℝ) (r n), ENNReal.ofReal (‖inclusionVec h2m (u t)‖ ^ 2) ≤
        ENNReal.ofReal (2 * (T * M₁ ^ 2 + M₂)) := fun n => by
    have hlt : ENNReal.ofReal (r n) < ENNReal.ofReal T := (ENNReal.ofReal_lt_ofReal_iff hT).mpr (hr_mem n).2
    have hun := hu.2 (r n) (hr_mem n).1 hlt
    have h2_c : ContinuousOn (fun s => ‖inclusionVec h2m (u s)‖ ^ 2) (Icc 0 (r n)) :=
      ((inclusionVec h2m).continuous.comp_continuousOn hun.continuousOn).norm.pow 2
    have hlap_c : ContinuousOn (fun s => ‖negLaplacianH2 (inclusionVec h2m (u s))‖ ^ 2) (Icc 0 (r n)) :=
      ((negLaplacianH2.comp (inclusionVec h2m)).continuous.comp_continuousOn hun.continuousOn).norm.pow 2
    rw [← ofReal_integral_eq_lintegral_ofReal (h2_c.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (ae_of_all _ fun _ => sq_nonneg _), ← intervalIntegral.integral_of_le (hr_mem n).1]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∫ s in (0 : ℝ)..(r n), ‖inclusionVec h2m (u s)‖ ^ 2
        ≤ ∫ s in (0 : ℝ)..(r n), 2 * (M₁ ^ 2 + ‖negLaplacianH2 (inclusionVec h2m (u s))‖ ^ 2) :=
          intervalIntegral.integral_mono_on (hr_mem n).1
            (h2_c.intervalIntegrable_of_Icc (hr_mem n).1)
            ((continuousOn_const.mul (continuousOn_const.add hlap_c)).intervalIntegrable_of_Icc (hr_mem n).1)
            fun s hs => hpt s ⟨hs.1, hs.2.trans_lt (hr_mem n).2⟩
      _ = 2 * (r n * M₁ ^ 2 + ∫ s in (0 : ℝ)..(r n), ‖negLaplacianH2 (inclusionVec h2m (u s))‖ ^ 2) := by
          rw [intervalIntegral.integral_const_mul,
              intervalIntegral.integral_add intervalIntegrable_const (hlap_c.intervalIntegrable_of_Icc (hr_mem n).1),
              intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      _ ≤ 2 * (T * M₁ ^ 2 + M₂) := by
          have := hLap (r n) (hr_mem n); have := (hr_mem n).2; nlinarith [sq_nonneg M₁]
  have hlint_eq : ∫⁻ t in Ico (0 : ℝ) T, ENNReal.ofReal (‖inclusionVec h2m (u t)‖ ^ 2) =
      ∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal (‖inclusionVec h2m (u t)‖ ^ 2) :=
    setLIntegral_congr Ioo_ae_eq_Ico.symm
  rw [hlint_eq]
  have hmono_s : Monotone fun n => Ioc (0 : ℝ) (r n) := fun a b hab => Ioc_subset_Ioc_right (hr_mono hab)
  have hunion : Ioo (0 : ℝ) T ⊆ ⋃ n : ℕ, Ioc (0 : ℝ) (r n) := fun t ht => by
    have : t ∈ ⋃ n : ℕ, Ioc (0 : ℝ) (r n) ∪ {0} := hcov ▸ ⟨ht.1.le, ht.2⟩
    obtain ⟨n, hn | h0⟩ := mem_iUnion.mp this
    · exact mem_iUnion.mpr ⟨n, hn⟩
    · exact absurd h0 ht.1.ne'
  have hsup_eq : ∫⁻ t in ⋃ n : ℕ, Ioc (0 : ℝ) (r n), ENNReal.ofReal (‖inclusionVec h2m (u t)‖ ^ 2) =
      ⨆ n : ℕ, ∫⁻ t in Ioc (0 : ℝ) (r n), ENNReal.ofReal (‖inclusionVec h2m (u t)‖ ^ 2) := by
    let f : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (‖inclusionVec h2m (u t)‖ ^ 2)
    have hmeas_ind : ∀ n : ℕ, AEMeasurable ((Ioc (0 : ℝ) (r n)).indicator f) volume := fun n => by
      have hlt : ENNReal.ofReal (r n) < ENNReal.ofReal T := (ENNReal.ofReal_lt_ofReal_iff hT).mpr (hr_mem n).2
      have hun := hu.2 (r n) (hr_mem n).1 hlt
      have hc : ContinuousOn (fun s => ‖inclusionVec h2m (u s)‖ ^ 2) (Icc 0 (r n)) :=
        ((inclusionVec h2m).continuous.comp_continuousOn hun.continuousOn).norm.pow 2
      exact (aemeasurable_indicator_iff measurableSet_Ioc).mpr
        (((ENNReal.continuous_ofReal.comp_continuousOn hc).aemeasurable measurableSet_Icc).mono_measure
          (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
    rw [← lintegral_indicator (MeasurableSet.iUnion fun _ => measurableSet_Ioc)]
    have hfun : (⋃ n : ℕ, Ioc (0 : ℝ) (r n)).indicator f =
        fun t => ⨆ n : ℕ, (Ioc (0 : ℝ) (r n)).indicator f t := by
      ext t
      by_cases ht : t ∈ ⋃ n : ℕ, Ioc (0 : ℝ) (r n)
      · rw [Set.indicator_of_mem ht]
        obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp ht
        refine le_antisymm (le_iSup_of_le n₀ (by rw [Set.indicator_of_mem hn₀])) (iSup_le fun n => ?_)
        by_cases htn : t ∈ Ioc (0 : ℝ) (r n)
        · rw [Set.indicator_of_mem htn]
        · rw [Set.indicator_of_notMem htn]; exact bot_le
      · rw [Set.indicator_of_notMem ht]
        exact (le_antisymm (iSup_le fun n => by
          rw [Set.indicator_of_notMem (fun h => ht (mem_iUnion.mpr ⟨n, h⟩))]) (by simp)).symm
    rw [hfun, lintegral_iSup' hmeas_ind (ae_of_all _ fun t a b hab => by
      dsimp only
      by_cases hta : t ∈ Ioc (0 : ℝ) (r a)
      · rw [Set.indicator_of_mem hta, Set.indicator_of_mem (hmono_s hab hta)]
      · rw [Set.indicator_of_notMem hta]; exact bot_le)]
    exact iSup_congr fun n => lintegral_indicator measurableSet_Ioc f
  calc ∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal (‖inclusionVec h2m (u t)‖ ^ 2)
      ≤ ∫⁻ t in ⋃ n : ℕ, Ioc (0 : ℝ) (r n), ENNReal.ofReal (‖inclusionVec h2m (u t)‖ ^ 2) :=
        MeasureTheory.lintegral_mono_set hunion
    _ = ⨆ n : ℕ, ∫⁻ t in Ioc (0 : ℝ) (r n), ENNReal.ofReal (‖inclusionVec h2m (u t)‖ ^ 2) :=
        hsup_eq
    _ ≤ ENNReal.ofReal (2 * (T * M₁ ^ 2 + M₂)) := iSup_le hbd_n
    _ < ⊤ := ENNReal.ofReal_lt_top

/-! ## Step 2 & 3: Convective Estimates in `H¹` (Agmon + Ladyzhenskaya) and `H²` (Banach Algebra) -/

private def mulH2L2 (f : PeriodicSobolev 3 2) (h : PeriodicSobolev 3 0) : PeriodicSobolev 3 0 :=
  let hs2 : (3 : ℝ) < 2 * 2 := by norm_num
  let fC : C(UnitAddTorus (Fin 3), ℂ) := toContinuousMapCLM hs2 f
  let hL : TorusL2 3 := PeriodicSobolev.toL2Equiv 3 h
  let prodMem : MemLp (fun x : UnitAddTorus (Fin 3) => fC x * hL x) 2 volume :=
    MemLp.mono' ((Lp.memLp hL).norm.const_mul ‖fC‖)
      (fC.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable hL))
      (ae_of_all _ fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm fC x) (norm_nonneg _))
  (PeriodicSobolev.toL2Equiv 3).symm (prodMem.toLp _)

private theorem norm_mulH2L2_le (f : PeriodicSobolev 3 2) (h : PeriodicSobolev 3 0) :
    ‖mulH2L2 f h‖ ≤ ‖toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) f‖ * ‖h‖ := by
  have hs2 : (3 : ℝ) < 2 * 2 := by norm_num
  let fC : C(UnitAddTorus (Fin 3), ℂ) := toContinuousMapCLM hs2 f
  let hL : TorusL2 3 := PeriodicSobolev.toL2Equiv 3 h
  have hsq : ‖mulH2L2 f h‖ ^ 2 ≤ (‖fC‖ * ‖h‖) ^ 2 := by
    have hL_eq : ENNReal.ofReal (‖mulH2L2 f h‖ ^ 2) =
        ∫⁻ x : UnitAddTorus (Fin 3), ‖fC x * hL x‖ₑ ^ (2 : ℝ) := by
      have he := eLpNorm_two_toL2 (mulH2L2 f h)
      rw [eLpNorm_eq_lintegral_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable _)] at he
      simp only [ENNReal.toReal_ofNat, one_div] at he
      have he2 := congrArg (fun z : ℝ≥0∞ => z ^ (2 : ℝ)) he
      rw [← ENNReal.rpow_mul, show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, ENNReal.rpow_one,
          ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)] at he2
      refine he2.symm.trans (lintegral_congr_ae ?_)
      have hcoe : (PeriodicSobolev.toL2Equiv 3 (mulH2L2 f h) : UnitAddTorus (Fin 3) → ℂ) =ᵐ[volume]
          fun x => fC x * hL x := by
        unfold mulH2L2
        rw [LinearIsometryEquiv.apply_symm_apply]
        exact MemLp.coeFn_toLp _
      exact hcoe.mono fun x hx => by dsimp only at hx ⊢; rw [hx]
    have hR_eq : ENNReal.ofReal ((‖fC‖ * ‖h‖) ^ 2) =
        ENNReal.ofReal (‖fC‖ ^ 2) * ∫⁻ x : UnitAddTorus (Fin 3), ‖hL x‖ₑ ^ (2 : ℝ) := by
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]; congr 1
      have he := eLpNorm_two_toL2 h
      rw [eLpNorm_eq_lintegral_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable _)] at he
      simp only [ENNReal.toReal_ofNat, one_div] at he
      have he2 := congrArg (fun z : ℝ≥0∞ => z ^ (2 : ℝ)) he
      rw [← ENNReal.rpow_mul, show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, ENNReal.rpow_one,
          ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)] at he2
      exact he2.symm
    refine (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp ?_
    rw [hL_eq, hR_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    refine mul_le_mul_left ?_ _
    have hb : ‖fC x‖ₑ ≤ ENNReal.ofReal ‖fC‖ := by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (ContinuousMap.norm_coe_le_norm fC x)
    exact (ENNReal.rpow_le_rpow hb (by norm_num)).trans_eq (by
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)])
  exact le_of_sq_le_sq hsq (by positivity)

private theorem coeff_mulH2L2 (f : PeriodicSobolev 3 2) (h : PeriodicSobolev 3 0)
    (k : Fin 3 → ℤ) :
    (mulH2L2 f h).coeff k = ∑' m : Fin 3 → ℤ, f.coeff m * h.coeff (k - m) := by
  have hs2 : (3 : ℝ) < 2 * 2 := by norm_num
  let fC : C(UnitAddTorus (Fin 3), ℂ) := toContinuousMapCLM hs2 f
  let hL : TorusL2 3 := PeriodicSobolev.toL2Equiv 3 h
  have hinner : ∀ (k' : Fin 3 → ℤ) (g : PeriodicSobolev 3 0),
      g.coeff k' = ∫ x : UnitAddTorus (Fin 3),
        conj (UnitAddTorus.mFourier k' x) * PeriodicSobolev.toL2Equiv 3 g x := fun k' g => by
    have h1 := PeriodicSobolev.inner_eq_tsum (PeriodicSobolev.mode 0 k') g
    have hlhs : ⟪PeriodicSobolev.mode 0 k', g⟫_ℂ = g.coeff k' := by
      rw [h1, tsum_eq_single k']
      · simp [PeriodicSobolev.coeff_mode]
      · intro m hm; simp [PeriodicSobolev.coeff_mode, hm]
    rw [← hlhs, ← (PeriodicSobolev.toL2Equiv 3).inner_map_map, L2.inner_def]
    have hmode : (PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.mode 0 k') : UnitAddTorus (Fin 3) → ℂ) =ᵐ[volume]
        fun x => UnitAddTorus.mFourier k' x := by
      have hm := ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ)
        (toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) (PeriodicSobolev.mode 2 k'))
      rw [toLp_toContinuousMapCLM] at hm
      have heq : PeriodicSobolev.toL2CLM (by norm_num : (0 : ℝ) ≤ 2) (PeriodicSobolev.mode 2 k') =
          PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.mode 0 k') := by
        change PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2) (PeriodicSobolev.mode 2 k')) = _
        congr 1; apply PeriodicSobolev.ext_coeff; intro m; simp [PeriodicSobolev.coeff_mode]
      rw [heq] at hm
      refine hm.mono fun x hx => ?_
      rw [hx, ← (hasSum_toContinuousMapCLM_apply (by norm_num : (3 : ℝ) < 2 * 2)
        (PeriodicSobolev.mode 2 k') x).tsum_eq, tsum_eq_single k']
      · simp [PeriodicSobolev.coeff_mode]
      · intro m hm'; simp [PeriodicSobolev.coeff_mode, hm']
    refine integral_congr_ae (hmode.mono fun x hx => ?_)
    simp [RCLike.inner_apply, hx, mul_comm]
  rw [hinner k (mulH2L2 f h)]
  have hcoe : (PeriodicSobolev.toL2Equiv 3 (mulH2L2 f h) : UnitAddTorus (Fin 3) → ℂ) =ᵐ[volume]
      fun x => fC x * hL x := by
    unfold mulH2L2; rw [LinearIsometryEquiv.apply_symm_apply]; exact MemLp.coeFn_toLp _
  have hrew : (∫ x : UnitAddTorus (Fin 3), conj (UnitAddTorus.mFourier k x) *
        PeriodicSobolev.toL2Equiv 3 (mulH2L2 f h) x) =
      ∫ x : UnitAddTorus (Fin 3), ∑' m : Fin 3 → ℤ,
        f.coeff m * (conj (UnitAddTorus.mFourier (k - m) x) * hL x) := by
    refine integral_congr_ae (hcoe.mono fun x hx => ?_)
    dsimp only at hx ⊢
    rw [hx, ← (hasSum_toContinuousMapCLM_apply hs2 f x).tsum_eq,
        ← tsum_mul_right, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    have hm_conj : conj (UnitAddTorus.mFourier k x) * UnitAddTorus.mFourier m x =
        conj (UnitAddTorus.mFourier (k - m) x) := by
      rw [← UnitAddTorus.mFourier_neg, ← UnitAddTorus.mFourier_add,
          ← UnitAddTorus.mFourier_neg,
          show -k + m = -(k - m) by funext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; ring]
    calc conj (UnitAddTorus.mFourier k x) * (f.coeff m * UnitAddTorus.mFourier m x * hL x)
        = f.coeff m * ((conj (UnitAddTorus.mFourier k x) * UnitAddTorus.mFourier m x) * hL x) := by ring
      _ = f.coeff m * (conj (UnitAddTorus.mFourier (k - m) x) * hL x) := by rw [hm_conj]
  rw [hrew]
  have hterm_int : ∀ m : Fin 3 → ℤ, Integrable (fun x : UnitAddTorus (Fin 3) =>
      f.coeff m * (conj (UnitAddTorus.mFourier (k - m) x) * hL x)) volume := fun m => by
    refine ((Lp.memLp hL).integrable one_le_two).norm.const_mul ‖f.coeff m‖ |>.mono' ?_ ?_
    · exact continuous_const.aestronglyMeasurable.mul
        ((Complex.continuous_conj.comp (UnitAddTorus.mFourier (k - m)).continuous).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable hL))
    · exact ae_of_all _ fun x => by
        simp [UnitAddTorus.mFourier, fourier_apply, norm_prod]
  have hsum_norm : Summable fun m : Fin 3 → ℤ =>
      ∫ x : UnitAddTorus (Fin 3), ‖f.coeff m * (conj (UnitAddTorus.mFourier (k - m) x) * hL x)‖ :=
    ((summable_norm_coeff hs2 f).mul_right (∫ x : UnitAddTorus (Fin 3), ‖hL x‖)).congr fun m => by
      rw [← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [UnitAddTorus.mFourier, fourier_apply, norm_prod]
  rw [integral_tsum (fun m => (hterm_int m).aestronglyMeasurable) (by
    have hle : ∑' m : Fin 3 → ℤ, ∫⁻ x : UnitAddTorus (Fin 3),
          ‖f.coeff m * (conj (UnitAddTorus.mFourier (k - m) x) * hL x)‖ₑ ≤
        ENNReal.ofReal (∑' m : Fin 3 → ℤ,
          ∫ x : UnitAddTorus (Fin 3), ‖f.coeff m * (conj (UnitAddTorus.mFourier (k - m) x) * hL x)‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hsum_norm]
      refine ENNReal.tsum_le_tsum fun m => ?_
      rw [ofReal_integral_eq_lintegral_ofReal (hterm_int m).norm (ae_of_all _ fun _ => norm_nonneg _)]
      exact lintegral_mono fun x => by rw [ofReal_norm]
    exact (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne)]
  refine tsum_congr fun m => ?_
  rw [MeasureTheory.integral_const_mul]
  congr 1
  exact (hinner (k - m) h).symm

private theorem norm_mul_l2_le_linf_l2 (f g : PeriodicSobolev 3 2) :
    ‖PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2)
        (mulCLM (by norm_num : (3 : ℝ) < 2 * 2) f g)‖ ≤
      ‖toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) f‖ *
        ‖PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2) g‖ := by
  have heq : PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2)
        (mulCLM (by norm_num : (3 : ℝ) < 2 * 2) f g) =
      mulH2L2 f (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2) g) := by
    apply PeriodicSobolev.ext_coeff; intro k
    rw [PeriodicSobolev.coeff_inclusionCLM, mulCLM_apply, FluidKinetic.coeff_mul, coeff_mulH2L2]
    exact tsum_congr fun m => by simp
  rw [heq]; exact norm_mulH2L2_le f _

private theorem partialDeriv_mul_h3_h2 (j : Fin 3) (f : PeriodicSobolev 3 3) (g : PeriodicSobolev 3 2) :
    let h23 : (2 : ℝ) ≤ 3 := by norm_num
    let h12 : (1 : ℝ) ≤ 2 := by norm_num
    let h02 : (0 : ℝ) ≤ 2 := by norm_num
    let hs2 : (3 : ℝ) < 2 * 2 := by norm_num
    let f2 := PeriodicSobolev.inclusionCLM h23 f
    partialDerivH1 j (PeriodicSobolev.inclusionCLM h12 (mulCLM hs2 f2 g)) =
      PeriodicSobolev.inclusionCLM h02
        (mulCLM hs2 (partialDerivH3 j f) g) +
      mulH2L2 f2 (partialDerivH1 j (PeriodicSobolev.inclusionCLM h12 g)) := by
  intro h23 h12 h02 hs2 f2
  apply PeriodicSobolev.ext_coeff; intro k
  simp only [coeff_partialDerivH1, PeriodicSobolev.coeff_inclusionCLM, PeriodicSobolev.coeff_add,
    mulCLM_apply, FluidKinetic.coeff_mul, coeff_mulH2L2, f2]
  have hs1 := summable_mul_coeff
    (PeriodicSobolev.inclusionCLM h02 (partialDerivH3 j f))
    (PeriodicSobolev.inclusionCLM h02 g) k
  have hs2' := summable_mul_coeff
    (PeriodicSobolev.inclusionCLM h02 f2)
    (partialDerivH1 j (PeriodicSobolev.inclusionCLM h12 g)) k
  simp only [PeriodicSobolev.coeff_inclusionCLM, coeff_partialDerivH1, f2] at hs1 hs2'
  rw [← tsum_mul_left, ← hs1.tsum_add hs2']
  refine tsum_congr fun m => ?_
  simp only [coeff_partialDerivH3]
  have hadd : torusFreq k j = torusFreq m j + torusFreq (k - m) j := by
    simp only [torusFreq_apply, Pi.sub_apply, Int.cast_sub]; ring
  rw [hadd]; push_cast; ring

private theorem norm_mul_l2_le_l4_l4 (f g : PeriodicSobolev 3 2) :
    let h02 : (0 : ℝ) ≤ 2 := by norm_num
    let hs2 : (3 : ℝ) < 2 * 2 := by norm_num
    ENNReal.ofReal ‖PeriodicSobolev.inclusionCLM h02 (mulCLM hs2 f g)‖ ≤
      eLpNorm (fun x => PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.inclusionCLM h02 f) x) 4 volume *
      eLpNorm (fun x => PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.inclusionCLM h02 g) x) 4 volume := by
  intro h02 hs2
  rw [← eLpNorm_two_toL2]
  have hmul_ae : (fun x => PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.inclusionCLM h02 (mulCLM hs2 f g)) x) =ᵐ[volume]
      fun x => PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.inclusionCLM h02 f) x *
        PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.inclusionCLM h02 g) x := by
    have hm := ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ) (toContinuousMapCLM hs2 (mulCLM hs2 f g))
    rw [toLp_toContinuousMapCLM hs2, mulCLM_apply, toContinuousMapCLM_mul] at hm
    have hf := ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ) (toContinuousMapCLM hs2 f)
    rw [toLp_toContinuousMapCLM hs2] at hf
    have hg := ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ) (toContinuousMapCLM hs2 g)
    rw [toLp_toContinuousMapCLM hs2] at hg
    filter_upwards [hm, hf, hg] with x hmx hfx hgx
    change PeriodicSobolev.toL2CLM h02 (FluidKinetic.mul hs2 f g) x =
      PeriodicSobolev.toL2CLM h02 f x * PeriodicSobolev.toL2CLM h02 g x
    rw [hmx, hfx, hgx, ContinuousMap.mul_apply]
  rw [eLpNorm_congr_ae hmul_ae,
      eLpNorm_eq_lintegral_rpow (f := fun x => PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.inclusionCLM h02 f) x *
        PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.inclusionCLM h02 g) x)
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
        ((Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _)),
      eLpNorm_eq_lintegral_rpow (f := fun x => PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.inclusionCLM h02 f) x)
        (by norm_num : (4 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable _),
      eLpNorm_eq_lintegral_rpow (f := fun x => PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.inclusionCLM h02 g) x)
        (by norm_num : (4 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable _)]
  simp only [ENNReal.toReal_ofNat, one_div]
  let f0 : TorusL2 3 := PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.inclusionCLM h02 f)
  let g0 : TorusL2 3 := PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.inclusionCLM h02 g)
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := volume) Real.HolderConjugate.two_two
    ((Lp.aestronglyMeasurable f0).enorm.pow_const (2 : ℝ))
    ((Lp.aestronglyMeasurable g0).enorm.pow_const (2 : ℝ))
  have hrew : (fun x => ‖PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.inclusionCLM h02 f) x *
        PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.inclusionCLM h02 g) x‖ₑ ^ (2 : ℝ)) =
      fun x => ‖PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.inclusionCLM h02 f) x‖ₑ ^ (2 : ℝ) *
        ‖PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.inclusionCLM h02 g) x‖ₑ ^ (2 : ℝ) :=
    funext fun x => by rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  rw [hrew]
  refine (ENNReal.rpow_le_rpow hcs (by norm_num : (0 : ℝ) ≤ 2⁻¹)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  have hp4 : ∀ h : UnitAddTorus (Fin 3) → ℂ,
      (fun x => (‖h x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)) = fun x => ‖h x‖ₑ ^ (4 : ℝ) :=
    fun h => funext fun x => by rw [← ENNReal.rpow_mul]; norm_num
  rw [hp4, hp4]; norm_num; rfl

/-- Explicit constant for the subcritical `H¹` convective estimate
`‖B(u, u)‖_{H¹} ≤ convH1AgmonConst * ‖u‖_{H¹}^{1/2} * ‖u‖_{H²}^{3/2}`. -/
def convH1AgmonConst : ℝ :=
  9 * (20 + 3 * (20 + sobolevL6GradConst ^ (3 / 2 : ℝ)))

theorem convH1AgmonConst_pos : 0 < convH1AgmonConst := by
  unfold convH1AgmonConst; have := sobolevL6GradConst_pos; positivity

/-- **Subcritical `H¹` Convective Bound** via Agmon `L^∞` and Ladyzhenskaya `L⁴`:
`‖B(u, u)‖_{H¹} ≤ convH1AgmonConst * ‖u‖_{H¹}^{1/2} * ‖u‖_{H²}^{3/2}` for real divergence-free
`u ∈ H³(𝕋³)³`. -/
theorem conv_h1_le_agmon {u : PeriodicSobolevVec 3 3} (hu_real : IsRealVec u) (hu_div : IsDivFree u) :
    let h12 : (1 : ℝ) ≤ (3 : ℝ) - 1 := by norm_num
    let h13 : (1 : ℝ) ≤ 3 := by norm_num
    let h23 : (2 : ℝ) ≤ 3 := by norm_num
    ‖inclusionVec h12 (lerayConvHm 3 le_rfl u u)‖ ≤
      convH1AgmonConst * ‖inclusionVec h13 u‖ ^ (1 / 2 : ℝ) *
        ‖inclusionVec h23 u‖ ^ (3 / 2 : ℝ) := by
  intro h12 h13 h23
  have hs2 : (3 : ℝ) < 2 * 2 := by norm_num
  have h02 : (0 : ℝ) ≤ 2 := by norm_num
  have h12' : (1 : ℝ) ≤ 2 := by norm_num
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  let u1 : PeriodicSobolevVec 3 1 := inclusionVec h13 u
  let u2 : PeriodicSobolevVec 3 2 := inclusionVec h23 u
  have h1_le_2 : ‖u1‖ ≤ ‖u2‖ := by
    have : u1 = inclusionVec h12' u2 := (inclusionVec_comp h12' h23 u).symm
    rw [this]; exact norm_inclusionVec_le h12' u2
  let prod : Fin 3 → Fin 3 → PeriodicSobolev 3 2 := fun i j =>
    mulCLM hs2 (u2 j) (partialDerivH3 j (u i))
  let F : PeriodicSobolevVec 3 1 := WithLp.toLp 2 fun i : Fin 3 =>
    ∑ j : Fin 3, PeriodicSobolev.inclusionCLM h12' (prod i j)
  have heq_P : inclusionVec h12 (lerayConvHm 3 le_rfl u u) = lerayProjCLM 3 1 F := by
    apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
    have h1 := congrArg (fun w : PeriodicSobolevVec 3 (-3) => (w i).coeff k)
      (inclusionVec_lerayConvHm 3 le_rfl u u)
    have h2 : (inclusionVec h12 (lerayConvHm 3 le_rfl u u) i).coeff k =
        (lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3) (inclusionVec (by norm_num : (0 : ℝ) ≤ 3) u)
          (inclusionVec (by norm_num : (0 : ℝ) ≤ 3) u) i).coeff k := by
      simpa only [coeff_inclusionVec] using h1
    rw [h2, coeff_lerayConvCLM, coeff_lerayProjCLM]
    congr 1; funext l
    rw [PeriodicSobolev.coeff_sum]
    have hcd := (convectiveCoeff_eq_divConvectiveCoeff (isDivFree_inclusionVec h13 hu_div) u1 l k).symm
    have hcd' : divConvectiveCoeff (inclusionVec (by norm_num : (0 : ℝ) ≤ 3) u)
        (inclusionVec (by norm_num : (0 : ℝ) ≤ 3) u) l k =
        convectiveCoeff (inclusionVec (by norm_num : (0 : ℝ) ≤ 3) u) u1 l k := by
      have h0u : inclusionVec h01 (inclusionVec h13 u) = inclusionVec (by norm_num : (0 : ℝ) ≤ 3) u :=
        inclusionVec_comp h01 h13 u
      simpa only [u1, h0u] using hcd
    rw [hcd']; unfold convectiveCoeff
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [PeriodicSobolev.coeff_inclusionCLM, prod, mulCLM_apply, FluidKinetic.coeff_mul]
    refine tsum_congr fun m => by simp [u1, u2, coeff_partialDerivH1, coeff_partialDerivH3]
  have hnorm_pd_l2 : ∀ (i j : Fin 3),
      ‖PeriodicSobolev.inclusionCLM h02 (partialDerivH3 j (u i))‖ ≤ ‖u1‖ := fun i j => by
    have hsq : ‖PeriodicSobolev.inclusionCLM h02 (partialDerivH3 j (u i))‖ ^ 2 ≤ ‖u1 i‖ ^ 2 := by
      rw [PeriodicSobolev.norm_sq_eq_tsum, PeriodicSobolev.norm_sq_eq_tsum]
      refine Summable.tsum_le_tsum (fun k => ?_)
        (PeriodicSobolev.inclusionCLM h02 (partialDerivH3 j (u i))).summable_norm_sq
        (u1 i).summable_norm_sq
      simp only [PeriodicSobolev.coeff_inclusionCLM, coeff_partialDerivH3, Real.rpow_zero,
        one_mul, Real.rpow_one, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs, u1, coeff_inclusionVec]
      have hf := four_pi_sq_mul_sq_le_norm_torusFreq_sq k j
      rw [torusFreq_apply]; nlinarith [sq_nonneg ‖(u i).coeff k‖]
    exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans (PiLp.norm_apply_le u1 i)
  have hnorm_pd2_l2 : ∀ (i j k : Fin 3),
      ‖partialDerivH1 k (PeriodicSobolev.inclusionCLM h12' (partialDerivH3 j (u i)))‖ ≤ ‖u2‖ :=
    fun i j k => by
      have hsq : ‖partialDerivH1 k (PeriodicSobolev.inclusionCLM h12' (partialDerivH3 j (u i)))‖ ^ 2 ≤
          ‖u2 i‖ ^ 2 := by
        rw [PeriodicSobolev.norm_sq_eq_tsum, PeriodicSobolev.norm_sq_eq_tsum]
        refine Summable.tsum_le_tsum (fun m => ?_)
          (partialDerivH1 k (PeriodicSobolev.inclusionCLM h12' (partialDerivH3 j (u i)))).summable_norm_sq
          (u2 i).summable_norm_sq
        simp only [coeff_partialDerivH1, PeriodicSobolev.coeff_inclusionCLM, coeff_partialDerivH3,
          Real.rpow_zero, one_mul, Real.rpow_two, norm_mul, Complex.norm_I, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs, u2, coeff_inclusionVec]
        have hf1 := four_pi_sq_mul_sq_le_norm_torusFreq_sq m k
        have hf2 := four_pi_sq_mul_sq_le_norm_torusFreq_sq m j
        rw [torusFreq_apply, torusFreq_apply]
        have hmul : (2 * Real.pi * (m k : ℝ)) ^ 2 * (2 * Real.pi * (m j : ℝ)) ^ 2 ≤
            (1 + ‖torusFreq m‖ ^ 2) ^ 2 := by
          have : (2 * Real.pi * (m k : ℝ)) ^ 2 * (2 * Real.pi * (m j : ℝ)) ^ 2 ≤
              ‖torusFreq m‖ ^ 2 * ‖torusFreq m‖ ^ 2 := by gcongr
          nlinarith [sq_nonneg ‖torusFreq m‖]
        nlinarith [sq_nonneg ‖(u i).coeff m‖]
      exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans (PiLp.norm_apply_le u2 i)
  have hnorm_pd_l4 : ∀ (i j : Fin 3),
      eLpNorm (fun x => PeriodicSobolev.toL2Equiv 3
          (PeriodicSobolev.inclusionCLM h02 (partialDerivH3 j (u i))) x) 4 volume ≤
        ENNReal.ofReal (sobolevL6GradConst ^ (3 / 4 : ℝ) * ‖u1‖ ^ (1 / 4 : ℝ) * ‖u2‖ ^ (3 / 4 : ℝ)) :=
    fun i j => by
      let df : PeriodicSobolev 3 1 := PeriodicSobolev.inclusionCLM h12' (partialDerivH3 j (u i))
      have hcomp : PeriodicSobolev.inclusionCLM h02 (partialDerivH3 j (u i)) =
          PeriodicSobolev.inclusionCLM h01 df := by
        apply PeriodicSobolev.ext_coeff; intro k; simp [df]
      rw [hcomp]
      have hl4 := eLpNorm_ladyzhenskaya_four (f := df)
        (isRealValued_inclusionCLM h12' (isRealValued_partialDerivH3 j (hu_real i)))
        (by simp [df, coeff_partialDerivH3])
      refine hl4.trans (ENNReal.ofReal_le_ofReal ?_)
      have hl2 : ‖PeriodicSobolev.inclusionCLM h01 df‖ ≤ ‖u1‖ := by
        rw [← hcomp]; exact hnorm_pd_l2 i j
      have hgr : Real.sqrt (∑ l : Fin 3, ‖partialDerivH1 l df‖ ^ 2) ≤ ‖u2‖ := by
        refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
        refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le u2 i) 2)
        have hs : ∀ l : Fin 3, Summable fun m : Fin 3 → ℤ =>
            (1 + ‖torusFreq m‖ ^ 2) ^ (0 : ℝ) * ‖(partialDerivH1 l df).coeff m‖ ^ 2 :=
          fun l => (partialDerivH1 l df).summable_norm_sq
        simp_rw [PeriodicSobolev.norm_sq_eq_tsum]
        rw [← Summable.tsum_finsetSum fun l _ => hs l]
        refine Summable.tsum_le_tsum (fun m => ?_) (summable_sum fun l _ => hs l) (u2 i).summable_norm_sq
        simp only [coeff_partialDerivH1, PeriodicSobolev.coeff_inclusionCLM, coeff_partialDerivH3,
          Real.rpow_zero, one_mul, Real.rpow_two, norm_mul, Complex.norm_I, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs, coeff_inclusionVec, df, u2]
        rw [← Finset.sum_mul]
        have hf : ∑ l : Fin 3, (torusFreq m l) ^ 2 = ‖torusFreq m‖ ^ 2 := by
          rw [norm_torusFreq_sq]; refine Finset.sum_congr rfl fun l _ => by rw [torusFreq_apply]
        have hj : (torusFreq m j) ^ 2 ≤ ‖torusFreq m‖ ^ 2 := by
          rw [torusFreq_apply]; exact four_pi_sq_mul_sq_le_norm_torusFreq_sq m j
        have hprod_le : ‖torusFreq m‖ ^ 2 * (torusFreq m j) ^ 2 ≤ ‖torusFreq m‖ ^ 2 * ‖torusFreq m‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hj (sq_nonneg _)
        rw [hf]; nlinarith [sq_nonneg ‖torusFreq m‖, sq_nonneg ‖(u i).coeff m‖, hprod_le]
      have hC := sobolevL6GradConst_pos
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hl2 (by norm_num)) (by positivity))
        (Real.rpow_le_rpow (Real.sqrt_nonneg _) hgr (by norm_num)) (by positivity) (by positivity)
  have hnorm_prod : ∀ i j : Fin 3,
      ‖PeriodicSobolev.inclusionCLM h12' (prod i j)‖ ≤
        (20 + 3 * (20 + sobolevL6GradConst ^ (3 / 2 : ℝ))) * ‖u1‖ ^ (1 / 2 : ℝ) * ‖u2‖ ^ (3 / 2 : ℝ) :=
    fun i j => by
      have hsucc : ‖PeriodicSobolev.inclusionCLM h12' (prod i j)‖ ^ 2 =
          ‖PeriodicSobolev.inclusionCLM h01 (PeriodicSobolev.inclusionCLM h12' (prod i j))‖ ^ 2 +
          ∑ k : Fin 3, ‖partialDerivH1 k (PeriodicSobolev.inclusionCLM h12' (prod i j))‖ ^ 2 := by
        let g : PeriodicSobolev 3 1 := PeriodicSobolev.inclusionCLM h12' (prod i j)
        rw [PeriodicSobolev.norm_sq_eq_tsum, PeriodicSobolev.norm_sq_eq_tsum]
        simp_rw [PeriodicSobolev.norm_sq_eq_tsum]
        rw [← Summable.tsum_finsetSum fun k _ => (partialDerivH1 k g).summable_norm_sq,
            ← Summable.tsum_add (PeriodicSobolev.inclusionCLM h01 g).summable_norm_sq
              (summable_sum fun k _ => (partialDerivH1 k g).summable_norm_sq)]
        refine tsum_congr fun q => ?_
        simp only [Real.rpow_one, Real.rpow_zero, one_mul, PeriodicSobolev.coeff_inclusionCLM,
          coeff_partialDerivH1, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          mul_pow, sq_abs, g]
        rw [← Finset.sum_mul]
        have hf : ∑ k : Fin 3, (torusFreq q k) ^ 2 = ‖torusFreq q‖ ^ 2 := by
          rw [norm_torusFreq_sq]; refine Finset.sum_congr rfl fun k _ => by rw [torusFreq_apply]
        rw [hf]; ring
      have hag_j : ‖toContinuousMapCLM hs2 (u2 j)‖ ≤ 20 * ‖u1‖ ^ (1 / 2 : ℝ) * ‖u2‖ ^ (1 / 2 : ℝ) := by
        have h1 := norm_toContinuousMapCLM_le_agmon (u2 j)
        have hu1j : ‖PeriodicSobolev.inclusionCLM h12' (u2 j)‖ ≤ ‖u1‖ := by
          have : PeriodicSobolev.inclusionCLM h12' (u2 j) = u1 j := by
            apply PeriodicSobolev.ext_coeff; intro k; simp [u1, u2]
          rw [this]; exact PiLp.norm_apply_le u1 j
        have hu2j : ‖u2 j‖ ≤ ‖u2‖ := PiLp.norm_apply_le u2 j
        exact h1.trans (by gcongr)
      have hpow32 : ‖u2‖ ^ (1 / 2 : ℝ) * ‖u2‖ = ‖u2‖ ^ (3 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one' (norm_nonneg _) (by norm_num)]
      have hl2 : ‖PeriodicSobolev.inclusionCLM h01 (PeriodicSobolev.inclusionCLM h12' (prod i j))‖ ≤
          20 * ‖u1‖ ^ (1 / 2 : ℝ) * ‖u2‖ ^ (3 / 2 : ℝ) := by
        have hcomp : PeriodicSobolev.inclusionCLM h01 (PeriodicSobolev.inclusionCLM h12' (prod i j)) =
            PeriodicSobolev.inclusionCLM h02 (prod i j) := by
          apply PeriodicSobolev.ext_coeff; intro k; simp
        rw [hcomp]
        calc _ ≤ ‖toContinuousMapCLM hs2 (u2 j)‖ * ‖PeriodicSobolev.inclusionCLM h02 (partialDerivH3 j (u i))‖ :=
              norm_mul_l2_le_linf_l2 (u2 j) (partialDerivH3 j (u i))
          _ ≤ (20 * ‖u1‖ ^ (1 / 2 : ℝ) * ‖u2‖ ^ (1 / 2 : ℝ)) * ‖u2‖ :=
              mul_le_mul hag_j ((hnorm_pd_l2 i j).trans h1_le_2) (norm_nonneg _) (by positivity)
          _ = 20 * ‖u1‖ ^ (1 / 2 : ℝ) * ‖u2‖ ^ (3 / 2 : ℝ) := by
              rw [mul_assoc (20 * ‖u1‖ ^ (1 / 2 : ℝ)), hpow32]
      have hd_k : ∀ k : Fin 3,
          ‖partialDerivH1 k (PeriodicSobolev.inclusionCLM h12' (prod i j))‖ ≤
            (20 + sobolevL6GradConst ^ (3 / 2 : ℝ)) * ‖u1‖ ^ (1 / 2 : ℝ) * ‖u2‖ ^ (3 / 2 : ℝ) := fun k => by
        rw [show prod i j = mulCLM hs2 (PeriodicSobolev.inclusionCLM h23 (u j)) (partialDerivH3 j (u i)) from rfl,
            partialDeriv_mul_h3_h2 k (u j) (partialDerivH3 j (u i))]
        refine (norm_add_le _ _).trans ?_
        have ht1 : ‖PeriodicSobolev.inclusionCLM h02 (mulCLM hs2 (partialDerivH3 k (u j)) (partialDerivH3 j (u i)))‖ ≤
            sobolevL6GradConst ^ (3 / 2 : ℝ) * ‖u1‖ ^ (1 / 2 : ℝ) * ‖u2‖ ^ (3 / 2 : ℝ) := by
          have hC := sobolevL6GradConst_pos
          refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
          refine (norm_mul_l2_le_l4_l4 _ _).trans ?_
          calc _ ≤ ENNReal.ofReal (sobolevL6GradConst ^ (3 / 4 : ℝ) * ‖u1‖ ^ (1 / 4 : ℝ) * ‖u2‖ ^ (3 / 4 : ℝ)) *
                ENNReal.ofReal (sobolevL6GradConst ^ (3 / 4 : ℝ) * ‖u1‖ ^ (1 / 4 : ℝ) * ‖u2‖ ^ (3 / 4 : ℝ)) :=
              mul_le_mul' (hnorm_pd_l4 j k) (hnorm_pd_l4 i j)
            _ = ENNReal.ofReal (sobolevL6GradConst ^ (3 / 2 : ℝ) * ‖u1‖ ^ (1 / 2 : ℝ) * ‖u2‖ ^ (3 / 2 : ℝ)) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
              rw [show (sobolevL6GradConst ^ (3 / 4 : ℝ) * ‖u1‖ ^ (1 / 4 : ℝ) * ‖u2‖ ^ (3 / 4 : ℝ)) *
                    (sobolevL6GradConst ^ (3 / 4 : ℝ) * ‖u1‖ ^ (1 / 4 : ℝ) * ‖u2‖ ^ (3 / 4 : ℝ)) =
                  (sobolevL6GradConst ^ (3 / 4 : ℝ) * sobolevL6GradConst ^ (3 / 4 : ℝ)) *
                  (‖u1‖ ^ (1 / 4 : ℝ) * ‖u1‖ ^ (1 / 4 : ℝ)) *
                  (‖u2‖ ^ (3 / 4 : ℝ) * ‖u2‖ ^ (3 / 4 : ℝ)) by ring,
                ← Real.rpow_add hC,
                ← Real.rpow_add' (norm_nonneg u1) (by norm_num),
                ← Real.rpow_add' (norm_nonneg u2) (by norm_num)]
              norm_num
        have ht2 : ‖mulH2L2 (u2 j) (partialDerivH1 k (PeriodicSobolev.inclusionCLM h12' (partialDerivH3 j (u i))))‖ ≤
            20 * ‖u1‖ ^ (1 / 2 : ℝ) * ‖u2‖ ^ (3 / 2 : ℝ) := by
          calc _ ≤ ‖toContinuousMapCLM hs2 (u2 j)‖ *
                ‖partialDerivH1 k (PeriodicSobolev.inclusionCLM h12' (partialDerivH3 j (u i)))‖ :=
                norm_mulH2L2_le _ _
            _ ≤ (20 * ‖u1‖ ^ (1 / 2 : ℝ) * ‖u2‖ ^ (1 / 2 : ℝ)) * ‖u2‖ :=
                mul_le_mul hag_j (hnorm_pd2_l2 i j k) (norm_nonneg _) (by positivity)
            _ = 20 * ‖u1‖ ^ (1 / 2 : ℝ) * ‖u2‖ ^ (3 / 2 : ℝ) := by
                rw [mul_assoc (20 * ‖u1‖ ^ (1 / 2 : ℝ)), hpow32]
        calc _ ≤ sobolevL6GradConst ^ (3 / 2 : ℝ) * ‖u1‖ ^ (1 / 2 : ℝ) * ‖u2‖ ^ (3 / 2 : ℝ) +
                20 * ‖u1‖ ^ (1 / 2 : ℝ) * ‖u2‖ ^ (3 / 2 : ℝ) := add_le_add ht1 ht2
          _ = (20 + sobolevL6GradConst ^ (3 / 2 : ℝ)) * ‖u1‖ ^ (1 / 2 : ℝ) * ‖u2‖ ^ (3 / 2 : ℝ) := by ring
      have hsum_le : ‖PeriodicSobolev.inclusionCLM h12' (prod i j)‖ ≤
          ‖PeriodicSobolev.inclusionCLM h01 (PeriodicSobolev.inclusionCLM h12' (prod i j))‖ +
          ∑ k : Fin 3, ‖partialDerivH1 k (PeriodicSobolev.inclusionCLM h12' (prod i j))‖ := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [hsucc, Fin.sum_univ_three, Fin.sum_univ_three]
        nlinarith [norm_nonneg (PeriodicSobolev.inclusionCLM h01 (PeriodicSobolev.inclusionCLM h12' (prod i j))),
          norm_nonneg (partialDerivH1 0 (PeriodicSobolev.inclusionCLM h12' (prod i j))),
          norm_nonneg (partialDerivH1 1 (PeriodicSobolev.inclusionCLM h12' (prod i j))),
          norm_nonneg (partialDerivH1 2 (PeriodicSobolev.inclusionCLM h12' (prod i j)))]
      calc _ ≤ 20 * ‖u1‖ ^ (1 / 2 : ℝ) * ‖u2‖ ^ (3 / 2 : ℝ) +
              ∑ _k : Fin 3, (20 + sobolevL6GradConst ^ (3 / 2 : ℝ)) * ‖u1‖ ^ (1 / 2 : ℝ) * ‖u2‖ ^ (3 / 2 : ℝ) :=
            hsum_le.trans (add_le_add hl2 (Finset.sum_le_sum fun k _ => hd_k k))
        _ = (20 + 3 * (20 + sobolevL6GradConst ^ (3 / 2 : ℝ))) * ‖u1‖ ^ (1 / 2 : ℝ) * ‖u2‖ ^ (3 / 2 : ℝ) := by
            simp; ring
  rw [heq_P]
  calc ‖lerayProjCLM 3 1 F‖ ≤ ‖F‖ := norm_lerayProjCLM_le 1 F
    _ ≤ ∑ i : Fin 3, ‖F i‖ := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_three]
        nlinarith [norm_nonneg (F 0), norm_nonneg (F 1), norm_nonneg (F 2)]
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖PeriodicSobolev.inclusionCLM h12' (prod i j)‖ :=
        Finset.sum_le_sum fun i _ => by
          change ‖∑ j : Fin 3, PeriodicSobolev.inclusionCLM h12' (prod i j)‖ ≤ _
          exact norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3,
          (20 + 3 * (20 + sobolevL6GradConst ^ (3 / 2 : ℝ))) * ‖u1‖ ^ (1 / 2 : ℝ) * ‖u2‖ ^ (3 / 2 : ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hnorm_prod i j
    _ = convH1AgmonConst * ‖u1‖ ^ (1 / 2 : ℝ) * ‖u2‖ ^ (3 / 2 : ℝ) := by
        unfold convH1AgmonConst; simp; ring

/-- Explicit constant for the `H²` Banach-algebra convective bound
`‖B(u, u)‖_{H²} ≤ convH2TameConst * ‖u‖_{H²} * ‖u‖_{H³}`. -/
def convH2TameConst : ℝ := 9 * sobolevAlgebraConst 3 2

theorem convH2TameConst_pos : 0 < convH2TameConst := by
  unfold convH2TameConst sobolevAlgebraConst
  have h1 := sobolevSubaddConst_pos 2
  have h2 : 0 < sobolevEmbedConst 3 2 := by
    unfold sobolevEmbedConst
    have hs := summable_one_add_norm_torusFreq_sq_rpow_neg (d := 3) (s := 2) (by norm_num)
    exact Real.sqrt_pos.mpr (by
      simp_rw [sobolevWeight_sq]
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos (one_add_norm_torusFreq_sq_pos 0) _)
        (hs.le_tsum 0 fun _ _ => Real.rpow_nonneg (one_add_norm_torusFreq_sq_pos _).le _))
  positivity

/-- **`H²` Convective Estimate** via the Banach algebra property of `H²(𝕋³)`:
`‖B(u, u)‖_{H²} ≤ convH2TameConst * ‖u‖_{H²} * ‖u‖_{H³}` for divergence-free `u ∈ H³(𝕋³)³`. -/
theorem conv_h2_le_tame {u : PeriodicSobolevVec 3 3} (hu_div : IsDivFree u) :
    let h23 : (2 : ℝ) ≤ 3 := by norm_num
    ‖lerayConvHm 3 le_rfl u u‖ ≤ convH2TameConst * ‖inclusionVec h23 u‖ * ‖u‖ := by
  intro h23
  have hs2 : (3 : ℝ) < 2 * 2 := by norm_num
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have h13 : (1 : ℝ) ≤ 3 := by norm_num
  have h2_eq : (2 : ℝ) ≤ (3 : ℝ) - 1 := by norm_num
  let u2 : PeriodicSobolevVec 3 2 := inclusionVec h23 u
  let prod : Fin 3 → Fin 3 → PeriodicSobolev 3 2 := fun i j =>
    mulCLM hs2 (u2 j) (partialDerivH3 j (u i))
  let F : PeriodicSobolevVec 3 2 := WithLp.toLp 2 fun i : Fin 3 => ∑ j : Fin 3, prod i j
  have heq_P : inclusionVec h2_eq (lerayConvHm 3 le_rfl u u) = lerayProjCLM 3 2 F := by
    apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
    have h1 := congrArg (fun w : PeriodicSobolevVec 3 (-3) => (w i).coeff k)
      (inclusionVec_lerayConvHm 3 le_rfl u u)
    have h2 : (inclusionVec h2_eq (lerayConvHm 3 le_rfl u u) i).coeff k =
        (lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3) (inclusionVec (by norm_num : (0 : ℝ) ≤ 3) u)
          (inclusionVec (by norm_num : (0 : ℝ) ≤ 3) u) i).coeff k := by
      simpa only [coeff_inclusionVec] using h1
    rw [h2, coeff_lerayConvCLM, coeff_lerayProjCLM]
    congr 1; funext l
    rw [PeriodicSobolev.coeff_sum]
    have hcd := (convectiveCoeff_eq_divConvectiveCoeff (isDivFree_inclusionVec h13 hu_div)
      (inclusionVec h13 u) l k).symm
    have hcomp : inclusionVec h01 (inclusionVec h13 u) = inclusionVec (by norm_num : (0 : ℝ) ≤ 3) u :=
      inclusionVec_comp h01 h13 u
    rw [hcomp] at hcd
    rw [hcd]; unfold convectiveCoeff
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [prod, mulCLM_apply, FluidKinetic.coeff_mul]
    refine tsum_congr fun m => by simp [u2, coeff_partialDerivH1, coeff_partialDerivH3]
  have halg_nn : 0 ≤ sobolevAlgebraConst 3 2 := by
    unfold sobolevAlgebraConst
    exact mul_nonneg (mul_nonneg (by norm_num) (sobolevSubaddConst_pos 2).le) (sobolevEmbedConst_nonneg 3 2)
  have hnorm_eq : ‖lerayConvHm 3 le_rfl u u‖ = ‖inclusionVec h2_eq (lerayConvHm 3 le_rfl u u)‖ := by
    have hsq : ‖lerayConvHm 3 le_rfl u u‖ ^ 2 = ‖inclusionVec h2_eq (lerayConvHm 3 le_rfl u u)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [PeriodicSobolev.norm_sq_eq_tsum, PeriodicSobolev.norm_sq_eq_tsum]
      refine tsum_congr fun k => by simp only [coeff_inclusionVec]; norm_num
    nlinarith [norm_nonneg (lerayConvHm 3 le_rfl u u), norm_nonneg (inclusionVec h2_eq (lerayConvHm 3 le_rfl u u))]
  rw [hnorm_eq, heq_P]
  calc ‖lerayProjCLM 3 2 F‖ ≤ ‖F‖ := norm_lerayProjCLM_le 2 F
    _ ≤ ∑ i : Fin 3, ‖F i‖ := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_three]
        nlinarith [norm_nonneg (F 0), norm_nonneg (F 1), norm_nonneg (F 2)]
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖prod i j‖ := Finset.sum_le_sum fun i _ => by
          change ‖∑ j : Fin 3, prod i j‖ ≤ _; exact norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, sobolevAlgebraConst 3 2 * ‖u2‖ * ‖u‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        dsimp only [prod]; rw [mulCLM_apply]
        calc ‖FluidKinetic.mul hs2 (u2 j) (partialDerivH3 j (u i))‖
            ≤ sobolevAlgebraConst 3 2 * ‖u2 j‖ * ‖partialDerivH3 j (u i)‖ :=
              FluidKinetic.norm_mul_le hs2 _ _
          _ ≤ sobolevAlgebraConst 3 2 * ‖u2‖ * ‖u‖ :=
              mul_le_mul (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u2 j) halg_nn)
                ((norm_partialDerivH3_le j (u i)).trans (PiLp.norm_apply_le u i))
                (norm_nonneg _) (by positivity)
    _ = convH2TameConst * ‖u2‖ * ‖u‖ := by
        unfold convH2TameConst; simp; ring

/-! ## Steps 2–4: Parabolic Smoothing Bootstrap `H¹ → H² → H³ → H^m` -/

private theorem duhamel_shift_inclusion_norm_le {ν : ℝ} (hν : 0 < ν)
    {m k : ℕ} (hm : 3 ≤ m) (_hk : 1 ≤ k) (hkm : k ≤ m)
    {u₀ : PeriodicSobolevVec 3 m} {T t₀ r : ℝ} (ht₀ : 0 ≤ t₀) (hr : 0 < r) (htr : t₀ + r < T)
    {u : ℝ → PeriodicSobolevVec 3 m}
    (hu : IsStrongSolutionOnIco ν u₀ hm (ENNReal.ofReal T) u) :
    let hkm_r : (k : ℝ) ≤ m := by exact_mod_cast hkm
    let hk1m : (k : ℝ) - 1 ≤ m := by linarith
    let hk1m1 : (k : ℝ) - 1 ≤ (m : ℝ) - 1 := by linarith
    ‖inclusionVec hkm_r (u (t₀ + r))‖ ≤
      (1 + (ν * r) ^ (-(1 / 2 : ℝ))) * ‖inclusionVec hk1m (u t₀)‖ +
        ∫ s in (0 : ℝ)..r,
          (1 + (ν * (r - s)) ^ (-(1 / 2 : ℝ))) *
            ‖inclusionVec hk1m1 (lerayConvHm m hm (u (t₀ + s)) (u (t₀ + s)))‖ := by
  intro hkm_r hk1m hk1m1
  have hT_pos : 0 < T := by linarith
  have hlt : ENNReal.ofReal (t₀ + r) < ENNReal.ofReal T := (ENNReal.ofReal_lt_ofReal_iff hT_pos).mpr htr
  have hsh := (hu.2 (t₀ + r) (by linarith) hlt).shift hν (by linarith) ⟨ht₀, by linarith⟩
  simp only [add_sub_cancel_left] at hsh
  have hd := congrArg (inclusionVec hkm_r) (hsh.duhamel r ⟨hr.le, le_rfl⟩)
  rw [map_sub] at hd
  have hsh_int : IntervalIntegrable (fun s =>
        heatSemigroupSmoothHm ν (r - s) m (lerayConvHm m hm (u (t₀ + s)) (u (t₀ + s)))) volume 0 r :=
    intervalIntegrable_duhamel_of_continuousOn hν hr.le
      ((lerayConvHm m hm).continuous.comp_continuousOn hsh.continuousOn |>.clm_apply hsh.continuousOn)
  have hcomm : inclusionVec hkm_r (∫ s in (0 : ℝ)..r,
        heatSemigroupSmoothHm ν (r - s) m (lerayConvHm m hm (u (t₀ + s)) (u (t₀ + s)))) =
      ∫ s in (0 : ℝ)..r,
        heatSemigroupSmoothHm ν (r - s) k
          (inclusionVec hk1m1 (lerayConvHm m hm (u (t₀ + s)) (u (t₀ + s)))) := by
    change ((inclusionVec hkm_r).restrictScalars ℝ) (∫ s in (0 : ℝ)..r,
        heatSemigroupSmoothHm ν (r - s) m (lerayConvHm m hm (u (t₀ + s)) (u (t₀ + s)))) = _
    rw [← ((inclusionVec hkm_r).restrictScalars ℝ).intervalIntegral_comp_comm hsh_int]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ s : ℝ, s ≠ r by rw [ae_iff]; simp] with s hne hs
    rw [uIoc_of_le hr.le] at hs
    have hpos : 0 < r - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
    apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro ξ
    simp [coeff_heatSemigroupSmoothHm hν hpos]
  rw [hcomm] at hd
  have h0_eq : inclusionVec hkm_r (heatSemigroup ν r m (u t₀)) =
      heatSemigroupSmoothHm ν r k (inclusionVec hk1m (u t₀)) := by
    apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro ξ
    simp [coeff_heatSemigroup hν.le hr.le, coeff_heatSemigroupSmoothHm hν hr]
  rw [h0_eq] at hd
  have htri : ‖inclusionVec hkm_r (u (t₀ + r))‖ ≤
      ‖heatSemigroupSmoothHm ν r k (inclusionVec hk1m (u t₀))‖ +
        ‖∫ s in (0 : ℝ)..r, heatSemigroupSmoothHm ν (r - s) k
          (inclusionVec hk1m1 (lerayConvHm m hm (u (t₀ + s)) (u (t₀ + s))))‖ := by
    rw [hd]; exact norm_sub_le _ _
  have hI_le : ‖∫ s in (0 : ℝ)..r, heatSemigroupSmoothHm ν (r - s) k
        (inclusionVec hk1m1 (lerayConvHm m hm (u (t₀ + s)) (u (t₀ + s))))‖ ≤
      ∫ s in (0 : ℝ)..r, (1 + (ν * (r - s)) ^ (-(1 / 2 : ℝ))) *
        ‖inclusionVec hk1m1 (lerayConvHm m hm (u (t₀ + s)) (u (t₀ + s)))‖ := by
    let g : ℝ → ℝ := fun s => ‖inclusionVec hk1m1 (lerayConvHm m hm (u (t₀ + s)) (u (t₀ + s)))‖
    have hg_cont : ContinuousOn g (Icc 0 r) :=
      ((inclusionVec hk1m1).continuous.comp_continuousOn
        (((lerayConvHm m hm).continuous.comp_continuousOn hsh.continuousOn).clm_apply hsh.continuousOn)).norm
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
    have hrhs_int : IntervalIntegrable (fun s => (1 + (ν * (r - s)) ^ (-(1 / 2 : ℝ))) * g s) volume 0 r := by
      have hpow : IntervalIntegrable (fun s : ℝ => (r - s) ^ (-(1 / 2 : ℝ))) volume 0 r := by
        have h0 : IntervalIntegrable (fun τ : ℝ => τ ^ (-(1 / 2 : ℝ))) volume 0 r :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num)
        simpa [sub_self] using (h0.comp_sub_left r).symm
      have hdom := ((intervalIntegrable_const (c := (1 : ℝ))).add (hpow.const_mul (ν ^ (-(1 / 2 : ℝ))))).const_mul (max B 0)
      refine hdom.mono_fun' ?_ ?_
      · rw [uIoc_of_le hr.le]
        exact (measurable_const.add ((measurable_const.mul (measurable_const.sub measurable_id)).pow_const _)).aestronglyMeasurable.mul
          ((hg_cont.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self)
      · rw [uIoc_of_le hr.le]; filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hnn : 0 ≤ g s := norm_nonneg _
        have hbd : g s ≤ max B 0 :=
          (show g s ≤ B by
            have := hB s (Ioc_subset_Icc_self hs)
            rwa [Real.norm_of_nonneg hnn] at this).trans (le_max_left _ _)
        have hfac_nn : 0 ≤ 1 + (ν * (r - s)) ^ (-(1 / 2 : ℝ)) :=
          add_nonneg zero_le_one (Real.rpow_nonneg (mul_nonneg hν.le (sub_nonneg.mpr hs.2)) _)
        rw [Real.norm_of_nonneg (mul_nonneg hfac_nn hnn)]
        refine (mul_le_mul_of_nonneg_left hbd hfac_nn).trans_eq ?_
        rw [Real.mul_rpow hν.le (sub_nonneg.mpr hs.2), mul_comm]
    calc _ ≤ ∫ s in (0 : ℝ)..r, ‖heatSemigroupSmoothHm ν (r - s) k
            (inclusionVec hk1m1 (lerayConvHm m hm (u (t₀ + s)) (u (t₀ + s))))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hr.le
      _ ≤ ∫ s in (0 : ℝ)..r, (1 + (ν * (r - s)) ^ (-(1 / 2 : ℝ))) * g s := by
          rw [intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hr.le]
          refine MeasureTheory.integral_mono_ae ?_
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp hrhs_int) ?_
          · have hcomp := (((inclusionVec hkm_r).restrictScalars ℝ).integrable_comp
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp hsh_int)).norm
            refine hcomp.congr ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc,
              ae_restrict_of_ae (show ∀ᵐ s : ℝ, s ≠ r by rw [ae_iff]; simp)] with s hs hne
            have hpos : 0 < r - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
            congr 1; apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro ξ
            simp [coeff_heatSemigroupSmoothHm hν hpos]
          · filter_upwards [ae_restrict_mem measurableSet_Ioc,
              ae_restrict_of_ae (show ∀ᵐ s : ℝ, s ≠ r by rw [ae_iff]; simp)] with s hs hne
            exact norm_heatSemigroupSmoothHm_le hν (sub_pos.mpr (lt_of_le_of_ne hs.2 hne)) k _
  exact htri.trans (add_le_add (norm_heatSemigroupSmoothHm_le hν hr k _) hI_le)

private theorem norm_inclusionVec_eq_of_eq {s₁ s₂ t₁ t₂ : ℝ} (hs : s₁ = s₂)
    (h1 : s₁ ≤ t₁) (h2 : s₂ ≤ t₂) (u : PeriodicSobolevVec 3 t₁) (v : PeriodicSobolevVec 3 t₂)
    (huv : ∀ i k, (u i).coeff k = (v i).coeff k) :
    ‖inclusionVec h1 u‖ = ‖inclusionVec h2 v‖ := by
  subst hs
  congr 1; apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
  simp only [coeff_inclusionVec, huv i k]

/-- **Step 2 (`H¹ → H²`)**: uniform `H¹` bound on `[0, T)` implies uniform `H²` bound on `[0, T)`. -/
theorem prodi_serrin_h2_bound {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m} {T : ℝ} (hT : 0 < T)
    {u : ℝ → PeriodicSobolevVec 3 m}
    (hu : IsStrongSolutionOnIco ν u₀ hm (ENNReal.ofReal T) u)
    {M₁ : ℝ} (hM₁_nn : 0 ≤ M₁)
    (hH1 : ∀ t ∈ Ico 0 T,
      ‖inclusionVec (by exact_mod_cast (by omega : 1 ≤ m) : (1 : ℝ) ≤ m) (u t)‖ ≤ M₁) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧
      ∀ t ∈ Ico 0 T,
        ‖inclusionVec (by exact_mod_cast (by omega : 2 ≤ m) : (2 : ℝ) ≤ m) (u t)‖ ≤ M₂ := by
  have h1m : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have h2m : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  have h3m : (3 : ℝ) ≤ m := by exact_mod_cast hm
  set Cν : ℝ := 1 + ν ^ (-(1 / 2 : ℝ))
  have hCν_pos : 0 < Cν := by positivity
  set B₀ : ℝ := 2 * Cν * M₁ + 1
  have hB₀_pos : 0 < B₀ := by positivity
  set CB : ℝ := convH1AgmonConst
  have hCB_pos : 0 < CB := convH1AgmonConst_pos
  set denom : ℝ := 24 * Cν * CB * (M₁ ^ (1 / 2 : ℝ) + 1) * B₀ ^ (3 / 2 : ℝ)
  have hdenom_pos : 0 < denom := by positivity
  set τ : ℝ := min 1 ((1 / denom) ^ 4)
  have hτ_pos : 0 < τ := lt_min one_pos (pow_pos (div_pos one_pos hdenom_pos) 4)
  have hτ_le1 : τ ≤ 1 := min_le_left _ _
  have hτ_small : 12 * Cν * CB * M₁ ^ (1 / 2 : ℝ) * τ ^ (1 / 4 : ℝ) * B₀ ^ (3 / 2 : ℝ) ≤ 1 / 2 := by
    have hq : τ ^ (1 / 4 : ℝ) ≤ 1 / denom := by
      calc τ ^ (1 / 4 : ℝ) ≤ ((1 / denom) ^ 4) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hτ_pos.le (min_le_right _ _) (by norm_num)
        _ = 1 / denom := by
            rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]; norm_num
    calc 12 * Cν * CB * M₁ ^ (1 / 2 : ℝ) * τ ^ (1 / 4 : ℝ) * B₀ ^ (3 / 2 : ℝ)
        ≤ 12 * Cν * CB * (M₁ ^ (1 / 2 : ℝ) + 1) * (1 / denom) * B₀ ^ (3 / 2 : ℝ) := by
          gcongr; linarith
      _ = 1 / 2 := by dsimp only [denom]; field_simp [hdenom_pos.ne']; ring
  -- Local smoothing bootstrap on `[t₀, t₀ + δ₀]` whenever `t₀ ≥ 0`, `t₀ + δ₀ < T`, `δ₀ ≤ τ`.
  have hboot : ∀ {t₀ δ₀ : ℝ}, 0 ≤ t₀ → 0 < δ₀ → δ₀ ≤ τ → t₀ + δ₀ < T →
      ∀ r ∈ Icc 0 δ₀, r ^ (1 / 2 : ℝ) * ‖inclusionVec h2m (u (t₀ + r))‖ ≤ B₀ := by
    intro t₀ δ₀ ht₀ hδ₀ hδ₀_τ hlt_T
    have hu_end := hu.2 (t₀ + δ₀) (by linarith) ((ENNReal.ofReal_lt_ofReal_iff hT).mpr hlt_T)
    let φ : ℝ → ℝ := fun r => r ^ (1 / 2 : ℝ) * ‖inclusionVec h2m (u (t₀ + r))‖
    have hφ_cont : ContinuousOn φ (Icc 0 δ₀) :=
      (continuous_id.rpow_const fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousOn.mul
        (((inclusionVec h2m).continuous.comp_continuousOn
          (hu_end.continuousOn.comp (continuous_const.add continuous_id).continuousOn fun r hr =>
            ⟨by dsimp; linarith [hr.1], by dsimp; linarith [hr.2]⟩)).norm)
    by_contra hnot
    push Not at hnot
    obtain ⟨r₁, hr₁_mem, hr₁_gt⟩ := hnot
    let S : Set ℝ := {r ∈ Icc 0 δ₀ | B₀ ≤ φ r}
    have hS_ne : S.Nonempty := ⟨r₁, hr₁_mem, hr₁_gt.le⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hr => hr.1.1⟩
    have hS_closed : IsClosed S :=
      hφ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    set rstar : ℝ := sInf S
    have hrstar_mem : rstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hrstar_pos : 0 < rstar := by
      rcases eq_or_lt_of_le hrstar_mem.1.1 with h0 | hpos
      · have hφ0 : φ 0 = 0 := by simp [φ]
        have hle0 : B₀ ≤ 0 := hφ0 ▸ (h0 ▸ hrstar_mem).2
        linarith [hB₀_pos]
      · exact hpos
    have hφ_le : ∀ s ∈ Icc 0 rstar, φ s ≤ B₀ := fun s hs => by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · by_contra hgt; push Not at hgt
        -- We know `φ x ≤ B₀` for `x ∈ (0, rstar)`, so by left-continuity `φ rstar ≤ B₀`.
        have hlim : Tendsto φ (𝓝[<] rstar) (𝓝 (φ rstar)) :=
          (hφ_cont.continuousWithinAt ⟨hs.1, hrstar_mem.1.2⟩).mono_of_mem_nhdsWithin (by
            filter_upwards [Ioo_mem_nhdsLT hrstar_pos] with x hx
            exact ⟨hx.1.le, hx.2.le.trans hrstar_mem.1.2⟩)
        have hle_ev : ∀ᶠ x in 𝓝[<] rstar, φ x ≤ B₀ := by
          filter_upwards [Ioo_mem_nhdsLT hrstar_pos] with x hx
          by_contra hxgt; push Not at hxgt
          exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hx.1.le, hx.2.le.trans hrstar_mem.1.2⟩, hxgt.le⟩) hx.2
        exact not_lt_of_ge (le_of_tendsto hlim hle_ev) hgt
      · by_contra hgt; push Not at hgt
        exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hs.1, hlt.le.trans hrstar_mem.1.2⟩, hgt.le⟩) hlt
    -- Plug `φ s ≤ B₀` into the `H²` Duhamel estimate at `rstar`.
    have hduh := duhamel_shift_inclusion_norm_le hν hm (by norm_num : 1 ≤ 2) (by omega : 2 ≤ m)
      ht₀ hrstar_pos (by linarith [hrstar_mem.1.2]) hu
    dsimp only at hduh
    have hr1 : rstar ≤ 1 := hrstar_mem.1.2.trans (hδ₀_τ.trans hτ_le1)
    have h21m : (2 : ℝ) - 1 ≤ (m : ℝ) := by linarith [h1m]
    have h21m1 : (2 : ℝ) - 1 ≤ (m : ℝ) - 1 := by linarith [h3m]
    have hterm1 : rstar ^ (1 / 2 : ℝ) * ((1 + (ν * rstar) ^ (-(1 / 2 : ℝ))) * ‖inclusionVec h21m (u t₀)‖) ≤
        Cν * M₁ := by
      have h1 : ‖inclusionVec h21m (u t₀)‖ ≤ M₁ := by
        rw [norm_inclusionVec_eq_of_eq (by norm_num : (2 : ℝ) - 1 = 1) h21m h1m (u t₀) (u t₀) (fun _ _ => rfl)]
        exact hH1 t₀ ⟨ht₀, by linarith⟩
      have h2 : rstar ^ (1 / 2 : ℝ) * (1 + (ν * rstar) ^ (-(1 / 2 : ℝ))) ≤ Cν := by
        rw [Real.mul_rpow hν.le hrstar_pos.le, mul_add, mul_one,
            show rstar ^ (1 / 2 : ℝ) * (ν ^ (-(1 / 2 : ℝ)) * rstar ^ (-(1 / 2 : ℝ))) =
              ν ^ (-(1 / 2 : ℝ)) * (rstar ^ (1 / 2 : ℝ) * rstar ^ (-(1 / 2 : ℝ))) by ring,
            ← Real.rpow_add hrstar_pos, add_neg_cancel, Real.rpow_zero, mul_one]
        have : rstar ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hrstar_pos.le hr1 (by norm_num)
        dsimp only [Cν]; linarith
      calc _ = (rstar ^ (1 / 2 : ℝ) * (1 + (ν * rstar) ^ (-(1 / 2 : ℝ)))) *
              ‖inclusionVec h21m (u t₀)‖ := by ring
        _ ≤ Cν * M₁ := mul_le_mul h2 h1 (norm_nonneg _) hCν_pos.le
    have hterm2 : rstar ^ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..rstar,
          (1 + (ν * (rstar - s)) ^ (-(1 / 2 : ℝ))) *
            ‖inclusionVec h21m1
              (lerayConvHm m hm (u (t₀ + s)) (u (t₀ + s)))‖ ≤ 1 / 2 := by
      have hker_le : ∀ s ∈ Ioo 0 rstar,
          (1 + (ν * (rstar - s)) ^ (-(1 / 2 : ℝ))) *
            ‖inclusionVec h21m1
              (lerayConvHm m hm (u (t₀ + s)) (u (t₀ + s)))‖ ≤
          (Cν * CB * M₁ ^ (1 / 2 : ℝ) * B₀ ^ (3 / 2 : ℝ)) *
            ((rstar - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(3 / 4 : ℝ))) := fun s hs => by
        have hpos_rs : 0 < rstar - s := sub_pos.mpr hs.2
        have h1rs : 1 ≤ (rstar - s) ^ (-(1 / 2 : ℝ)) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpos_rs (by linarith [hs.1, hr1]) (by norm_num)
        have hf_k : 1 + (ν * (rstar - s)) ^ (-(1 / 2 : ℝ)) ≤ Cν * (rstar - s) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.mul_rpow hν.le hpos_rs.le]; dsimp only [Cν]; nlinarith [Real.rpow_nonneg hν.le (-(1 / 2 : ℝ))]
        have hconv : ‖inclusionVec h21m1
              (lerayConvHm m hm (u (t₀ + s)) (u (t₀ + s)))‖ ≤
            CB * M₁ ^ (1 / 2 : ℝ) * ‖inclusionVec h2m (u (t₀ + s))‖ ^ (3 / 2 : ℝ) := by
          have hst : t₀ + s ∈ Ico 0 T := ⟨by linarith [hs.1], by linarith [hs.2, hrstar_mem.1.2]⟩
          have h13 : (1 : ℝ) ≤ 3 := by norm_num
          have h23 : (2 : ℝ) ≤ 3 := by norm_num
          have h12_3 : (1 : ℝ) ≤ (3 : ℝ) - 1 := by norm_num
          have hinc_eq := inclusionVec_lerayConvHm_eq hm (u (t₀ + s)) (u (t₀ + s))
          have heq_n : ‖inclusionVec h21m1 (lerayConvHm m hm (u (t₀ + s)) (u (t₀ + s)))‖ =
              ‖inclusionVec h12_3 (lerayConvHm 3 le_rfl (inclusionVec h3m (u (t₀ + s))) (inclusionVec h3m (u (t₀ + s))))‖ := by
            refine norm_inclusionVec_eq_of_eq (by norm_num : (2 : ℝ) - 1 = 1) h21m1 h12_3 _ _ ?_
            intro i q
            have hq := congrArg (fun w => (w i).coeff q) hinc_eq
            simpa only [coeff_inclusionVec] using hq
          rw [heq_n]
          have hag := conv_h1_le_agmon
            (isRealVec_inclusionVec h3m (hu_end.isReal (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2, hrstar_mem.1.2]⟩))
            (isDivFree_inclusionVec h3m (hu_end.isDivFree (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2, hrstar_mem.1.2]⟩))
          dsimp only at hag
          have h1n : ‖inclusionVec h13 (inclusionVec h3m (u (t₀ + s)))‖ = ‖inclusionVec h1m (u (t₀ + s))‖ := by
            rw [inclusionVec_comp]
          have h2n : ‖inclusionVec h23 (inclusionVec h3m (u (t₀ + s)))‖ = ‖inclusionVec h2m (u (t₀ + s))‖ := by
            rw [inclusionVec_comp]
          rw [h1n, h2n] at hag
          exact hag.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hH1 (t₀ + s) hst) (by norm_num)) hCB_pos.le)
            (Real.rpow_nonneg (norm_nonneg _) _))
        have hu2_bd : ‖inclusionVec h2m (u (t₀ + s))‖ ^ (3 / 2 : ℝ) ≤
            B₀ ^ (3 / 2 : ℝ) * s ^ (-(3 / 4 : ℝ)) := by
          have hφs : s ^ (1 / 2 : ℝ) * ‖inclusionVec h2m (u (t₀ + s))‖ ≤ B₀ := hφ_le s ⟨hs.1.le, hs.2.le⟩
          have hle : ‖inclusionVec h2m (u (t₀ + s))‖ ≤ B₀ * s ^ (-(1 / 2 : ℝ)) := by
            have hmul := mul_le_mul_of_nonneg_right hφs (Real.rpow_nonneg hs.1.le (-(1 / 2 : ℝ)))
            have hcan : s ^ (1 / 2 : ℝ) * ‖inclusionVec h2m (u (t₀ + s))‖ * s ^ (-(1 / 2 : ℝ)) =
                ‖inclusionVec h2m (u (t₀ + s))‖ := by
              rw [mul_assoc, mul_comm ‖_‖, ← mul_assoc, ← Real.rpow_add hs.1, add_neg_cancel, Real.rpow_zero, one_mul]
            rwa [hcan] at hmul
          calc _ ≤ (B₀ * s ^ (-(1 / 2 : ℝ))) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (norm_nonneg _) hle (by norm_num)
            _ = B₀ ^ (3 / 2 : ℝ) * s ^ (-(3 / 4 : ℝ)) := by
                rw [Real.mul_rpow hB₀_pos.le (Real.rpow_nonneg hs.1.le _), ← Real.rpow_mul hs.1.le]; norm_num
        calc _ ≤ (Cν * (rstar - s) ^ (-(1 / 2 : ℝ))) *
                (CB * M₁ ^ (1 / 2 : ℝ) * (B₀ ^ (3 / 2 : ℝ) * s ^ (-(3 / 4 : ℝ)))) :=
              mul_le_mul hf_k (hconv.trans (mul_le_mul_of_nonneg_left hu2_bd (by positivity))) (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hsing_int : IntervalIntegrable (fun s => (rstar - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(3 / 4 : ℝ))) volume 0 rstar := by
        have hmid := half_pos hrstar_pos
        have h1 : IntervalIntegrable (fun s => (rstar - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(3 / 4 : ℝ))) volume 0 (rstar / 2) :=
          ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(3 / 4))).const_mul ((rstar / 2) ^ (-(1 / 2 : ℝ)))).mono_fun'
            (by rw [uIoc_of_le hmid.le]; exact (((continuous_const.sub continuous_id).measurable.pow_const _).mul (measurable_id.pow_const _)).aestronglyMeasurable)
            (by rw [uIoc_of_le hmid.le]; filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
                rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (by linarith [hs.2] : s ≤ rstar)) _) (Real.rpow_nonneg hs.1.le _))]
                exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hmid (by linarith [hs.2]) (by norm_num)) (Real.rpow_nonneg hs.1.le _))
        have h2 : IntervalIntegrable (fun s => (rstar - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(3 / 4 : ℝ))) volume (rstar / 2) rstar := by
          have hp : IntervalIntegrable (fun s : ℝ => (rstar - s) ^ (-(1 / 2 : ℝ))) volume (rstar / 2) rstar := by
            simpa [show rstar - rstar / 2 = rstar / 2 by ring, sub_self] using
              ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2)) (a := 0) (b := rstar / 2)).comp_sub_left rstar).symm
          exact (hp.const_mul ((rstar / 2) ^ (-(3 / 4 : ℝ)))).mono_fun'
            (by rw [uIoc_of_le (by linarith : rstar / 2 ≤ rstar)]; exact (((continuous_const.sub continuous_id).measurable.pow_const _).mul (measurable_id.pow_const _)).aestronglyMeasurable)
            (by rw [uIoc_of_le (by linarith : rstar / 2 ≤ rstar)]; filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
                rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _) (Real.rpow_nonneg (by linarith [hs.1] : 0 ≤ s) _)), mul_comm]
                exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hmid hs.1.le (by norm_num)) (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _))
        exact h1.trans h2
      have hker_ae : ∀ᵐ s ∂(volume.restrict (Ioc 0 rstar)),
          (1 + (ν * (rstar - s)) ^ (-(1 / 2 : ℝ))) *
            ‖inclusionVec h21m1
              (lerayConvHm m hm (u (t₀ + s)) (u (t₀ + s)))‖ ≤
          (Cν * CB * M₁ ^ (1 / 2 : ℝ) * B₀ ^ (3 / 2 : ℝ)) *
            ((rstar - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(3 / 4 : ℝ))) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae (show ∀ᵐ s : ℝ, s ≠ rstar by rw [ae_iff]; simp)] with s hs hne
        exact hker_le s ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩
      have hI_bd : ∫ s in (0 : ℝ)..rstar,
            (1 + (ν * (rstar - s)) ^ (-(1 / 2 : ℝ))) *
              ‖inclusionVec h21m1
                (lerayConvHm m hm (u (t₀ + s)) (u (t₀ + s)))‖ ≤
          (Cν * CB * M₁ ^ (1 / 2 : ℝ) * B₀ ^ (3 / 2 : ℝ)) * (12 * rstar ^ (-(1 / 4 : ℝ))) := by
        calc _ ≤ ∫ s in (0 : ℝ)..rstar,
                (Cν * CB * M₁ ^ (1 / 2 : ℝ) * B₀ ^ (3 / 2 : ℝ)) *
                  ((rstar - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(3 / 4 : ℝ))) := by
              rw [intervalIntegral.integral_of_le hrstar_pos.le, intervalIntegral.integral_of_le hrstar_pos.le]
              refine MeasureTheory.integral_mono_ae ?_
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le hrstar_pos.le).mp (hsing_int.const_mul _)) hker_ae
              · exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le hrstar_pos.le).mp (hsing_int.const_mul _)).mono'
                  ((measurable_const.add ((measurable_const.mul (measurable_const.sub measurable_id)).pow_const _)).aestronglyMeasurable.mul
                    ((((inclusionVec h21m1).continuous.comp_continuousOn
                      (((lerayConvHm m hm).continuous.comp_continuousOn
                        (hu_end.continuousOn.comp (continuous_const.add continuous_id).continuousOn fun r hr =>
                          ⟨by dsimp; linarith [hr.1], by dsimp; linarith [hr.2]⟩)).clm_apply
                        (hu_end.continuousOn.comp (continuous_const.add continuous_id).continuousOn fun r hr =>
                          ⟨by dsimp; linarith [hr.1], by dsimp; linarith [hr.2]⟩))).norm.aestronglyMeasurable measurableSet_Icc).mono_set
                      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hrstar_mem.1.2))))
                  ((ae_restrict_mem measurableSet_Ioc).and hker_ae |>.mono fun s ⟨hs, hle⟩ => by
                    rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg (mul_nonneg hν.le (sub_nonneg.mpr hs.2)) _)) (norm_nonneg _))]; exact hle))
          _ = (Cν * CB * M₁ ^ (1 / 2 : ℝ) * B₀ ^ (3 / 2 : ℝ)) *
                ∫ s in (0 : ℝ)..rstar, (rstar - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(3 / 4 : ℝ)) :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (integral_rpow_neg_half_neg_three_quarter_le hrstar_pos) (by positivity)
      have hr14 : rstar ^ (1 / 2 : ℝ) * rstar ^ (-(1 / 4 : ℝ)) ≤ τ ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hrstar_pos, show (1 / 2 : ℝ) + -(1 / 4 : ℝ) = 1 / 4 by norm_num]
        exact Real.rpow_le_rpow hrstar_pos.le (hrstar_mem.1.2.trans hδ₀_τ) (by norm_num)
      calc _ ≤ rstar ^ (1 / 2 : ℝ) * ((Cν * CB * M₁ ^ (1 / 2 : ℝ) * B₀ ^ (3 / 2 : ℝ)) * (12 * rstar ^ (-(1 / 4 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hI_bd (by positivity)
        _ = 12 * Cν * CB * M₁ ^ (1 / 2 : ℝ) * (rstar ^ (1 / 2 : ℝ) * rstar ^ (-(1 / 4 : ℝ))) * B₀ ^ (3 / 2 : ℝ) := by ring
        _ ≤ 12 * Cν * CB * M₁ ^ (1 / 2 : ℝ) * τ ^ (1 / 4 : ℝ) * B₀ ^ (3 / 2 : ℝ) := by gcongr
        _ ≤ 1 / 2 := hτ_small
    have hmul := mul_le_mul_of_nonneg_left hduh (Real.rpow_nonneg hrstar_pos.le (1 / 2 : ℝ))
    rw [mul_add] at hmul
    have hcontra : φ rstar ≤ Cν * M₁ + 1 / 2 := hmul.trans (add_le_add hterm1 hterm2)
    have hlt_B : Cν * M₁ + 1 / 2 < B₀ := by dsimp only [B₀]; linarith [mul_nonneg hCν_pos.le hM₁_nn]
    exact not_lt_of_ge (hrstar_mem.2.trans hcontra) hlt_B
  -- Cover `[0, T)` by compact `[0, T - a]` and `[T - a, T)` using `t₀ = T - 2a`.
  set a : ℝ := min T τ / 2
  have ha_pos : 0 < a := half_pos (lt_min hT hτ_pos)
  have h2a_le_T : 2 * a ≤ T := by dsimp only [a]; linarith [min_le_left T τ]
  have h2a_le_τ : 2 * a ≤ τ := by dsimp only [a]; linarith [min_le_right T τ]
  have hlt_a : ENNReal.ofReal (T - a) < ENNReal.ofReal T := (ENNReal.ofReal_lt_ofReal_iff hT).mpr (by linarith)
  have hu_comp := hu.2 (T - a) (by linarith) hlt_a
  obtain ⟨Mc, hMc⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((inclusionVec h2m).continuous.comp_continuousOn hu_comp.continuousOn)
  set M₂ : ℝ := max (max Mc 0) (B₀ * a ^ (-(1 / 2 : ℝ)))
  refine ⟨M₂, le_trans (le_max_right Mc 0) (le_max_left _ _), fun t ht => ?_⟩
  by_cases hle : t ≤ T - a
  · have hb := hMc t ⟨ht.1, hle⟩
    simp only [Function.comp_apply] at hb
    exact hb.trans ((le_max_left Mc 0).trans (le_max_left _ _))
  · push Not at hle
    set t₀ : ℝ := T - 2 * a
    set r : ℝ := t - t₀
    have hr_ge : a ≤ r := by dsimp only [r, t₀]; linarith
    have hr_lt : r < 2 * a := by dsimp only [r, t₀]; linarith [ht.2]
    have hb := hboot (t₀ := t₀) (δ₀ := (r + 2 * a) / 2)
      (by linarith) (by linarith) (by linarith) (by dsimp only [t₀]; linarith)
      r ⟨by linarith, by linarith⟩
    rw [show t₀ + r = t by dsimp only [r]; ring] at hb
    have hmul := mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg (by linarith : 0 ≤ r) (-(1 / 2 : ℝ)))
    have hcan : r ^ (1 / 2 : ℝ) * ‖inclusionVec h2m (u t)‖ * r ^ (-(1 / 2 : ℝ)) = ‖inclusionVec h2m (u t)‖ := by
      rw [mul_assoc, mul_comm ‖_‖, ← mul_assoc, ← Real.rpow_add (by linarith : 0 < r), add_neg_cancel, Real.rpow_zero, one_mul]
    rw [hcan] at hmul
    exact (hmul.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha_pos hr_ge (by norm_num)) hB₀_pos.le)).trans (le_max_right _ _)

/-- **Step 3 (`H² → H³`)**: uniform `H²` bound on `[0, T)` implies uniform `H³` bound on `[0, T)`. -/
theorem prodi_serrin_h3_bound {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m} {T : ℝ} (hT : 0 < T)
    {u : ℝ → PeriodicSobolevVec 3 m}
    (hu : IsStrongSolutionOnIco ν u₀ hm (ENNReal.ofReal T) u)
    {M₂ : ℝ} (hM₂_nn : 0 ≤ M₂)
    (hH2 : ∀ t ∈ Ico 0 T,
      ‖inclusionVec (by exact_mod_cast (by omega : 2 ≤ m) : (2 : ℝ) ≤ m) (u t)‖ ≤ M₂) :
    ∃ M₃ : ℝ, 0 ≤ M₃ ∧
      ∀ t ∈ Ico 0 T,
        ‖inclusionVec (by exact_mod_cast hm : (3 : ℝ) ≤ m) (u t)‖ ≤ M₃ := by
  have h2m : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  have h3m : (3 : ℝ) ≤ m := by exact_mod_cast hm
  set Cν : ℝ := 1 + ν ^ (-(1 / 2 : ℝ))
  have hCν_pos : 0 < Cν := by positivity
  set C₂ : ℝ := convH2TameConst
  have hC₂_pos : 0 < C₂ := convH2TameConst_pos
  set B₀ : ℝ := 2 * Cν * M₂ + 1
  have hB₀_pos : 0 < B₀ := by positivity
  set denom : ℝ := 8 * Cν * C₂ * (M₂ + 1)
  have hdenom_pos : 0 < denom := by positivity
  set τ : ℝ := min 1 ((1 / denom) ^ 2)
  have hτ_pos : 0 < τ := lt_min one_pos (pow_pos (div_pos one_pos hdenom_pos) 2)
  have hτ_le1 : τ ≤ 1 := min_le_left _ _
  have hτ_small : 4 * Cν * C₂ * M₂ * τ ^ (1 / 2 : ℝ) ≤ 1 / 2 := by
    have hq : τ ^ (1 / 2 : ℝ) ≤ 1 / denom := by
      calc τ ^ (1 / 2 : ℝ) ≤ ((1 / denom) ^ 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hτ_pos.le (min_le_right _ _) (by norm_num)
        _ = 1 / denom := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
    calc 4 * Cν * C₂ * M₂ * τ ^ (1 / 2 : ℝ)
        ≤ 4 * Cν * C₂ * (M₂ + 1) * (1 / denom) := by gcongr; linarith
      _ = 1 / 2 := by dsimp only [denom]; field_simp [hdenom_pos.ne']; ring
  have hboot : ∀ {t₀ δ₀ : ℝ}, 0 ≤ t₀ → 0 < δ₀ → δ₀ ≤ τ → t₀ + δ₀ < T →
      ∀ r ∈ Icc 0 δ₀, r ^ (1 / 2 : ℝ) * ‖inclusionVec h3m (u (t₀ + r))‖ ≤ B₀ := by
    intro t₀ δ₀ ht₀ hδ₀ hδ₀_τ hlt_T
    have hu_end := hu.2 (t₀ + δ₀) (by linarith) ((ENNReal.ofReal_lt_ofReal_iff hT).mpr hlt_T)
    let φ : ℝ → ℝ := fun r => r ^ (1 / 2 : ℝ) * ‖inclusionVec h3m (u (t₀ + r))‖
    have hφ_cont : ContinuousOn φ (Icc 0 δ₀) :=
      (continuous_id.rpow_const fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousOn.mul
        (((inclusionVec h3m).continuous.comp_continuousOn
          (hu_end.continuousOn.comp (continuous_const.add continuous_id).continuousOn fun r hr =>
            ⟨by dsimp; linarith [hr.1], by dsimp; linarith [hr.2]⟩)).norm)
    obtain ⟨r_max, hr_max_mem, hr_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hδ₀.le⟩ hφ_cont
    set K : ℝ := φ r_max
    have hK_nn : 0 ≤ K := mul_nonneg (Real.rpow_nonneg hr_max_mem.1 _) (norm_nonneg _)
    have hK_bd : K ≤ Cν * M₂ + (1 / 2 : ℝ) * K := by
      rcases eq_or_lt_of_le hr_max_mem.1 with h0 | hr_pos
      · have : K = 0 := by dsimp only [K, φ]; rw [← h0]; simp
        rw [this]; positivity
      · have hduh := duhamel_shift_inclusion_norm_le hν hm (by norm_num : 1 ≤ 3) hm
          ht₀ hr_pos (by linarith [hr_max_mem.2]) hu
        have hr1 : r_max ≤ 1 := hr_max_mem.2.trans (hδ₀_τ.trans hτ_le1)
        have h31m : (3 : ℝ) - 1 ≤ (m : ℝ) := by linarith [h2m]
        have hterm1 : r_max ^ (1 / 2 : ℝ) * ((1 + (ν * r_max) ^ (-(1 / 2 : ℝ))) *
              ‖inclusionVec h31m (u t₀)‖) ≤ Cν * M₂ := by
          have h1 : ‖inclusionVec h31m (u t₀)‖ ≤ M₂ := by
            rw [norm_inclusionVec_eq_of_eq (by norm_num : (3 : ℝ) - 1 = 2) h31m h2m (u t₀) (u t₀) (fun _ _ => rfl)]
            exact hH2 t₀ ⟨ht₀, by linarith⟩
          have h2 : r_max ^ (1 / 2 : ℝ) * (1 + (ν * r_max) ^ (-(1 / 2 : ℝ))) ≤ Cν := by
            rw [Real.mul_rpow hν.le hr_pos.le, mul_add, mul_one,
                show r_max ^ (1 / 2 : ℝ) * (ν ^ (-(1 / 2 : ℝ)) * r_max ^ (-(1 / 2 : ℝ))) =
                  ν ^ (-(1 / 2 : ℝ)) * (r_max ^ (1 / 2 : ℝ) * r_max ^ (-(1 / 2 : ℝ))) by ring,
                ← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero, mul_one]
            have : r_max ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hr_pos.le hr1 (by norm_num)
            dsimp only [Cν]; linarith
          calc _ = (r_max ^ (1 / 2 : ℝ) * (1 + (ν * r_max) ^ (-(1 / 2 : ℝ)))) *
                  ‖inclusionVec h31m (u t₀)‖ := by ring
            _ ≤ Cν * M₂ := mul_le_mul h2 h1 (norm_nonneg _) hCν_pos.le
        have hterm2 : r_max ^ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..r_max,
              (1 + (ν * (r_max - s)) ^ (-(1 / 2 : ℝ))) *
                ‖inclusionVec (by linarith [h3m] : (3 : ℝ) - 1 ≤ (m : ℝ) - 1)
                  (lerayConvHm m hm (u (t₀ + s)) (u (t₀ + s)))‖ ≤ (1 / 2 : ℝ) * K := by
          have hker_le : ∀ s ∈ Ioo 0 r_max,
              (1 + (ν * (r_max - s)) ^ (-(1 / 2 : ℝ))) *
                ‖inclusionVec (by linarith [h3m] : (3 : ℝ) - 1 ≤ (m : ℝ) - 1)
                  (lerayConvHm m hm (u (t₀ + s)) (u (t₀ + s)))‖ ≤
              (Cν * C₂ * M₂ * K) * ((r_max - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) := fun s hs => by
            have hpos_rs : 0 < r_max - s := sub_pos.mpr hs.2
            have h1rs : 1 ≤ (r_max - s) ^ (-(1 / 2 : ℝ)) :=
              Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpos_rs (by linarith [hs.1, hr1]) (by norm_num)
            have hf_k : 1 + (ν * (r_max - s)) ^ (-(1 / 2 : ℝ)) ≤ Cν * (r_max - s) ^ (-(1 / 2 : ℝ)) := by
              rw [Real.mul_rpow hν.le hpos_rs.le]; dsimp only [Cν]; nlinarith [Real.rpow_nonneg hν.le (-(1 / 2 : ℝ))]
            have hconv : ‖inclusionVec (by linarith [h3m] : (3 : ℝ) - 1 ≤ (m : ℝ) - 1)
                  (lerayConvHm m hm (u (t₀ + s)) (u (t₀ + s)))‖ ≤
                C₂ * M₂ * ‖inclusionVec h3m (u (t₀ + s))‖ := by
              rw [inclusionVec_lerayConvHm_eq hm]
              have hst : t₀ + s ∈ Ico 0 T := ⟨by linarith [hs.1], by linarith [hs.2, hr_max_mem.2]⟩
              have htame := conv_h2_le_tame
                (isDivFree_inclusionVec h3m (hu_end.isDivFree (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2, hr_max_mem.2]⟩))
              simp only [inclusionVec_comp] at htame
              exact htame.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hH2 (t₀ + s) hst) hC₂_pos.le) (norm_nonneg _))
            have hu3_bd : ‖inclusionVec h3m (u (t₀ + s))‖ ≤ K * s ^ (-(1 / 2 : ℝ)) := by
              have hφs : φ s ≤ K := hr_max ⟨hs.1.le, hs.2.le.trans hr_max_mem.2⟩
              have hmul := mul_le_mul_of_nonneg_right hφs (Real.rpow_nonneg hs.1.le (-(1 / 2 : ℝ)))
              have hcan : φ s * s ^ (-(1 / 2 : ℝ)) = ‖inclusionVec h3m (u (t₀ + s))‖ := by
                dsimp only [φ]
                rw [mul_assoc, mul_comm ‖_‖, ← mul_assoc, ← Real.rpow_add hs.1, add_neg_cancel, Real.rpow_zero, one_mul]
              rwa [hcan] at hmul
            calc _ ≤ (Cν * (r_max - s) ^ (-(1 / 2 : ℝ))) * (C₂ * M₂ * (K * s ^ (-(1 / 2 : ℝ)))) :=
                  mul_le_mul hf_k (hconv.trans (mul_le_mul_of_nonneg_left hu3_bd (by positivity))) (norm_nonneg _) (by positivity)
              _ = _ := by ring
          have hsing_int : IntervalIntegrable (fun s => (r_max - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) volume 0 r_max := by
            have hmid := half_pos hr_pos
            have h1 : IntervalIntegrable (fun s => (r_max - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) volume 0 (r_max / 2) :=
              ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul ((r_max / 2) ^ (-(1 / 2 : ℝ)))).mono_fun'
                (by rw [uIoc_of_le hmid.le]; exact (((continuous_const.sub continuous_id).measurable.pow_const _).mul (measurable_id.pow_const _)).aestronglyMeasurable)
                (by rw [uIoc_of_le hmid.le]; filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
                    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (by linarith [hs.2] : s ≤ r_max)) _) (Real.rpow_nonneg hs.1.le _))]
                    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hmid (by linarith [hs.2]) (by norm_num)) (Real.rpow_nonneg hs.1.le _))
            have h2 : IntervalIntegrable (fun s => (r_max - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) volume (r_max / 2) r_max := by
              have hp : IntervalIntegrable (fun s : ℝ => (r_max - s) ^ (-(1 / 2 : ℝ))) volume (r_max / 2) r_max := by
                simpa [show r_max - r_max / 2 = r_max / 2 by ring, sub_self] using
                  ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2)) (a := 0) (b := r_max / 2)).comp_sub_left r_max).symm
              exact (hp.const_mul ((r_max / 2) ^ (-(1 / 2 : ℝ)))).mono_fun'
                (by rw [uIoc_of_le (by linarith : r_max / 2 ≤ r_max)]; exact (((continuous_const.sub continuous_id).measurable.pow_const _).mul (measurable_id.pow_const _)).aestronglyMeasurable)
                (by rw [uIoc_of_le (by linarith : r_max / 2 ≤ r_max)]; filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
                    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _) (Real.rpow_nonneg (by linarith [hs.1] : 0 ≤ s) _)), mul_comm]
                    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hmid hs.1.le (by norm_num)) (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _))
            exact h1.trans h2
          have hker_ae : ∀ᵐ s ∂(volume.restrict (Ioc 0 r_max)),
              (1 + (ν * (r_max - s)) ^ (-(1 / 2 : ℝ))) *
                ‖inclusionVec (by linarith [h3m] : (3 : ℝ) - 1 ≤ (m : ℝ) - 1)
                  (lerayConvHm m hm (u (t₀ + s)) (u (t₀ + s)))‖ ≤
              (Cν * C₂ * M₂ * K) * ((r_max - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) := by
            filter_upwards [ae_restrict_mem measurableSet_Ioc,
              ae_restrict_of_ae (show ∀ᵐ s : ℝ, s ≠ r_max by rw [ae_iff]; simp)] with s hs hne
            exact hker_le s ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩
          have hI_bd : ∫ s in (0 : ℝ)..r_max,
                (1 + (ν * (r_max - s)) ^ (-(1 / 2 : ℝ))) *
                  ‖inclusionVec (by linarith [h3m] : (3 : ℝ) - 1 ≤ (m : ℝ) - 1)
                    (lerayConvHm m hm (u (t₀ + s)) (u (t₀ + s)))‖ ≤
              (Cν * C₂ * M₂ * K) * 4 := by
            calc _ ≤ ∫ s in (0 : ℝ)..r_max,
                    (Cν * C₂ * M₂ * K) * ((r_max - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) := by
                  rw [intervalIntegral.integral_of_le hr_pos.le, intervalIntegral.integral_of_le hr_pos.le]
                  refine MeasureTheory.integral_mono_ae ?_
                    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr_pos.le).mp (hsing_int.const_mul _)) hker_ae
                  · exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le hr_pos.le).mp (hsing_int.const_mul _)).mono'
                      ((measurable_const.add ((measurable_const.mul (measurable_const.sub measurable_id)).pow_const _)).aestronglyMeasurable.mul
                        ((((inclusionVec (by linarith [h3m] : (3 : ℝ) - 1 ≤ (m : ℝ) - 1)).continuous.comp_continuousOn
                          (((lerayConvHm m hm).continuous.comp_continuousOn
                            (hu_end.continuousOn.comp (continuous_const.add continuous_id).continuousOn fun r hr =>
                              ⟨by dsimp; linarith [hr.1], by dsimp; linarith [hr.2]⟩)).clm_apply
                            (hu_end.continuousOn.comp (continuous_const.add continuous_id).continuousOn fun r hr =>
                              ⟨by dsimp; linarith [hr.1], by dsimp; linarith [hr.2]⟩))).norm.aestronglyMeasurable measurableSet_Icc).mono_set
                          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hr_max_mem.2))))
                      ((ae_restrict_mem measurableSet_Ioc).and hker_ae |>.mono fun s ⟨hs, hle⟩ => by
                        rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg (mul_nonneg hν.le (sub_nonneg.mpr hs.2)) _)) (norm_nonneg _))]; exact hle))
              _ = (Cν * C₂ * M₂ * K) * ∫ s in (0 : ℝ)..r_max, (r_max - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) :=
                  intervalIntegral.integral_const_mul _ _
              _ ≤ _ := mul_le_mul_of_nonneg_left (integral_rpow_neg_half_neg_half_le hr_pos) (by positivity)
          have hr12 : r_max ^ (1 / 2 : ℝ) ≤ τ ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hr_pos.le (hr_max_mem.2.trans hδ₀_τ) (by norm_num)
          calc _ ≤ r_max ^ (1 / 2 : ℝ) * ((Cν * C₂ * M₂ * K) * 4) :=
                mul_le_mul_of_nonneg_left hI_bd (by positivity)
            _ = (4 * Cν * C₂ * M₂ * r_max ^ (1 / 2 : ℝ)) * K := by ring
            _ ≤ (4 * Cν * C₂ * M₂ * τ ^ (1 / 2 : ℝ)) * K := by gcongr
            _ ≤ (1 / 2 : ℝ) * K := mul_le_mul_of_nonneg_right hτ_small hK_nn
        have hmul := mul_le_mul_of_nonneg_left hduh (Real.rpow_nonneg hr_pos.le (1 / 2 : ℝ))
        rw [mul_add] at hmul
        exact hmul.trans (add_le_add hterm1 hterm2)
    have hK_le : K ≤ B₀ := by dsimp only [B₀]; linarith
    intro r hr; exact (hr_max hr).trans hK_le
  set a : ℝ := min T τ / 2
  have ha_pos : 0 < a := half_pos (lt_min hT hτ_pos)
  have h2a_le_T : 2 * a ≤ T := by dsimp only [a]; linarith [min_le_left T τ]
  have h2a_le_τ : 2 * a ≤ τ := by dsimp only [a]; linarith [min_le_right T τ]
  have hlt_a : ENNReal.ofReal (T - a) < ENNReal.ofReal T := (ENNReal.ofReal_lt_ofReal_iff hT).mpr (by linarith)
  have hu_comp := hu.2 (T - a) (by linarith) hlt_a
  obtain ⟨Mc, hMc⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((inclusionVec h3m).continuous.comp_continuousOn hu_comp.continuousOn)
  set M₃ : ℝ := max (max Mc 0) (B₀ * a ^ (-(1 / 2 : ℝ)))
  refine ⟨M₃, le_trans (le_max_right Mc 0) (le_max_left _ _), fun t ht => ?_⟩
  by_cases hle : t ≤ T - a
  · have hb := hMc t ⟨ht.1, hle⟩
    simp only [Function.comp_apply] at hb
    exact hb.trans ((le_max_left Mc 0).trans (le_max_left _ _))
  · push Not at hle
    set t₀ : ℝ := T - 2 * a
    set r : ℝ := t - t₀
    have hr_ge : a ≤ r := by dsimp only [r, t₀]; linarith
    have hr_lt : r < 2 * a := by dsimp only [r, t₀]; linarith [ht.2]
    have hb := hboot (t₀ := t₀) (δ₀ := (r + 2 * a) / 2)
      (by linarith) (by linarith) (by linarith) (by dsimp only [t₀]; linarith)
      r ⟨by linarith, by linarith⟩
    rw [show t₀ + r = t by dsimp only [r]; ring] at hb
    have hmul := mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg (by linarith : 0 ≤ r) (-(1 / 2 : ℝ)))
    have hcan : r ^ (1 / 2 : ℝ) * ‖inclusionVec h3m (u t)‖ * r ^ (-(1 / 2 : ℝ)) = ‖inclusionVec h3m (u t)‖ := by
      rw [mul_assoc, mul_comm ‖_‖, ← mul_assoc, ← Real.rpow_add (by linarith : 0 < r), add_neg_cancel, Real.rpow_zero, one_mul]
    rw [hcan] at hmul
    exact (hmul.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha_pos hr_ge (by norm_num)) hB₀_pos.le)).trans (le_max_right _ _)

/-- **Step 4 (`H³ → H^m`)**: uniform `H³` bound implies integrable `L^∞` vorticity and hence
uniform `H^m` bound via `bkm_bound_of_integrable_vorticity`. -/
theorem prodi_serrin_hm_bound {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m} {T : ℝ} (hT : 0 < T)
    {u : ℝ → PeriodicSobolevVec 3 m}
    (hu : IsStrongSolutionOnIco ν u₀ hm (ENNReal.ofReal T) u)
    {p : ℝ} {q : ℝ≥0∞} (hpq : IsProdiSerrinPair p q)
    (hPS : HasProdiSerrinNorm p q T (fun t => inclusionVec (by positivity : (0 : ℝ) ≤ m) (u t))) :
    ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖u t‖ ≤ M := by
  have hm5 : (5 : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : 5 < 2 * m)
  have h3m : (3 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨M₁, _, hM₁_nn, _, hH1, _⟩ := prodi_serrin_h1_bound hν hT hu hpq hPS
  obtain ⟨M₂, hM₂_nn, hH2⟩ := prodi_serrin_h2_bound hν hT hu hM₁_nn hH1
  obtain ⟨M₃, hM₃_nn, hH3⟩ := prodi_serrin_h3_bound hν hT hu hM₂_nn hH2
  set Cω : ℝ := ‖(toContinuousMapVecCLM (by norm_num : (3 : ℝ) < 2 * (3 - 1))).comp
    ((curlCLM (3 - 1)).comp (inclusionVec (by norm_num : (3 : ℝ) - 1 + 1 ≤ 3)))‖
  have hω_bd : ∀ t ∈ Ico 0 T, curlInfNorm hm5 (u t) ≤ Cω * M₃ := fun t ht => by
    have heq : curlInfNorm hm5 (u t) = curlInfNorm (by norm_num : (5 : ℝ) < 2 * 3) (inclusionVec h3m (u t)) := by
      unfold curlInfNorm linfNormVec
      congr 1; apply ContinuousMap.ext; intro x; apply PiLp.ext; intro i
      change (toContinuousMapCLM _ (curlVec (u t) i) x) =
        (toContinuousMapCLM _ (curlVec (inclusionVec h3m (u t)) i) x)
      rw [← (hasSum_toContinuousMapCLM_apply _ _ x).tsum_eq,
          ← (hasSum_toContinuousMapCLM_apply _ _ x).tsum_eq]
      refine tsum_congr fun k => ?_
      simp [curlVec, coeff_curlCLM]
    rw [heq]
    have hle : curlInfNorm (by norm_num : (5 : ℝ) < 2 * 3) (inclusionVec h3m (u t)) ≤
        Cω * ‖inclusionVec h3m (u t)‖ := by
      have hcv : curlVec (inclusionVec h3m (u t)) =
          curlCLM (3 - 1) (inclusionVec (by norm_num : (3 : ℝ) - 1 + 1 ≤ 3) (inclusionVec h3m (u t))) := by
        apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
        simp [curlVec, coeff_curlCLM]
      unfold curlInfNorm linfNormVec
      rw [hcv]
      exact ContinuousLinearMap.le_opNorm
        ((toContinuousMapVecCLM (by norm_num : (3 : ℝ) < 2 * (3 - 1))).comp
          ((curlCLM (3 - 1)).comp (inclusionVec (by norm_num : (3 : ℝ) - 1 + 1 ≤ 3))))
        (inclusionVec h3m (u t))
    exact hle.trans (mul_le_mul_of_nonneg_left (hH3 t ht)
      (norm_nonneg ((toContinuousMapVecCLM (by norm_num : (3 : ℝ) < 2 * (3 - 1))).comp
        ((curlCLM (3 - 1)).comp (inclusionVec (by norm_num : (3 : ℝ) - 1 + 1 ≤ 3))))))
  have hω_cont : ContinuousOn (fun t => curlInfNorm hm5 (u t)) (Ico 0 T) := fun t ht =>
    (((continuous_curlInfNorm hm5).comp_continuousOn
      (hu.2 ((t + T) / 2) (by linarith [ht.1])
        ((ENNReal.ofReal_lt_ofReal_iff hT).mpr (by linarith [ht.2]))).continuousOn).continuousWithinAt
      ⟨ht.1, by linarith [ht.2]⟩).mono_of_mem_nhdsWithin (by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith [ht.2] : t < (t + T) / 2)),
          self_mem_nhdsWithin] with s hs1 hs2
        exact ⟨hs2.1, hs1.le⟩)
  have hω_int : IntegrableOn (fun t => curlInfNorm hm5 (u t)) (Ico 0 T) volume :=
    (integrableOn_const (by simp [Real.volume_Ico] : volume (Ico (0 : ℝ) T) ≠ ⊤) (C := Cω * M₃)).mono'
      (hω_cont.aestronglyMeasurable measurableSet_Ico)
      ((ae_restrict_mem measurableSet_Ico).mono fun t ht => by
        rw [Real.norm_of_nonneg (curlInfNorm_nonneg hm5 _)]; exact hω_bd t ht)
  exact bkm_bound_of_integrable_vorticity hν hT hu hω_int

/-! ## Prodi–Serrin Continuation and Blow-Up Criterion (1959, 1962, 1967) -/

/-- **Prodi–Serrin Continuation Criterion**: if a strong `H^m` solution (`m ≥ 3`) on `[0, T)`
(`T > 0`) satisfies `∫⁻_{[0, T)} ‖u(t)‖_{L^q}^p dt < ∞` for a Prodi–Serrin pair `(p, q)`
(`2 ≤ p < ∞`, `3 < q ≤ ∞`, `2/p + 3/q = 1`), then it extends strongly past `T`. -/
theorem prodi_serrin_continuation {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m} {T : ℝ} (hT : 0 < T)
    {u : ℝ → PeriodicSobolevVec 3 m}
    (hu : IsStrongSolutionOnIco ν u₀ hm (ENNReal.ofReal T) u)
    {p : ℝ} {q : ℝ≥0∞} (hpq : IsProdiSerrinPair p q)
    (hPS : HasProdiSerrinNorm p q T (fun t => inclusionVec (by positivity : (0 : ℝ) ≤ m) (u t))) :
    ∃ (δ : ℝ) (w : ℝ → PeriodicSobolevVec 3 m),
      0 < δ ∧ IsStrongSolution ν u₀ hm (T + δ) w ∧ ∀ t ∈ Ico 0 T, w t = u t := by
  obtain ⟨M, hM⟩ := prodi_serrin_hm_bound hν hT hu hpq hPS
  exact exists_extension_of_bounded hν hT hu hM

/-- **Prodi–Serrin Blow-Up Criterion**: if the maximal strong existence time
`T* = maximalStrongTime ν u₀ hm` is finite (`T* < ⊤`), then for every Prodi–Serrin pair
`(p, q)` (`2 ≤ p < ∞`, `3 < q ≤ ∞`, `2/p + 3/q = 1`),
`∫⁻_{[0, T*)} ‖u(t)‖_{L^q}^p dt = ⊤` (and `t ↦ (‖u(t)‖_{L^q}).toReal ^ p` is not integrable). -/
theorem prodi_serrin_blowup {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} (hm : 3 ≤ m) {u₀ : PeriodicSobolevVec 3 m}
    (hu₀_real : IsRealVec u₀) (hu₀_div : IsDivFree u₀)
    {u : ℝ → PeriodicSobolevVec 3 m}
    (hu : IsStrongSolutionOnIco ν u₀ hm (maximalStrongTime ν u₀ hm) u)
    (hfin : maximalStrongTime ν u₀ hm < ⊤)
    {p : ℝ} {q : ℝ≥0∞} (hpq : IsProdiSerrinPair p q) :
    let h0m : (0 : ℝ) ≤ m := by positivity
    let Ts : ℝ := (maximalStrongTime ν u₀ hm).toReal
    ¬ HasProdiSerrinNorm p q Ts (fun t => inclusionVec h0m (u t)) ∧
    ∫⁻ t in Ico (0 : ℝ) Ts, (velELqNorm q (inclusionVec h0m (u t))) ^ p = ⊤ ∧
    ¬ IntegrableOn (fun t => (velELqNorm q (inclusionVec h0m (u t))).toReal ^ p) (Ico 0 Ts) volume := by
  intro h0m Ts
  have hT_pos : 0 < maximalStrongTime ν u₀ hm := maximalStrongTime_pos hν hm hu₀_real hu₀_div
  have hTs_pos : 0 < Ts := ENNReal.toReal_pos hT_pos.ne' hfin.ne
  have hTs_eq : ENNReal.ofReal Ts = maximalStrongTime ν u₀ hm := ENNReal.ofReal_toReal hfin.ne
  have hnot_ps : ¬ HasProdiSerrinNorm p q Ts (fun t => inclusionVec h0m (u t)) := by
    intro hPS
    have hu' : IsStrongSolutionOnIco ν u₀ hm (ENNReal.ofReal Ts) u := hTs_eq ▸ hu
    obtain ⟨δ, w, hδ, hw, _⟩ := prodi_serrin_continuation hν hTs_pos hu' hpq hPS
    have hmem : ENNReal.ofReal (Ts + δ) ∈
        {T : ℝ≥0∞ | ∃ v, IsStrongSolutionOnIco ν u₀ hm T v} :=
      ⟨w, ENNReal.ofReal_pos.mpr (by linarith), fun t ht hlt =>
        hw.mono ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hlt).le⟩
    have hgt : maximalStrongTime ν u₀ hm < ENNReal.ofReal (Ts + δ) := by
      rw [← hTs_eq]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    exact not_lt_of_ge (le_sSup hmem) hgt
  have htop : ∫⁻ t in Ico (0 : ℝ) Ts, (velELqNorm q (inclusionVec h0m (u t))) ^ p = ⊤ :=
    not_lt_top_iff.mp hnot_ps
  have hnot_int : ¬ IntegrableOn (fun t => (velELqNorm q (inclusionVec h0m (u t))).toReal ^ p)
      (Ico 0 Ts) volume := by
    intro hint
    have hps : HasProdiSerrinNorm p q Ts (fun t => inclusionVec h0m (u t)) := by
      unfold HasProdiSerrinNorm
      have hp_pos : 0 < p := by linarith [hpq.1]
      have hcongr : ∫⁻ t in Ico (0 : ℝ) Ts, (velELqNorm q (inclusionVec h0m (u t))) ^ p =
          ∫⁻ t in Ico (0 : ℝ) Ts, ENNReal.ofReal ((velELqNorm q (inclusionVec h0m (u t))).toReal ^ p) :=
        setLIntegral_congr_fun measurableSet_Ico fun t _ => by
          have hfin_t : velELqNorm q (inclusionVec h0m (u t)) ≠ ⊤ :=
            ((velELqNorm_le_linfNormVec (by exact_mod_cast (by omega : 3 < 2 * m) : (3 : ℝ) < 2 * m) (u t)).trans_lt ENNReal.ofReal_lt_top).ne
          rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_pos.le, ENNReal.ofReal_toReal hfin_t]
      rw [hcongr]
      have hfi := hint.hasFiniteIntegral
      unfold HasFiniteIntegral at hfi
      simpa only [Real.enorm_eq_ofReal (Real.rpow_nonneg ENNReal.toReal_nonneg p)] using hfi
    exact hnot_ps hps
  exact ⟨hnot_ps, htop, hnot_int⟩

/-! ## `L^p_t L^q_x` Prodi–Serrin Weak–Strong Uniqueness and Regularity Upgrade -/

/-- **Prodi–Serrin Regularity Upgrade (`u₀ ∈ H^m`, `m ≥ 3`)**: any Leray–Hopf weak solution `u`
with initial datum `u₀ ∈ H^m(𝕋³)³` (`m ≥ 3`) satisfying `HasProdiSerrinNorm p q T u` on `[0, T]`
coincides on `[0, T]` with the unique strong `H^m` solution. -/
theorem prodi_serrin_weak_is_strong {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → PeriodicSobolevVec 3 0}
    (hu : IsLerayHopfWeakSolution ν (inclusionVec (by positivity : (0 : ℝ) ≤ m) u₀) u)
    {p : ℝ} {q : ℝ≥0∞} (hpq : IsProdiSerrinPair p q)
    (hPS : HasProdiSerrinNorm p q T u) :
    let h0m : (0 : ℝ) ≤ m := by positivity
    ∃ u_str : ℝ → PeriodicSobolevVec 3 m,
      IsStrongSolution ν u₀ hm T u_str ∧
      ∀ t ∈ Icc 0 T, u t = inclusionVec h0m (u_str t) := by
  intro h0m
  have hu₀_real : IsRealVec u₀ := fun i k => by
    have := hu.isReal 0 le_rfl i k
    simpa [hu.init_eq] using this
  have hu₀_div : IsDivFree u₀ := fun k => by
    have := hu.isDivFree 0 le_rfl k
    simpa [hu.init_eq] using this
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · refine ⟨fun _ => u₀, ?_, fun t ht => ?_⟩
    · refine
        { isReal := fun _ _ => hu₀_real
          isDivFree := fun _ _ => hu₀_div
          init_eq := rfl
          continuousOn := continuousOn_const
          duhamel := fun t ht => by
            have ht0 : t = 0 := le_antisymm ht.2 ht.1
            subst ht0; simp [heatSemigroup_zero hν.le] }
    · have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0; exact hu.init_eq
  · obtain ⟨u_max, hu_max, _, _⟩ := exists_maximal_strong_solution hν hm hu₀_real hu₀_div
    set Tstar : ℝ≥0∞ := maximalStrongTime ν u₀ hm
    have hgt : ENNReal.ofReal T < Tstar := by
      by_contra hle
      push Not at hle
      have hfin : Tstar < ⊤ := hle.trans_lt ENNReal.ofReal_lt_top
      set Ts : ℝ := Tstar.toReal
      have hTs_le : Ts ≤ T := by
        rw [← ENNReal.ofReal_le_ofReal_iff hT, ENNReal.ofReal_toReal hfin.ne]; exact hle
      have hTs_pos : 0 < Ts := ENNReal.toReal_pos (maximalStrongTime_pos hν hm hu₀_real hu₀_div).ne' hfin.ne
      have hcoinc : ∀ t ∈ Ico 0 Ts, u t = inclusionVec h0m (u_max t) := fun t ht => by
        have hlt : ENNReal.ofReal t < Tstar := by
          rw [← ENNReal.ofReal_toReal hfin.ne]; exact (ENNReal.ofReal_lt_ofReal_iff hTs_pos).mpr ht.2
        exact weak_strong_uniqueness hν ht.1 (hu_max.2 t ht.1 hlt) hu t ⟨ht.1, le_rfl⟩
      have hps_max : HasProdiSerrinNorm p q Ts (fun t => inclusionVec h0m (u_max t)) := by
        unfold HasProdiSerrinNorm at hPS ⊢
        calc ∫⁻ t in Ico (0 : ℝ) Ts, (velELqNorm q (inclusionVec h0m (u_max t))) ^ p
            = ∫⁻ t in Ico (0 : ℝ) Ts, (velELqNorm q (u t)) ^ p :=
              setLIntegral_congr_fun measurableSet_Ico fun t ht => by rw [hcoinc t ht]
          _ ≤ ∫⁻ t in Ico (0 : ℝ) T, (velELqNorm q (u t)) ^ p :=
              MeasureTheory.lintegral_mono_set (Ico_subset_Ico_right hTs_le)
          _ < ⊤ := hPS
      exact (prodi_serrin_blowup hν hm hu₀_real hu₀_div hu_max hfin hpq).1 hps_max
    have hu_T : IsStrongSolution ν u₀ hm T u_max := hu_max.2 T hT hgt
    exact ⟨u_max, hu_T, weak_strong_uniqueness hν hT hu_T hu⟩

/-- **General `L^p_t L^q_x` Prodi–Serrin Weak–Strong Uniqueness (`u₀ ∈ H^m`, `m ≥ 3`)**:
if `u` and `v` are Leray–Hopf weak solutions sharing initial datum `u₀ ∈ H^m(𝕋³)³` (`m ≥ 3`)
and `u` satisfies `HasProdiSerrinNorm p q T u` for a Prodi–Serrin pair `(p, q)`, then
`v t = u t` for every `t ∈ [0, T]`. -/
theorem prodi_serrin_weak_strong_uniqueness {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m} {T : ℝ} (hT : 0 ≤ T)
    {u v : ℝ → PeriodicSobolevVec 3 0}
    (hu : IsLerayHopfWeakSolution ν (inclusionVec (by positivity : (0 : ℝ) ≤ m) u₀) u)
    (hv : IsLerayHopfWeakSolution ν (inclusionVec (by positivity : (0 : ℝ) ≤ m) u₀) v)
    {p : ℝ} {q : ℝ≥0∞} (hpq : IsProdiSerrinPair p q)
    (hPS : HasProdiSerrinNorm p q T u) :
    ∀ t ∈ Icc 0 T, v t = u t := by
  obtain ⟨u_str, hu_str, hu_eq⟩ := prodi_serrin_weak_is_strong hν (hm := hm) hT hu hpq hPS
  have hv_eq := weak_strong_uniqueness hν hT hu_str hv
  intro t ht; rw [hv_eq t ht, hu_eq t ht]

/-- **Exact Energy Equality for Prodi–Serrin Leray–Hopf Solutions (`u₀ ∈ H^m`, `m ≥ 3`)**. -/
theorem prodi_serrin_energy_eq {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → PeriodicSobolevVec 3 0}
    (hu : IsLerayHopfWeakSolution ν (inclusionVec (by positivity : (0 : ℝ) ≤ m) u₀) u)
    {p : ℝ} {q : ℝ≥0∞} (hpq : IsProdiSerrinPair p q)
    (hPS : HasProdiSerrinNorm p q T u)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (1 / 2 : ℝ) * ‖u t‖ ^ 2 + ν * ∫ s in (0 : ℝ)..t, gradNormSq (u s) =
      (1 / 2 : ℝ) * ‖inclusionVec (by positivity : (0 : ℝ) ≤ m) u₀‖ ^ 2 := by
  obtain ⟨u_str, hu_str, hu_eq⟩ := prodi_serrin_weak_is_strong hν (hm := hm) hT hu hpq hPS
  have hen := hu_str.energy_eq hν hT ht
  rw [hu_eq t ht]
  have hint : ∫ s in (0 : ℝ)..t, gradNormSq (u s) =
      ∫ s in (0 : ℝ)..t, gradNormSq (inclusionVec (by positivity : (0 : ℝ) ≤ m) (u_str s)) :=
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le ht.1] at hs; rw [hu_eq s ⟨hs.1, hs.2.trans ht.2⟩]
  rw [hint]; exact hen

/-! ## Non-Vacuous Concrete Witnesses -/

/-- Every Prodi–Serrin pair `(p, q)` is satisfied by the explicit shear-mode flow
`singleModeSolutionHm ν m` on every finite interval `[0, T]`. -/
theorem hasProdiSerrinNorm_singleMode {ν : ℝ} (hν : 0 < ν) {m : ℕ} (hm : 3 ≤ m)
    {p : ℝ} {q : ℝ≥0∞} (hpq : IsProdiSerrinPair p q) {T : ℝ} (_hT : 0 ≤ T) :
    HasProdiSerrinNorm p q T
      (fun t => inclusionVec (by positivity : (0 : ℝ) ≤ m) (singleModeSolutionHm ν m t)) := by
  have h0m : (0 : ℝ) ≤ m := by positivity
  have hm3 : (3 : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : 3 < 2 * m)
  have hp_pos : 0 < p := by linarith [hpq.1]
  set M : ℝ := sobolevEmbedConst 3 m * ‖singleModeInitHm m‖
  have hM_nn : 0 ≤ M := mul_nonneg (sobolevEmbedConst_nonneg 3 m) (norm_nonneg _)
  have hbd : ∀ t ∈ Ico (0 : ℝ) T,
      velELqNorm q (inclusionVec h0m (singleModeSolutionHm ν m t)) ≤ ENNReal.ofReal M := fun t ht => by
    refine (velELqNorm_le_linfNormVec hm3 (singleModeSolutionHm ν m t)).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    calc linfNormVec hm3 (singleModeSolutionHm ν m t)
        ≤ sobolevEmbedConst 3 m * ‖singleModeSolutionHm ν m t‖ := linfNormVec_le_sobolev hm3 _
      _ = sobolevEmbedConst 3 m * (Real.exp (-ν * (2 * Real.pi) ^ 2 * t) * ‖singleModeInitHm m‖) := by
          unfold singleModeSolutionHm
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ M := by
          have hexp1 : Real.exp (-ν * (2 * Real.pi) ^ 2 * t) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by
              have hnn : 0 ≤ ν * (2 * Real.pi) ^ 2 * t := mul_nonneg (mul_nonneg hν.le (sq_nonneg _)) ht.1
              linarith)
          dsimp only [M]; nlinarith [sobolevEmbedConst_nonneg 3 m, norm_nonneg (singleModeInitHm m)]
  unfold HasProdiSerrinNorm
  calc ∫⁻ t in Ico (0 : ℝ) T, (velELqNorm q (inclusionVec h0m (singleModeSolutionHm ν m t))) ^ p
      ≤ ∫⁻ _t in Ico (0 : ℝ) T, (ENNReal.ofReal M) ^ p :=
        setLIntegral_mono' measurableSet_Ico fun t ht => ENNReal.rpow_le_rpow (hbd t ht) hp_pos.le
    _ = (ENNReal.ofReal M) ^ p * ENNReal.ofReal T := by
        rw [setLIntegral_const, Real.volume_Ico, sub_zero]
    _ < ⊤ := ENNReal.mul_lt_top
        (by rw [ENNReal.ofReal_rpow_of_nonneg hM_nn hp_pos.le]; exact ENNReal.ofReal_lt_top)
        ENNReal.ofReal_lt_top

/-- Concrete witness instantiating `prodi_serrin_continuation`,
`prodi_serrin_weak_strong_uniqueness`, and `prodi_serrin_energy_eq` on the nonzero shear-mode
flow at the classical Prodi–Serrin pairs `(2, ⊤)`, `(4, 6)`, and `(8, 4)`. -/
theorem prodi_serrin_witness_singleMode {ν : ℝ} (hν : 0 < ν) {m : ℕ} (hm : 3 ≤ m)
    {T : ℝ} (hT : 0 < T) :
    let h0m : (0 : ℝ) ≤ m := by positivity
    singleModeInitHm m ≠ 0 ∧
    IsProdiSerrinPair 2 ⊤ ∧ IsProdiSerrinPair 4 6 ∧ IsProdiSerrinPair 8 4 ∧
    (∀ (p : ℝ) (q : ℝ≥0∞), IsProdiSerrinPair p q →
      HasProdiSerrinNorm p q T (fun t => inclusionVec h0m (singleModeSolutionHm ν m t))) ∧
    (∀ v : ℝ → PeriodicSobolevVec 3 0,
      IsLerayHopfWeakSolution ν (inclusionVec h0m (singleModeInitHm m)) v →
      ∀ t ∈ Icc 0 T, v t = inclusionVec h0m (singleModeSolutionHm ν m t)) ∧
    (1 / 2 : ℝ) * ‖inclusionVec h0m (singleModeSolutionHm ν m T)‖ ^ 2 +
        ν * ∫ s in (0 : ℝ)..T, gradNormSq (inclusionVec h0m (singleModeSolutionHm ν m s)) =
      (1 / 2 : ℝ) * ‖inclusionVec h0m (singleModeInitHm m)‖ ^ 2 := by
  intro h0m
  have hglob := isGlobalStrongSolution_singleMode hν hm
  have hweak := hglob.isLerayHopfWeakSolution hν
  have hps2 := hasProdiSerrinNorm_singleMode hν hm isProdiSerrinPair_two_top hT.le
  refine ⟨singleModeInitHm_ne_zero m, isProdiSerrinPair_two_top, isProdiSerrinPair_four_six,
    isProdiSerrinPair_eight_four,
    fun p q hpq => hasProdiSerrinNorm_singleMode hν hm hpq hT.le,
    fun v hv => prodi_serrin_weak_strong_uniqueness hν (hm := hm) hT.le hweak hv isProdiSerrinPair_two_top hps2,
    prodi_serrin_energy_eq hν (hm := hm) hT.le hweak isProdiSerrinPair_two_top hps2 ⟨hT.le, le_rfl⟩⟩

/-- Non-trivial nonlinear witness: the local strong solution starting from `crossModeInitHm m`
has strictly nonzero initial convective nonlinearity `B(u₀, u₀) ≠ 0`, satisfies
`HasProdiSerrinNorm p q T` for every Prodi–Serrin pair `(p, q)` on `[0, T]` with
`T = strongLifespan m ‖crossModeInitHm m‖ > 0`, and therefore instantiates
`prodi_serrin_continuation`. -/
theorem exists_prodi_serrin_crossMode {ν : ℝ} (hν : 0 < ν) {m : ℕ} (hm : 3 ≤ m) :
    let T : ℝ := strongLifespan m ‖crossModeInitHm m‖
    let h0m : (0 : ℝ) ≤ m := by positivity
    ∃ u : ℝ → PeriodicSobolevVec 3 m,
      0 < T ∧
      IsStrongSolution ν (crossModeInitHm m) hm T u ∧
      lerayConvHm m hm (u 0) (u 0) ≠ 0 ∧
      (∀ (p : ℝ) (q : ℝ≥0∞), IsProdiSerrinPair p q →
        HasProdiSerrinNorm p q T (fun t => inclusionVec h0m (u t))) ∧
      (∃ (δ : ℝ) (w : ℝ → PeriodicSobolevVec 3 m),
        0 < δ ∧ IsStrongSolution ν (crossModeInitHm m) hm (T + δ) w ∧ ∀ t ∈ Ico 0 T, w t = u t) := by
  intro T h0m
  have hT_pos : 0 < T := strongLifespan_pos m ‖crossModeInitHm m‖
  have hm3 : (3 : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : 3 < 2 * m)
  obtain ⟨u, hu, hne⟩ := exists_strong_solution_crossMode hν hm
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.continuousOn
  have hps : ∀ (p : ℝ) (q : ℝ≥0∞), IsProdiSerrinPair p q →
      HasProdiSerrinNorm p q T (fun t => inclusionVec h0m (u t)) := fun p q hpq => by
    have hp_pos : 0 < p := by linarith [hpq.1]
    set M : ℝ := sobolevEmbedConst 3 m * max B 0
    have hM_nn : 0 ≤ M := mul_nonneg (sobolevEmbedConst_nonneg 3 m) (le_max_right B 0)
    have hbd : ∀ t ∈ Ico (0 : ℝ) T, velELqNorm q (inclusionVec h0m (u t)) ≤ ENNReal.ofReal M :=
      fun t ht => (velELqNorm_le_linfNormVec hm3 (u t)).trans <| ENNReal.ofReal_le_ofReal <|
        (linfNormVec_le_sobolev hm3 (u t)).trans <|
          mul_le_mul_of_nonneg_left ((hB t ⟨ht.1, ht.2.le⟩).trans (le_max_left B 0))
            (sobolevEmbedConst_nonneg 3 m)
    unfold HasProdiSerrinNorm
    calc ∫⁻ t in Ico (0 : ℝ) T, (velELqNorm q (inclusionVec h0m (u t))) ^ p
        ≤ ∫⁻ _t in Ico (0 : ℝ) T, (ENNReal.ofReal M) ^ p :=
          setLIntegral_mono' measurableSet_Ico fun t ht => ENNReal.rpow_le_rpow (hbd t ht) hp_pos.le
      _ = (ENNReal.ofReal M) ^ p * ENNReal.ofReal T := by
          rw [setLIntegral_const, Real.volume_Ico, sub_zero]
      _ < ⊤ := ENNReal.mul_lt_top
          (by rw [ENNReal.ofReal_rpow_of_nonneg hM_nn hp_pos.le]; exact ENNReal.ofReal_lt_top)
          ENNReal.ofReal_lt_top
  have hu_ico : IsStrongSolutionOnIco ν (crossModeInitHm m) hm (ENNReal.ofReal T) u :=
    ⟨ENNReal.ofReal_pos.mpr hT_pos, fun t _ hlt =>
      hu.mono ((ENNReal.ofReal_lt_ofReal_iff hT_pos).mp hlt).le⟩
  exact ⟨u, hT_pos, hu, hne, hps,
    prodi_serrin_continuation hν hT_pos hu_ico isProdiSerrinPair_four_six (hps 4 6 isProdiSerrinPair_four_six)⟩

end

end TruthMines.Core.Analysis.FluidKinetic.NavierStokes

