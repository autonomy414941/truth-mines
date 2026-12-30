module

public import TruthMines.Core.Analysis.FluidKinetic.NavierStokes.Commutator
public import TruthMines.Core.Analysis.FluidKinetic.NavierStokes.LerayHopf

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 3D Periodic Sobolev/Interpolation Inequalities and Serrin Trilinear Estimates

This module develops the genuine Haar-measure `L^q(𝕋³)` theory and trilinear convective estimates
underlying the Prodi–Serrin regularity, continuation, and weak–strong uniqueness theorems for the
3D periodic incompressible Navier–Stokes equations on `𝕋³ = (ℝ/ℤ)³`:

* `velELqNorm q u`: exact Haar-measure `eLpNorm` of `x ↦ u(x) ∈ EuclideanSpace ℂ (Fin 3)` on `𝕋³`,
  bridged to `‖u‖` at `q = 2` (`velELqNorm_two`), to `linfNormVec` at `q = ⊤`
  (`velELqNorm_top_eq_linfNormVec`), lower semicontinuous on `L²(𝕋³)³`
  (`lowerSemicontinuous_velELqNorm`, `measurable_velELqNorm`), and continuous in `H^s(𝕋³)³` for
  `s > 3/2` (`continuous_velELqNorm_toReal_of_sobolev`).
* `loomis_whitney_3d`: 3D Loomis–Whitney inequality on `Ioc 0 1`³ via iterated Cauchy–Schwarz.
* `eLpNorm_six_le_sobolev_h1` and `eLpNorm_six_le_grad_of_mean_zero`: unconditional 3D periodic
  Sobolev embedding `H¹(𝕋³) ↪ L⁶(𝕋³)` (and the sharp Poincaré-gradient version for mean-zero
  functions), proved via the 1D FTC on `f⁴`, Loomis–Whitney, and Fourier-cutoff Fatou extension.
* `eLpNorm_interp_two_six`, `eLpNorm_ladyzhenskaya_four`, and `eLpNorm_Ls_grad_of_mean_zero`:
  3D periodic `L^s` (`2 ≤ s ≤ 6`) and Ladyzhenskaya `L⁴` interpolation inequalities via Hölder.
* `tsum_norm_coeff_le_agmon` and `norm_toContinuousMapCLM_le_agmon`: 3D periodic Agmon inequality
  `‖f‖_{L^∞} ≤ 20 * ‖f‖_{H¹}^{1/2} * ‖f‖_{H²}^{1/2}` via dyadic/shell lattice counting.
* `IsProdiSerrinPair` and `HasProdiSerrinNorm`: Prodi–Serrin scaling relation
  `2 / p + 3 / q = 1` (`2 ≤ p < ∞`, `3 < q ≤ ∞`, including `(2, ⊤)`, `(4, 6)`, `(8, 4)`).
* `abs_convectiveTrilinDiv_serrin_le`, `abs_convectiveTrilinDiv_serrin_self_young`,
  `abs_re_inner_lerayConvHm_negLaplacian_le`, and `abs_re_inner_lerayConvHm_negLaplacian_young`:
  Serrin trilinear convective bounds and Young-inequality dissipation absorption.
* `IsLerayHopfWeakSolution.coeff_zero_eq`: conservation of the spatial mean mode `k = 0`.

References:
* G. Prodi, *Un teorema di unicità per le equazioni di Navier–Stokes*, Ann. Mat. Pura Appl. 48
  (1959), 173–182.
* J. Serrin, *On the interior regularity of weak solutions of the Navier–Stokes equations*,
  Arch. Ration. Mech. Anal. 9 (1962), 187–195.
* O. A. Ladyzhenskaya, *Uniqueness and smoothness of generalized solutions of Navier–Stokes
  equations*, Zap. Nauchn. Sem. LOMI 5 (1967), 169–185.
* J. C. Robinson, J. L. Rodrigo, and W. Sadowski, *The Three-Dimensional Navier–Stokes Equations:
  Classical Theory*, Ch. 1, Ch. 6, and Ch. 8.
-/

@[expose] public section

namespace TruthMines.Core.Analysis.FluidKinetic.NavierStokes

noncomputable section

open Filter Topology Set MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace TruthMines.Core.Geometry.EuclideanPeriodization

/-! ## Exact Haar `L^q(𝕋³)` Norm on Velocity Fields -/

/-- Exact vector-valued `L^q(𝕋³)` quasinorm (`eLpNorm` with Haar probability measure) of
`u ∈ L²(𝕋³)³`, returning `⊤` when `u ∉ L^q(𝕋³)³`. -/
def velELqNorm (q : ℝ≥0∞) (u : PeriodicSobolevVec 3 0) : ℝ≥0∞ :=
  eLpNorm (fun x : UnitAddTorus (Fin 3) =>
    WithLp.toLp 2 fun i : Fin 3 => toL2VecEquiv 3 u i x) q volume

private theorem eLpNorm_eq_lintegral_rpow {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} {f : α → E} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ = (∫⁻ a, ‖f a‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_eLpNorm' hp0 hptop hf, eLpNorm'_eq_lintegral_enorm]

private theorem isRealVec_inclusionVec {s t : ℝ} (hst : t ≤ s)
    {u : PeriodicSobolevVec 3 s} (hu : IsRealVec u) :
    IsRealVec (inclusionVec hst u) := fun i k => by
  simpa [coeff_inclusionVec] using hu i k

private theorem coeff_cast_sobolev {a b : ℝ} (hab : a = b) (g : PeriodicSobolev 3 a)
    (k : Fin 3 → ℤ) : (hab ▸ g).coeff k = g.coeff k := by
  subst hab; rfl

private theorem coeff_mpr_sobolev {a b : ℝ} (hab : a = b)
    (h : PeriodicSobolev 3 b = PeriodicSobolev 3 a) (g : PeriodicSobolev 3 a)
    (k : Fin 3 → ℤ) : (h.mpr g).coeff k = g.coeff k := by
  subst hab; rfl

private theorem memLp_two_of_continuous {f : UnitAddTorus (Fin 3) → ℝ} (hf : Continuous f) :
    MemLp f 2 volume := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x => hC x (mem_univ x))

private theorem ofReal_abs_integral_le_lintegral {f : UnitAddTorus (Fin 3) → ℝ} :
    ENNReal.ofReal |∫ x : UnitAddTorus (Fin 3), f x| ≤
      ∫⁻ x : UnitAddTorus (Fin 3), ‖f x‖ₑ := by
  by_cases hi : Integrable f volume
  · refine (ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs).trans_eq ?_
    simpa only [Real.norm_eq_abs] using ofReal_integral_norm_eq_lintegral_enorm hi
  · rw [integral_undef hi, abs_zero, ENNReal.ofReal_zero]; exact zero_le

private theorem aestronglyMeasurable_velField (u : PeriodicSobolevVec 3 0) :
    AEStronglyMeasurable (fun x : UnitAddTorus (Fin 3) =>
      WithLp.toLp 2 fun i : Fin 3 => toL2VecEquiv 3 u i x) volume := by
  have heq : (fun x : UnitAddTorus (Fin 3) =>
        WithLp.toLp 2 fun i : Fin 3 => toL2VecEquiv 3 u i x) =
      fun x =>
        toL2VecEquiv 3 u 0 x • EuclideanSpace.single (0 : Fin 3) (1 : ℂ) +
        toL2VecEquiv 3 u 1 x • EuclideanSpace.single (1 : Fin 3) (1 : ℂ) +
        toL2VecEquiv 3 u 2 x • EuclideanSpace.single (2 : Fin 3) (1 : ℂ) := by
    funext x; apply PiLp.ext; intro i
    fin_cases i <;> simp [EuclideanSpace.single]
  rw [heq]
  exact (((Lp.aestronglyMeasurable (toL2VecEquiv 3 u 0)).smul_const _).add
    ((Lp.aestronglyMeasurable (toL2VecEquiv 3 u 1)).smul_const _)).add
    ((Lp.aestronglyMeasurable (toL2VecEquiv 3 u 2)).smul_const _)

private theorem lintegral_norm_sq_toL2 (f : PeriodicSobolev 3 0) :
    ∫⁻ x : UnitAddTorus (Fin 3), ‖PeriodicSobolev.toL2Equiv 3 f x‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (‖f‖ ^ 2) := by
  let fL : TorusL2 3 := PeriodicSobolev.toL2Equiv 3 f
  have hint : Integrable (fun x : UnitAddTorus (Fin 3) => ‖fL x‖ ^ 2) volume :=
    (Complex.reCLM.integrable_comp (L2.integrable_inner fL fL)).congr
      (ae_of_all _ fun x => by
        change (⟪fL x, fL x⟫_ℂ).re = ‖fL x‖ ^ 2
        rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow])
  have heq : ∫ x : UnitAddTorus (Fin 3), ‖fL x‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [← (PeriodicSobolev.toL2Equiv 3).norm_map f]
    have hself : (⟪fL, fL⟫_ℂ).re = ‖fL‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
    rw [← hself, L2.inner_def, ← Complex.reCLM_apply,
        ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner fL fL)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change ‖fL x‖ ^ 2 = (⟪fL x, fL x⟫_ℂ).re
    rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
  rw [← heq, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _)]
  refine lintegral_congr fun x => ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]

theorem eLpNorm_two_toL2 (f : PeriodicSobolev 3 0) :
    eLpNorm (fun x : UnitAddTorus (Fin 3) => PeriodicSobolev.toL2Equiv 3 f x) 2 volume =
      ENNReal.ofReal ‖f‖ := by
  rw [eLpNorm_eq_lintegral_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable _)]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [lintegral_norm_sq_toL2, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  congr 1
  rw [← Real.rpow_natCast ‖f‖ 2, ← Real.rpow_mul (norm_nonneg f)]
  norm_num

theorem velELqNorm_two (u : PeriodicSobolevVec 3 0) :
    velELqNorm 2 u = ENNReal.ofReal ‖u‖ := by
  unfold velELqNorm
  rw [eLpNorm_eq_lintegral_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
    (aestronglyMeasurable_velField u)]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hsq : ∀ x : UnitAddTorus (Fin 3),
      ‖WithLp.toLp 2 fun i : Fin 3 => toL2VecEquiv 3 u i x‖ₑ ^ (2 : ℝ) =
        ∑ i : Fin 3, ‖toL2VecEquiv 3 u i x‖ₑ ^ (2 : ℝ) := fun x => by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        Real.rpow_two, EuclideanSpace.norm_sq_eq,
        ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  simp_rw [hsq]
  rw [lintegral_finsetSum' _ fun i _ =>
        ((Lp.aestronglyMeasurable (toL2VecEquiv 3 u i)).enorm.pow_const (2 : ℝ))]
  have hsum : ∑ i : Fin 3, ∫⁻ x : UnitAddTorus (Fin 3), ‖toL2VecEquiv 3 u i x‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (‖u‖ ^ 2) := by
    rw [PiLp.norm_sq_eq_of_L2, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    exact Finset.sum_congr rfl fun i _ => lintegral_norm_sq_toL2 (u i)
  rw [hsum, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  congr 1
  rw [← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_mul (norm_nonneg u)]
  norm_num

theorem velELqNorm_top_eq_linfNormVec {s : ℝ} (hs : 3 < 2 * s) (u : PeriodicSobolevVec 3 s) :
    velELqNorm ⊤ (inclusionVec (by linarith : (0 : ℝ) ≤ s) u) =
      ENNReal.ofReal (linfNormVec hs u) :=
  (linfNormVec_eq_eLpNorm hs u).symm

theorem velELqNorm_mono {q₁ q₂ : ℝ≥0∞} (hq : q₁ ≤ q₂) (u : PeriodicSobolevVec 3 0) :
    velELqNorm q₁ u ≤ velELqNorm q₂ u := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq (aestronglyMeasurable_velField u)
  simpa [velELqNorm] using h

theorem velELqNorm_le_linfNormVec {q : ℝ≥0∞} {s : ℝ} (hs : 3 < 2 * s)
    (u : PeriodicSobolevVec 3 s) :
    velELqNorm q (inclusionVec (by linarith : (0 : ℝ) ≤ s) u) ≤
      ENNReal.ofReal (linfNormVec hs u) :=
  (velELqNorm_mono le_top _).trans_eq (velELqNorm_top_eq_linfNormVec hs u)

theorem velELqNorm_sub_le {q : ℝ≥0∞} (hq : 1 ≤ q) (u v : PeriodicSobolevVec 3 0) :
    velELqNorm q (u - v) ≤ velELqNorm q u + velELqNorm q v := by
  have hae : (fun x : UnitAddTorus (Fin 3) =>
        WithLp.toLp 2 fun i : Fin 3 => toL2VecEquiv 3 (u - v) i x) =ᵐ[volume]
      (fun x => WithLp.toLp 2 fun i : Fin 3 => toL2VecEquiv 3 u i x) -
      (fun x => WithLp.toLp 2 fun i : Fin 3 => toL2VecEquiv 3 v i x) := by
    have hi : ∀ i : Fin 3, ∀ᵐ x ∂volume,
        toL2VecEquiv 3 (u - v) i x = toL2VecEquiv 3 u i x - toL2VecEquiv 3 v i x := fun i => by
      rw [map_sub]; exact Lp.coeFn_sub _ _
    filter_upwards [ae_all_iff.mpr hi] with x hx
    exact PiLp.ext hx
  unfold velELqNorm
  rw [eLpNorm_congr_ae hae]
  exact eLpNorm_sub_le hq

theorem continuous_velELqNorm_toReal_of_sobolev {q : ℝ≥0∞} (hq : 1 ≤ q)
    {s : ℝ} (hs : 3 < 2 * s) :
    Continuous (fun u : PeriodicSobolevVec 3 s =>
      (velELqNorm q (inclusionVec (by linarith : (0 : ℝ) ≤ s) u)).toReal) := by
  have h0s : (0 : ℝ) ≤ s := by linarith
  have hlip : LipschitzWith (Real.toNNReal (sobolevEmbedConst 3 s))
      (fun u : PeriodicSobolevVec 3 s => (velELqNorm q (inclusionVec h0s u)).toReal) := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (sobolevEmbedConst_nonneg 3 s)]
    have hfin : ∀ w : PeriodicSobolevVec 3 s, velELqNorm q (inclusionVec h0s w) ≠ ⊤ := fun w =>
      ((velELqNorm_le_linfNormVec hs w).trans_lt ENNReal.ofReal_lt_top).ne
    have hsub : ∀ a b : PeriodicSobolevVec 3 s,
        (velELqNorm q (inclusionVec h0s a)).toReal - (velELqNorm q (inclusionVec h0s b)).toReal ≤
          sobolevEmbedConst 3 s * ‖a - b‖ := fun a b => by
      have h1 : velELqNorm q (inclusionVec h0s a) ≤
          velELqNorm q (inclusionVec h0s b) + velELqNorm q (inclusionVec h0s (a - b)) := by
        have heq : inclusionVec h0s a = inclusionVec h0s b + inclusionVec h0s (a - b) := by
          rw [← map_add, add_sub_cancel]
        rw [heq]
        have heq2 : inclusionVec h0s b + inclusionVec h0s (a - b) =
            inclusionVec h0s b - (-inclusionVec h0s (a - b)) := by simp
        rw [heq2]
        refine (velELqNorm_sub_le hq _ _).trans_eq ?_
        congr 1; unfold velELqNorm
        refine eLpNorm_congr_ae ?_ |>.trans (eLpNorm_neg _ _ _)
        have hi : ∀ i : Fin 3, ∀ᵐ x ∂volume,
            toL2VecEquiv 3 (-inclusionVec h0s (a - b)) i x =
              -toL2VecEquiv 3 (inclusionVec h0s (a - b)) i x := fun i => by
          rw [map_neg]; exact Lp.coeFn_neg _
        filter_upwards [ae_all_iff.mpr hi] with x hx
        exact PiLp.ext hx
      have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin b, hfin (a - b)⟩) h1
      rw [ENNReal.toReal_add (hfin b) (hfin (a - b))] at h2
      have h3 := (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (velELqNorm_le_linfNormVec (q := q) hs (a - b))).trans_eq
        (ENNReal.toReal_ofReal (linfNormVec_nonneg hs (a - b)))
      linarith [h2, h3, linfNormVec_le_sobolev hs (a - b)]
    rw [abs_le]
    refine ⟨?_, hsub u v⟩
    have := hsub v u
    rw [norm_sub_rev] at this
    linarith
  exact hlip.continuous

/-- Lower semicontinuity of `velELqNorm q` on `L²(𝕋³)³` for all `1 ≤ q ≤ ⊤`. -/
theorem lowerSemicontinuous_velELqNorm (q : ℝ≥0∞) :
    LowerSemicontinuous (velELqNorm q) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  refine isSeqClosed_iff_isClosed.mp fun u u₀ hu hlim => ?_
  have hL1 : ∀ i : Fin 3, Tendsto (fun n => toL2VecEquiv 3 (u n) i) atTop (𝓝 (toL2VecEquiv 3 u₀ i)) :=
    fun i => ((PiLp.continuous_apply 2 (fun _ : Fin 3 => TorusL2 3) i).comp
      (toL2VecEquiv 3).continuous).continuousAt.tendsto.comp hlim
  have hex_sub : ∀ (m : ℕ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x : UnitAddTorus (Fin 3) ∂volume,
        ∀ i : Fin 3, i.val < m →
          Tendsto (fun n => toL2VecEquiv 3 (u (φ n)) i x) atTop (𝓝 (toL2VecEquiv 3 u₀ i x)) := by
    intro m
    induction m with
    | zero => exact ⟨id, strictMono_id, ae_of_all _ fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨φ, hφ, hae_prev⟩ := ih
      by_cases hm : m < 3
      · let idx : Fin 3 := ⟨m, hm⟩
        have htend_eLp : Tendsto (fun n => eLpNorm
            ((fun x => toL2VecEquiv 3 (u (φ n)) idx x) -
              fun x => toL2VecEquiv 3 u₀ idx x) 2 volume) atTop (𝓝 0) := by
          have hcongr : ∀ n, eLpNorm
              ((fun x => toL2VecEquiv 3 (u (φ n)) idx x) -
                fun x => toL2VecEquiv 3 u₀ idx x) 2 volume =
              ENNReal.ofReal ‖u (φ n) idx - u₀ idx‖ := fun n => by
            have hae_sub : ((fun x => toL2VecEquiv 3 (u (φ n)) idx x) -
                  fun x => toL2VecEquiv 3 u₀ idx x) =ᵐ[volume]
                fun x => PeriodicSobolev.toL2Equiv 3 (u (φ n) idx - u₀ idx) x := by
              change _ =ᵐ[volume] fun x => toL2VecEquiv 3 (u (φ n) - u₀) idx x
              rw [map_sub]; exact (Lp.coeFn_sub _ _).symm
            rw [eLpNorm_congr_ae hae_sub, eLpNorm_two_toL2]
          simp_rw [hcongr]
          have h0 : Tendsto (fun n => ‖u (φ n) idx - u₀ idx‖) atTop (𝓝 0) :=
            tendsto_iff_norm_sub_tendsto_zero.mp
              (((PiLp.continuous_apply 2 (fun _ : Fin 3 => PeriodicSobolev 3 0) idx).continuousAt.tendsto.comp hlim).comp hφ.tendsto_atTop)
          simpa only [Function.comp_def, ENNReal.ofReal_zero] using
            (ENNReal.continuous_ofReal.tendsto 0).comp h0
        have htend_idx : TendstoInMeasure volume
            (fun n x => toL2VecEquiv 3 (u (φ n)) idx x) atTop
            (fun x => toL2VecEquiv 3 u₀ idx x) :=
          tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) htend_eLp
        obtain ⟨ψ, hψ, hae_idx⟩ := htend_idx.exists_seq_tendsto_ae
        refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
        filter_upwards [hae_prev, hae_idx] with x hprev hidx i hi
        by_cases hlt : i.val < m
        · exact (hprev i hlt).comp hψ.tendsto_atTop
        · have heq : i = idx := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.not_lt.mp hlt))
          subst heq; exact hidx
      · exact ⟨φ, hφ, hae_prev.mono fun x hx i hi => hx i (by omega)⟩
  obtain ⟨φ, _, hae⟩ := hex_sub 3
  let F : ℕ → UnitAddTorus (Fin 3) → EuclideanSpace ℂ (Fin 3) := fun n x =>
    WithLp.toLp 2 fun i : Fin 3 => toL2VecEquiv 3 (u (φ n)) i x
  let F₀ : UnitAddTorus (Fin 3) → EuclideanSpace ℂ (Fin 3) := fun x =>
    WithLp.toLp 2 fun i : Fin 3 => toL2VecEquiv 3 u₀ i x
  have hF_ae : ∀ᵐ x ∂volume, Tendsto (fun n => ‖F n x‖ₑ) atTop (𝓝 ‖F₀ x‖ₑ) :=
    hae.mono fun x hx =>
      ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).continuousAt.tendsto.comp
        (tendsto_pi_nhds.mpr fun i => hx i i.isLt)).enorm
  have hlim_le : velELqNorm q u₀ ≤ liminf (fun n => velELqNorm q (u (φ n))) atTop := by
    by_cases hq0 : q = 0
    · subst hq0; simp [velELqNorm, eLpNorm, aestronglyMeasurable_velField]
    · by_cases hqtop : q = ⊤
      · subst hqtop
        unfold velELqNorm
        rw [eLpNorm_exponent_top (aestronglyMeasurable_velField u₀)]
        by_contra hnot
        push Not at hnot
        set L : ℝ≥0∞ := liminf (fun n => eLpNorm (F n) ⊤ volume) atTop
        have hlt_all : ∀ k : ℕ, ∃ᶠ n in atTop, eLpNorm (F n) ⊤ volume ≤ L + (1 / (k + 1 : ℕ) : ℝ≥0∞) := by
          intro k
          have hpos : (0 : ℝ≥0∞) < (1 / (k + 1 : ℕ) : ℝ≥0∞) := by
            rw [one_div]; exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
          have hL_ne_top : L ≠ ⊤ := fun htop => not_top_lt (by rwa [htop] at hnot)
          exact frequently_lt_of_liminf_lt (by isBoundedDefault)
            (ENNReal.lt_add_right hL_ne_top hpos.ne')
            |>.mono fun _ h => h.le
        have hbd_ae : ∀ᵐ x ∂volume, ‖F₀ x‖ₑ ≤ L := by
          have hall : ∀ k : ℕ, ∀ᵐ x ∂volume, ‖F₀ x‖ₑ ≤ L + (1 / (k + 1 : ℕ) : ℝ≥0∞) := by
            intro k
            obtain ⟨ψ, hψ_mono, hψ_le⟩ := extraction_of_frequently_atTop (hlt_all k)
            have hEach : ∀ n, ∀ᵐ x ∂volume, ‖F (ψ n) x‖ₑ ≤ L + (1 / (k + 1 : ℕ) : ℝ≥0∞) := fun n => by
              have := ae_le_eLpNormEssSup (f := F (ψ n)) (μ := volume)
              rw [← eLpNorm_exponent_top (aestronglyMeasurable_velField (u (φ (ψ n))))] at this
              exact this.mono fun x hx => hx.trans (hψ_le n)
            filter_upwards [hF_ae, ae_all_iff.mpr hEach] with x hx hle
            exact le_of_tendsto (hx.comp hψ_mono.tendsto_atTop)
              (Eventually.of_forall hle)
          filter_upwards [ae_all_iff.mpr hall] with x hx
          have hinv : Tendsto (fun k : ℕ => (1 / (k + 1 : ℕ) : ℝ≥0∞)) atTop (𝓝 0) := by
            have hrew : (fun k : ℕ => (1 / (k + 1 : ℕ) : ℝ≥0∞)) =
                fun k : ℕ => ENNReal.ofReal (((k + 1 : ℕ) : ℝ)⁻¹) := funext fun k => by
              rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
            rw [hrew]
            have hreal : Tendsto (fun k : ℕ => (((k + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
            simpa only [Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hreal
          have hzero : Tendsto (fun k : ℕ => L + (1 / (k + 1 : ℕ) : ℝ≥0∞)) atTop (𝓝 (L + 0)) :=
            tendsto_const_nhds.add hinv
          rw [add_zero] at hzero
          exact ge_of_tendsto hzero (Eventually.of_forall hx)
        exact not_le_of_gt hnot (eLpNormEssSup_le_of_ae_enorm_bound hbd_ae)
      · unfold velELqNorm
        rw [eLpNorm_eq_lintegral_rpow hq0 hqtop (aestronglyMeasurable_velField u₀)]
        have hfatou : ∫⁻ x, ‖F₀ x‖ₑ ^ q.toReal ≤
            liminf (fun n => ∫⁻ x, ‖F n x‖ₑ ^ q.toReal) atTop := by
          calc ∫⁻ x, ‖F₀ x‖ₑ ^ q.toReal
              = ∫⁻ x, liminf (fun n => ‖F n x‖ₑ ^ q.toReal) atTop :=
                lintegral_congr_ae (hF_ae.mono fun x hx =>
                  ((ENNReal.continuous_rpow_const.continuousAt.tendsto.comp hx).liminf_eq).symm)
            _ ≤ liminf (fun n => ∫⁻ x, ‖F n x‖ₑ ^ q.toReal) atTop :=
                lintegral_liminf_le' fun n =>
                  (aestronglyMeasurable_velField (u (φ n))).enorm.pow_const q.toReal
        calc (∫⁻ x, ‖F₀ x‖ₑ ^ q.toReal) ^ (1 / q.toReal)
            ≤ (liminf (fun n => ∫⁻ x, ‖F n x‖ₑ ^ q.toReal) atTop) ^ (1 / q.toReal) :=
              ENNReal.rpow_le_rpow hfatou (by positivity)
          _ = liminf (fun n => (∫⁻ x, ‖F n x‖ₑ ^ q.toReal) ^ (1 / q.toReal)) atTop := by
              have hmono : Monotone fun x : ℝ≥0∞ => x ^ (1 / q.toReal) := fun _ _ h =>
                ENNReal.rpow_le_rpow h (by positivity)
              have hcont : Continuous fun x : ℝ≥0∞ => x ^ (1 / q.toReal) :=
                ENNReal.continuous_rpow_const
              exact hmono.map_liminf_of_continuousAt
                (fun n => ∫⁻ x, ‖F n x‖ₑ ^ q.toReal) hcont.continuousAt
          _ = liminf (fun n => eLpNorm (F n) q volume) atTop := by
              congr 1; funext n
              exact (eLpNorm_eq_lintegral_rpow hq0 hqtop (aestronglyMeasurable_velField (u (φ n)))).symm
  refine hlim_le.trans ?_
  exact liminf_le_of_le (by isBoundedDefault) fun b hb => by
    obtain ⟨n, hn⟩ := hb.exists
    exact hn.trans (hu (φ n))

theorem measurable_velELqNorm [MeasurableSpace (PeriodicSobolevVec 3 0)]
    [OpensMeasurableSpace (PeriodicSobolevVec 3 0)] (q : ℝ≥0∞) : Measurable (velELqNorm q) :=
  (lowerSemicontinuous_velELqNorm q).measurable

/-! ## 3D Loomis–Whitney Inequality and Periodic Sobolev Embedding `H¹(𝕋³) ↪ L⁶(𝕋³)` -/

/-- Three-dimensional Loomis–Whitney inequality on `(0, 1]³` in `ℝ≥0∞`:
`∫∫∫ √(a₀(x₁, x₂) a₁(x₀, x₂) a₂(x₀, x₁)) ≤ √(∬ a₀) √(∬ a₁) √(∬ a₂)`. -/
theorem loomis_whitney_3d
    {a₀ a₁ a₂ : ℝ → ℝ → ℝ≥0∞}
    (ha₀ : Measurable (Function.uncurry a₀))
    (ha₁ : Measurable (Function.uncurry a₁))
    (ha₂ : Measurable (Function.uncurry a₂)) :
    let μ := volume.restrict (Ioc (0 : ℝ) 1)
    ∫⁻ x₀, ∫⁻ x₁, ∫⁻ x₂, (a₀ x₁ x₂ * a₁ x₀ x₂ * a₂ x₀ x₁) ^ (1 / 2 : ℝ) ∂μ ∂μ ∂μ ≤
      (∫⁻ x₁, ∫⁻ x₂, a₀ x₁ x₂ ∂μ ∂μ) ^ (1 / 2 : ℝ) *
      (∫⁻ x₀, ∫⁻ x₂, a₁ x₀ x₂ ∂μ ∂μ) ^ (1 / 2 : ℝ) *
      (∫⁻ x₀, ∫⁻ x₁, a₂ x₀ x₁ ∂μ ∂μ) ^ (1 / 2 : ℝ) := by
  intro μ
  have _hσ : SigmaFinite μ := ⟨⟨⟨fun _ => univ, fun _ => trivial,
    fun _ => by simp [μ, Real.volume_Ioc], iUnion_const univ⟩⟩⟩
  have hcs : ∀ (f g : ℝ → ℝ≥0∞), AEMeasurable f μ → AEMeasurable g μ →
      ∫⁻ t, f t ^ (1 / 2 : ℝ) * g t ^ (1 / 2 : ℝ) ∂μ ≤
        (∫⁻ t, f t ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ t, g t ∂μ) ^ (1 / 2 : ℝ) := fun f g hf hg => by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      (hf.pow_const (1 / 2 : ℝ)) (hg.pow_const (1 / 2 : ℝ))
    have hpow : ∀ h : ℝ → ℝ≥0∞, (fun t => (h t ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) = h := fun h => by
      funext t; rw [← ENNReal.rpow_mul]; norm_num
    change ∫⁻ a, f a ^ (1 / 2 : ℝ) * g a ^ (1 / 2 : ℝ) ∂μ ≤
      (∫⁻ a, (f a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
      (∫⁻ a, (g a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) at h
    simpa only [hpow] using h
  -- Rewrite integrand with `x₀` innermost so `a₀(x₁, x₂)` factors out first.
  have hmeas_c : Measurable fun p : (ℝ × ℝ) × ℝ =>
      (a₀ p.1.2 p.2 * a₁ p.1.1 p.2 * a₂ p.1.1 p.1.2) ^ (1 / 2 : ℝ) :=
    (((ha₀.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
      (ha₁.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
      (ha₂.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst)))).pow_const _
  have hmeas_all : Measurable fun p : ℝ × ℝ × ℝ =>
      (a₀ p.2.1 p.2.2 * a₁ p.1 p.2.2 * a₂ p.1 p.2.1) ^ (1 / 2 : ℝ) :=
    (((ha₀.comp (measurable_fst.comp measurable_snd |>.prodMk (measurable_snd.comp measurable_snd))).mul
      (ha₁.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).mul
      (ha₂.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).pow_const _
  have hswap1 : ∫⁻ x₀, ∫⁻ x₁, ∫⁻ x₂, (a₀ x₁ x₂ * a₁ x₀ x₂ * a₂ x₀ x₁) ^ (1 / 2 : ℝ) ∂μ ∂μ ∂μ =
      ∫⁻ x₁, ∫⁻ x₂, ∫⁻ x₀, (a₀ x₁ x₂ * a₁ x₀ x₂ * a₂ x₀ x₁) ^ (1 / 2 : ℝ) ∂μ ∂μ ∂μ := by
    calc ∫⁻ x₀, ∫⁻ x₁, ∫⁻ x₂, (a₀ x₁ x₂ * a₁ x₀ x₂ * a₂ x₀ x₁) ^ (1 / 2 : ℝ) ∂μ ∂μ ∂μ
        = ∫⁻ x₁, ∫⁻ x₀, ∫⁻ x₂, (a₀ x₁ x₂ * a₁ x₀ x₂ * a₂ x₀ x₁) ^ (1 / 2 : ℝ) ∂μ ∂μ ∂μ :=
          lintegral_lintegral_swap (f := fun x₀ x₁ => ∫⁻ x₂, (a₀ x₁ x₂ * a₁ x₀ x₂ * a₂ x₀ x₁) ^ (1 / 2 : ℝ) ∂μ)
            (hmeas_c.lintegral_prod_right').aemeasurable
      _ = ∫⁻ x₁, ∫⁻ x₂, ∫⁻ x₀, (a₀ x₁ x₂ * a₁ x₀ x₂ * a₂ x₀ x₁) ^ (1 / 2 : ℝ) ∂μ ∂μ ∂μ :=
          lintegral_congr fun x₁ =>
            lintegral_lintegral_swap (f := fun x₀ x₂ => (a₀ x₁ x₂ * a₁ x₀ x₂ * a₂ x₀ x₁) ^ (1 / 2 : ℝ))
              (hmeas_all.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aemeasurable
  rw [hswap1]
  -- Step 1: Cauchy–Schwarz in `x₀`.
  have hstep1 : ∀ x₁ x₂ : ℝ,
      ∫⁻ x₀, (a₀ x₁ x₂ * a₁ x₀ x₂ * a₂ x₀ x₁) ^ (1 / 2 : ℝ) ∂μ ≤
        a₀ x₁ x₂ ^ (1 / 2 : ℝ) *
          (∫⁻ x₀, a₁ x₀ x₂ ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ x₀, a₂ x₀ x₁ ∂μ) ^ (1 / 2 : ℝ) := fun x₁ x₂ => by
    have hsplit : ∀ x₀ : ℝ,
        (a₀ x₁ x₂ * a₁ x₀ x₂ * a₂ x₀ x₁) ^ (1 / 2 : ℝ) =
          a₀ x₁ x₂ ^ (1 / 2 : ℝ) * (a₁ x₀ x₂ ^ (1 / 2 : ℝ) * a₂ x₀ x₁ ^ (1 / 2 : ℝ)) := fun x₀ => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_assoc]
    simp_rw [hsplit]
    have hm12 : AEMeasurable (fun x₀ : ℝ => a₁ x₀ x₂ ^ (1 / 2 : ℝ) * a₂ x₀ x₁ ^ (1 / 2 : ℝ)) μ :=
      (((ha₁.comp (measurable_id.prodMk measurable_const)).pow_const _).mul
        ((ha₂.comp (measurable_id.prodMk measurable_const)).pow_const _)).aemeasurable
    rw [lintegral_const_mul'' (a₀ x₁ x₂ ^ (1 / 2 : ℝ)) hm12]
    calc a₀ x₁ x₂ ^ (1 / 2 : ℝ) * ∫⁻ x₀, a₁ x₀ x₂ ^ (1 / 2 : ℝ) * a₂ x₀ x₁ ^ (1 / 2 : ℝ) ∂μ
        ≤ a₀ x₁ x₂ ^ (1 / 2 : ℝ) *
            ((∫⁻ x₀, a₁ x₀ x₂ ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x₀, a₂ x₀ x₁ ∂μ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_right (hcs _ _
            (ha₁.comp (measurable_id.prodMk measurable_const)).aemeasurable
            (ha₂.comp (measurable_id.prodMk measurable_const)).aemeasurable) _
      _ = _ := by ring
  -- Step 2: Cauchy–Schwarz in `x₁`.
  have hstep2 : ∀ x₂ : ℝ,
      ∫⁻ x₁, a₀ x₁ x₂ ^ (1 / 2 : ℝ) *
          (∫⁻ x₀, a₁ x₀ x₂ ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ x₀, a₂ x₀ x₁ ∂μ) ^ (1 / 2 : ℝ) ∂μ ≤
        (∫⁻ x₀, a₁ x₀ x₂ ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ x₁, a₀ x₁ x₂ ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ x₀, ∫⁻ x₁, a₂ x₀ x₁ ∂μ ∂μ) ^ (1 / 2 : ℝ) := fun x₂ => by
    have hreord : ∀ x₁ : ℝ,
        a₀ x₁ x₂ ^ (1 / 2 : ℝ) * (∫⁻ x₀, a₁ x₀ x₂ ∂μ) ^ (1 / 2 : ℝ) *
            (∫⁻ x₀, a₂ x₀ x₁ ∂μ) ^ (1 / 2 : ℝ) =
          (∫⁻ x₀, a₁ x₀ x₂ ∂μ) ^ (1 / 2 : ℝ) *
            (a₀ x₁ x₂ ^ (1 / 2 : ℝ) * (∫⁻ x₀, a₂ x₀ x₁ ∂μ) ^ (1 / 2 : ℝ)) := fun x₁ => by ring
    simp_rw [hreord]
    rw [lintegral_const_mul'' _ (by fun_prop)]
    have h1 := hcs (fun x₁ => a₀ x₁ x₂) (fun x₁ => ∫⁻ x₀, a₂ x₀ x₁ ∂μ)
      (ha₀.comp (measurable_id.prodMk measurable_const)).aemeasurable
      (ha₂.lintegral_prod_left').aemeasurable
    have hsw : ∫⁻ x₁, ∫⁻ x₀, a₂ x₀ x₁ ∂μ ∂μ = ∫⁻ x₀, ∫⁻ x₁, a₂ x₀ x₁ ∂μ ∂μ :=
      lintegral_lintegral_swap (f := fun x₁ x₀ => a₂ x₀ x₁)
        (ha₂.comp (measurable_snd.prodMk measurable_fst)).aemeasurable
    rw [hsw] at h1
    exact (mul_le_mul_right h1 _).trans_eq (by ring)
  -- Step 3: Cauchy–Schwarz in `x₂`.
  have hstep3 : ∫⁻ x₂, (∫⁻ x₀, a₁ x₀ x₂ ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x₁, a₀ x₁ x₂ ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x₀, ∫⁻ x₁, a₂ x₀ x₁ ∂μ ∂μ) ^ (1 / 2 : ℝ) ∂μ ≤
      (∫⁻ x₁, ∫⁻ x₂, a₀ x₁ x₂ ∂μ ∂μ) ^ (1 / 2 : ℝ) *
      (∫⁻ x₀, ∫⁻ x₂, a₁ x₀ x₂ ∂μ ∂μ) ^ (1 / 2 : ℝ) *
      (∫⁻ x₀, ∫⁻ x₁, a₂ x₀ x₁ ∂μ ∂μ) ^ (1 / 2 : ℝ) := by
    have hreord : ∀ x₂ : ℝ,
        (∫⁻ x₀, a₁ x₀ x₂ ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x₁, a₀ x₁ x₂ ∂μ) ^ (1 / 2 : ℝ) *
            (∫⁻ x₀, ∫⁻ x₁, a₂ x₀ x₁ ∂μ ∂μ) ^ (1 / 2 : ℝ) =
          (∫⁻ x₀, ∫⁻ x₁, a₂ x₀ x₁ ∂μ ∂μ) ^ (1 / 2 : ℝ) *
            ((∫⁻ x₁, a₀ x₁ x₂ ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x₀, a₁ x₀ x₂ ∂μ) ^ (1 / 2 : ℝ)) := fun _ => by ring
    simp_rw [hreord]
    rw [lintegral_const_mul'' _ (by fun_prop)]
    have h1 := hcs (fun x₂ => ∫⁻ x₁, a₀ x₁ x₂ ∂μ) (fun x₂ => ∫⁻ x₀, a₁ x₀ x₂ ∂μ)
      (ha₀.lintegral_prod_left').aemeasurable
      (ha₁.lintegral_prod_left').aemeasurable
    have hsw0 : ∫⁻ x₂, ∫⁻ x₁, a₀ x₁ x₂ ∂μ ∂μ = ∫⁻ x₁, ∫⁻ x₂, a₀ x₁ x₂ ∂μ ∂μ :=
      lintegral_lintegral_swap (f := fun x₂ x₁ => a₀ x₁ x₂)
        (ha₀.comp (measurable_snd.prodMk measurable_fst)).aemeasurable
    have hsw1 : ∫⁻ x₂, ∫⁻ x₀, a₁ x₀ x₂ ∂μ ∂μ = ∫⁻ x₀, ∫⁻ x₂, a₁ x₀ x₂ ∂μ ∂μ :=
      lintegral_lintegral_swap (f := fun x₂ x₀ => a₁ x₀ x₂)
        (ha₁.comp (measurable_snd.prodMk measurable_fst)).aemeasurable
    rw [hsw0, hsw1] at h1
    exact (mul_le_mul_right h1 _).trans_eq (by ring)
  calc ∫⁻ x₁, ∫⁻ x₂, ∫⁻ x₀, (a₀ x₁ x₂ * a₁ x₀ x₂ * a₂ x₀ x₁) ^ (1 / 2 : ℝ) ∂μ ∂μ ∂μ
      ≤ ∫⁻ x₁, ∫⁻ x₂, a₀ x₁ x₂ ^ (1 / 2 : ℝ) * (∫⁻ x₀, a₁ x₀ x₂ ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ x₀, a₂ x₀ x₁ ∂μ) ^ (1 / 2 : ℝ) ∂μ ∂μ :=
        lintegral_mono fun x₁ => lintegral_mono fun x₂ => hstep1 x₁ x₂
    _ = ∫⁻ x₂, ∫⁻ x₁, a₀ x₁ x₂ ^ (1 / 2 : ℝ) * (∫⁻ x₀, a₁ x₀ x₂ ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ x₀, a₂ x₀ x₁ ∂μ) ^ (1 / 2 : ℝ) ∂μ ∂μ :=
        lintegral_lintegral_swap (by fun_prop)
    _ ≤ ∫⁻ x₂, (∫⁻ x₀, a₁ x₀ x₂ ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x₁, a₀ x₁ x₂ ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ x₀, ∫⁻ x₁, a₂ x₀ x₁ ∂μ ∂μ) ^ (1 / 2 : ℝ) ∂μ :=
        lintegral_mono hstep2
    _ ≤ _ := hstep3

/-- Explicit constant `1 / (2π) + 4` for the 3D periodic Sobolev inequality
`‖f‖_{L⁶(𝕋³)} ≤ ((2π)⁻¹ + 4) ‖∇ f‖_{L²(𝕋³)}` on mean-zero `f ∈ H¹(𝕋³)`. -/
def sobolevL6GradConst : ℝ := (2 * Real.pi)⁻¹ + 4

theorem sobolevL6GradConst_pos : 0 < sobolevL6GradConst := by
  unfold sobolevL6GradConst; positivity

/-- 1D periodic FTC bound for a `C¹` 1-periodic real function `g`:
`g(x)^4 ≤ ∫_{Ioc 0 1} g(y)^4 dy + 4 ∫_{Ioc 0 1} |g(t)|^3 |g'(t)| dt` for all `x ∈ (0, 1]`. -/
private theorem pow_four_le_integral_periodic {g g' : ℝ → ℝ}
    (hd : ∀ t : ℝ, HasDerivAt g (g' t) t) (hg'_cont : Continuous g')
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    g x ^ 4 ≤ (∫ y in Ioc (0 : ℝ) 1, g y ^ 4) +
      4 * ∫ t in Ioc (0 : ℝ) 1, |g t| ^ 3 * |g' t| := by
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hpt : ∀ y ∈ Ioc (0 : ℝ) 1,
      g x ^ 4 ≤ g y ^ 4 + 4 * ∫ t in Ioc (0 : ℝ) 1, |g t| ^ 3 * |g' t| := fun y hy => by
    have hd4 : ∀ t : ℝ, HasDerivAt (fun s => g s ^ 4) (4 * g t ^ 3 * g' t) t := fun t => by
      have h := (hd t).pow 4
      exact h.congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hd4 t)
      ((continuous_const.mul (hg_cont.pow 3) |>.mul hg'_cont).intervalIntegrable y x)
    have hle : g x ^ 4 - g y ^ 4 ≤ 4 * ∫ t in Ioc (0 : ℝ) 1, |g t| ^ 3 * |g' t| := by
      rw [← hftc]
      rcases le_total y x with hyx | hxy
      · rw [intervalIntegral.integral_of_le hyx]
        calc ∫ t in Ioc y x, 4 * g t ^ 3 * g' t
            ≤ ∫ t in Ioc y x, 4 * |g t| ^ 3 * |g' t| :=
              setIntegral_mono_on
                ((continuous_const.mul (hg_cont.pow 3) |>.mul hg'_cont).integrableOn_Ioc)
                ((continuous_const.mul (hg_cont.abs.pow 3) |>.mul hg'_cont.abs).integrableOn_Ioc)
                measurableSet_Ioc fun t _ => by
                  calc 4 * g t ^ 3 * g' t ≤ |4 * g t ^ 3 * g' t| := le_abs_self _
                    _ = 4 * |g t| ^ 3 * |g' t| := by simp [abs_mul, abs_pow]
          _ ≤ ∫ t in Ioc (0 : ℝ) 1, 4 * |g t| ^ 3 * |g' t| :=
              setIntegral_mono_set
                ((continuous_const.mul (hg_cont.abs.pow 3) |>.mul hg'_cont.abs).integrableOn_Ioc)
                (ae_of_all _ fun _ => by positivity)
                (Eventually.of_forall fun t ht => ⟨hy.1.trans ht.1, ht.2.trans hx.2⟩)
          _ = 4 * ∫ t in Ioc (0 : ℝ) 1, |g t| ^ 3 * |g' t| := by
              simp_rw [mul_assoc]; exact MeasureTheory.integral_const_mul 4 _
      · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hxy]
        calc -(∫ t in Ioc x y, 4 * g t ^ 3 * g' t)
            ≤ ∫ t in Ioc x y, |4 * g t ^ 3 * g' t| :=
              (neg_le_abs _).trans abs_integral_le_integral_abs
          _ = ∫ t in Ioc x y, 4 * |g t| ^ 3 * |g' t| :=
              setIntegral_congr_fun measurableSet_Ioc fun t _ => by simp [abs_mul, abs_pow]
          _ ≤ ∫ t in Ioc (0 : ℝ) 1, 4 * |g t| ^ 3 * |g' t| :=
              setIntegral_mono_set
                ((continuous_const.mul (hg_cont.abs.pow 3) |>.mul hg'_cont.abs).integrableOn_Ioc)
                (ae_of_all _ fun _ => by positivity)
                (Eventually.of_forall fun t ht => ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩)
          _ = 4 * ∫ t in Ioc (0 : ℝ) 1, |g t| ^ 3 * |g' t| := by
              simp_rw [mul_assoc]; exact MeasureTheory.integral_const_mul 4 _
    linarith
  have hconst : IntegrableOn (fun _ : ℝ => 4 * ∫ t in Ioc (0 : ℝ) 1, |g t| ^ 3 * |g' t|)
      (Ioc (0 : ℝ) 1) volume :=
    integrableOn_const (by simp)
  have hg4_int : IntegrableOn (fun y : ℝ => g y ^ 4) (Ioc (0 : ℝ) 1) volume :=
    (hg_cont.pow 4).integrableOn_Ioc
  have h1 := setIntegral_mono_on (integrableOn_const (μ := volume) (by simp))
    (hg4_int.add hconst) measurableSet_Ioc hpt
  rw [setIntegral_const] at h1
  simp_rw [Pi.add_apply] at h1
  rw [MeasureTheory.integral_add hg4_int hconst, setIntegral_const] at h1
  simpa [Measure.real, Real.volume_Ioc, smul_eq_mul] using h1

/-- 3D periodic `H¹ ↪ L⁶` Sobolev inequality for real-valued smooth `f ∈ H³(𝕋³)`. -/
private theorem eLpNorm_six_le_sobolev_h1_of_real_h3 {f : PeriodicSobolev 3 3}
    (hf_real : PeriodicSobolev.IsRealValued f) :
    let h03 : (0 : ℝ) ≤ 3 := by norm_num
    let h13 : (1 : ℝ) ≤ 3 := by norm_num
    let f0 : PeriodicSobolev 3 0 := PeriodicSobolev.inclusionCLM h03 f
    let f1 : PeriodicSobolev 3 1 := PeriodicSobolev.inclusionCLM h13 f
    eLpNorm (fun x : UnitAddTorus (Fin 3) => PeriodicSobolev.toL2Equiv 3 f0 x) 6 volume ≤
      ENNReal.ofReal (‖f0‖ + 4 * Real.sqrt (∑ j : Fin 3, ‖partialDerivH1 j f1‖ ^ 2)) := by
  intro h03 h13 f0 f1
  have hs3 : (3 : ℝ) < 2 * 3 := by norm_num
  have hs2 : (3 : ℝ) < 2 * 2 := by norm_num
  let fC : C(UnitAddTorus (Fin 3), ℂ) := toContinuousMapCLM hs3 f
  let df : Fin 3 → PeriodicSobolev 3 2 := fun j => partialDerivH3 j f
  let g : UnitAddTorus (Fin 3) → ℝ := fun x => (fC x).re
  let dg : Fin 3 → UnitAddTorus (Fin 3) → ℝ := fun j x => (toContinuousMapCLM hs2 (df j) x).re
  have hg_cont : Continuous g := Complex.continuous_re.comp fC.continuous
  have hdg_cont : ∀ j : Fin 3, Continuous (dg j) := fun j =>
    Complex.continuous_re.comp (toContinuousMapCLM hs2 (df j)).continuous
  have hf_ae_real : ∀ᵐ x ∂volume, (PeriodicSobolev.toL2Equiv 3 f0 x).im = 0 := by
    have h := (PeriodicSobolev.isRealValued_iff_toL2_ae_real h03 f).mp hf_real
    exact h
  have hf_ae_eq : ∀ᵐ x ∂volume, PeriodicSobolev.toL2Equiv 3 f0 x = (g x : ℂ) := by
    have h1 := ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ) fC
    rw [toLp_toContinuousMapCLM hs3 f] at h1
    have h2 : PeriodicSobolev.toL2CLM h03 f = PeriodicSobolev.toL2Equiv 3 f0 := rfl
    rw [h2] at h1
    filter_upwards [hf_ae_real, h1] with x him hval
    exact Complex.ext (by rw [hval]; rfl) him
  have hdg_eq_norm : ∀ j : Fin 3,
      (∫ x : UnitAddTorus (Fin 3), dg j x ^ 2) = ‖partialDerivH1 j f1‖ ^ 2 := fun j => by
    have hd_real : PeriodicSobolev.IsRealValued (df j) := fun k => by
      simp [df, coeff_partialDerivH3, torusFreq_neg, hf_real k]
      left; left; exact (map_ofNat (starRingEnd ℂ) 2).symm
    have hd_inc : PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2) (df j) =
        partialDerivH1 j f1 := by
      apply PeriodicSobolev.ext_coeff; intro k
      simp [df, f1, coeff_partialDerivH3, coeff_partialDerivH1]
    have h1 := ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ) (toContinuousMapCLM hs2 (df j))
    rw [toLp_toContinuousMapCLM hs2 (df j)] at h1
    have h2 := (PeriodicSobolev.isRealValued_iff_toL2_ae_real (by norm_num : (0 : ℝ) ≤ 2) (df j)).mp hd_real
    have h3 : PeriodicSobolev.toL2CLM (by norm_num : (0 : ℝ) ≤ 2) (df j) =
        PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j f1) := by
      simp [PeriodicSobolev.toL2CLM, hd_inc]
    rw [h3] at h1 h2
    have hL2 := lintegral_norm_sq_toL2 (partialDerivH1 j f1)
    have hcongr : ∫⁻ x : UnitAddTorus (Fin 3), ‖PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j f1) x‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (∫ x : UnitAddTorus (Fin 3), dg j x ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal (f := fun x => dg j x ^ 2)
        (((hdg_cont j).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (ae_of_all _ fun _ => sq_nonneg _)]
      refine lintegral_congr_ae ?_
      filter_upwards [h1, h2] with x hx him
      rw [hx, show toContinuousMapCLM hs2 (df j) x = (dg j x : ℂ) from Complex.ext rfl (by rw [← hx]; exact him),
          ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, sq_abs]
    rw [hcongr] at hL2
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).mp hL2
  have hg_L2 : ∫ x : UnitAddTorus (Fin 3), g x ^ 2 = ‖f0‖ ^ 2 := by
    have hL2 := lintegral_norm_sq_toL2 f0
    have hcongr : ∫⁻ x : UnitAddTorus (Fin 3), ‖PeriodicSobolev.toL2Equiv 3 f0 x‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (∫ x : UnitAddTorus (Fin 3), g x ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal (f := fun x => g x ^ 2)
        ((hg_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (ae_of_all _ fun _ => sq_nonneg _)]
      refine lintegral_congr_ae (hf_ae_eq.mono fun x hx => ?_)
      dsimp only
      rw [hx, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, sq_abs]
    rw [hcongr] at hL2
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).mp hL2
  -- Pointwise 1D periodic FTC along each coordinate direction.
  let mkT : ℝ → ℝ → ℝ → UnitAddTorus (Fin 3) := fun x₀ x₁ x₂ i => (![x₀, x₁, x₂] i : UnitAddCircle)
  have hmkT_cont : Continuous fun p : ℝ × ℝ × ℝ => mkT p.1 p.2.1 p.2.2 :=
    continuous_pi fun i => continuous_quotient_mk'.comp (by
      fin_cases i
      · exact continuous_fst
      · exact continuous_fst.comp continuous_snd
      · exact continuous_snd.comp continuous_snd)
  have hd_coord : ∀ (j : Fin 3) (x₀ x₁ x₂ t : ℝ),
      HasDerivAt (fun s => match j with
          | 0 => g (mkT s x₁ x₂) | 1 => g (mkT x₀ s x₂) | 2 => g (mkT x₀ x₁ s))
        (match j with
          | 0 => dg 0 (mkT t x₁ x₂) | 1 => dg 1 (mkT x₀ t x₂) | 2 => dg 2 (mkT x₀ x₁ t)) t := by
    intro j x₀ x₁ x₂ t
    let xvec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (match j with
      | 0 => ![t, x₁, x₂] | 1 => ![x₀, t, x₂] | 2 => ![x₀, x₁, t])
    have hd0 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_liftReal hs3 (by norm_num : (3 : ℝ) + 2 < 2 * 3) j f xvec)
    have hshift : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
    have hd1 : HasDerivAt (fun s : ℝ => (liftReal hs3 f (xvec + (s - t) • EuclideanSpace.single j 1)).re)
        ((liftReal (by norm_num : (3 : ℝ) < 2 * (3 - 1))
          (partialDerivCLM j (3 - 1) (by simpa only [show (3 : ℝ) - 1 + 1 = 3 by norm_num] using f)) xvec).re) t := by
      simpa only [mul_one, Function.comp_def, Complex.reCLM_apply] using HasDerivAt.comp_of_eq t hd0 hshift (sub_self t).symm
    have hlhs : (fun s : ℝ => (liftReal hs3 f (xvec + (s - t) • EuclideanSpace.single j 1)).re) =
        fun s => match j with
          | 0 => g (mkT s x₁ x₂) | 1 => g (mkT x₀ s x₂) | 2 => g (mkT x₀ x₁ s) := by
      funext s; unfold liftReal g
      have hproj : TruthMines.Core.Geometry.EuclideanPeriodization.torusProj (xvec + (s - t) • EuclideanSpace.single j 1) =
          match j with | 0 => mkT s x₁ x₂ | 1 => mkT x₀ s x₂ | 2 => mkT x₀ x₁ s := by
        funext i; rw [TruthMines.Core.Geometry.EuclideanPeriodization.torusProj_apply]
        fin_cases j <;> fin_cases i <;> simp [xvec, mkT, EuclideanSpace.single]
      rw [hproj]; fin_cases j <;> rfl
    have hrhs : (liftReal (by norm_num : (3 : ℝ) < 2 * (3 - 1))
          (partialDerivCLM j (3 - 1) (by simpa only [show (3 : ℝ) - 1 + 1 = 3 by norm_num] using f)) xvec).re =
        match j with
          | 0 => dg 0 (mkT t x₁ x₂) | 1 => dg 1 (mkT x₀ t x₂) | 2 => dg 2 (mkT x₀ x₁ t) := by
      unfold liftReal dg
      have hproj : TruthMines.Core.Geometry.EuclideanPeriodization.torusProj xvec = match j with
          | 0 => mkT t x₁ x₂ | 1 => mkT x₀ t x₂ | 2 => mkT x₀ x₁ t := by
        ext i; rw [TruthMines.Core.Geometry.EuclideanPeriodization.torusProj_apply]; fin_cases j <;> fin_cases i <;> simp [xvec, mkT]
      have heq_c : toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * (3 - 1))
            (partialDerivCLM j (3 - 1) (by simpa only [show (3 : ℝ) - 1 + 1 = 3 by norm_num] using f))
            (TruthMines.Core.Geometry.EuclideanPeriodization.torusProj xvec) =
          toContinuousMapCLM hs2 (df j) (TruthMines.Core.Geometry.EuclideanPeriodization.torusProj xvec) := by
        rw [← (hasSum_toContinuousMapCLM_apply _ _ _).tsum_eq,
            ← (hasSum_toContinuousMapCLM_apply _ _ _).tsum_eq]
        refine tsum_congr fun k => ?_
        simp only [df, coeff_partialDerivH3, coeff_partialDerivCLM]
        rw [coeff_mpr_sobolev (by norm_num)]
      rw [heq_c, hproj]; fin_cases j <;> rfl
    rwa [hlhs, hrhs] at hd1
  -- Define the three Loomis–Whitney projection functions.
  let a₀ : ℝ → ℝ → ℝ≥0∞ := fun x₁ x₂ =>
    ENNReal.ofReal (∫ y in Ioc (0 : ℝ) 1, g (mkT y x₁ x₂) ^ 4 +
      4 * |g (mkT y x₁ x₂)| ^ 3 * |dg 0 (mkT y x₁ x₂)|)
  let a₁ : ℝ → ℝ → ℝ≥0∞ := fun x₀ x₂ =>
    ENNReal.ofReal (∫ y in Ioc (0 : ℝ) 1, g (mkT x₀ y x₂) ^ 4 +
      4 * |g (mkT x₀ y x₂)| ^ 3 * |dg 1 (mkT x₀ y x₂)|)
  let a₂ : ℝ → ℝ → ℝ≥0∞ := fun x₀ x₁ =>
    ENNReal.ofReal (∫ y in Ioc (0 : ℝ) 1, g (mkT x₀ x₁ y) ^ 4 +
      4 * |g (mkT x₀ x₁ y)| ^ 3 * |dg 2 (mkT x₀ x₁ y)|)
  have ha₀_m : Measurable (Function.uncurry a₀) := by
    have : NullSingletonClass (volume : Measure ℝ) := ⟨fun _ => Real.volume_singleton⟩
    refine ENNReal.measurable_ofReal.comp (Continuous.stronglyMeasurable ?_).measurable
    let H : (ℝ × ℝ) → ℝ → ℝ := fun q y =>
      g (mkT y q.1 q.2) ^ 4 + 4 * |g (mkT y q.1 q.2)| ^ 3 * |dg 0 (mkT y q.1 q.2)|
    have hHc : Continuous (Function.uncurry H) := by
      have hm : Continuous fun r : (ℝ × ℝ) × ℝ => mkT r.2 r.1.1 r.1.2 :=
        hmkT_cont.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst |>.prodMk (continuous_snd.comp continuous_fst)))
      exact (hg_cont.comp hm).pow 4 |>.add
        (continuous_const.mul ((hg_cont.comp hm).abs.pow 3) |>.mul (hdg_cont 0 |>.comp hm).abs)
    exact (continuous_parametric_integral_of_continuous hHc (isCompact_Icc (a := (0 : ℝ)) (b := 1))).congr
      fun q => setIntegral_congr_set Ioc_ae_eq_Icc.symm
  have ha₁_m : Measurable (Function.uncurry a₁) := by
    have : NullSingletonClass (volume : Measure ℝ) := ⟨fun _ => Real.volume_singleton⟩
    refine ENNReal.measurable_ofReal.comp (Continuous.stronglyMeasurable ?_).measurable
    let H : (ℝ × ℝ) → ℝ → ℝ := fun q y =>
      g (mkT q.1 y q.2) ^ 4 + 4 * |g (mkT q.1 y q.2)| ^ 3 * |dg 1 (mkT q.1 y q.2)|
    have hHc : Continuous (Function.uncurry H) := by
      have hm : Continuous fun r : (ℝ × ℝ) × ℝ => mkT r.1.1 r.2 r.1.2 :=
        hmkT_cont.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
      exact (hg_cont.comp hm).pow 4 |>.add
        (continuous_const.mul ((hg_cont.comp hm).abs.pow 3) |>.mul (hdg_cont 1 |>.comp hm).abs)
    exact (continuous_parametric_integral_of_continuous hHc (isCompact_Icc (a := (0 : ℝ)) (b := 1))).congr
      fun q => setIntegral_congr_set Ioc_ae_eq_Icc.symm
  have ha₂_m : Measurable (Function.uncurry a₂) := by
    have : NullSingletonClass (volume : Measure ℝ) := ⟨fun _ => Real.volume_singleton⟩
    refine ENNReal.measurable_ofReal.comp (Continuous.stronglyMeasurable ?_).measurable
    let H : (ℝ × ℝ) → ℝ → ℝ := fun q y =>
      g (mkT q.1 q.2 y) ^ 4 + 4 * |g (mkT q.1 q.2 y)| ^ 3 * |dg 2 (mkT q.1 q.2 y)|
    have hHc : Continuous (Function.uncurry H) := by
      have hm : Continuous fun r : (ℝ × ℝ) × ℝ => mkT r.1.1 r.1.2 r.2 :=
        hmkT_cont.comp ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
      exact (hg_cont.comp hm).pow 4 |>.add
        (continuous_const.mul ((hg_cont.comp hm).abs.pow 3) |>.mul (hdg_cont 2 |>.comp hm).abs)
    exact (continuous_parametric_integral_of_continuous hHc (isCompact_Icc (a := (0 : ℝ)) (b := 1))).congr
      fun q => setIntegral_congr_set Ioc_ae_eq_Icc.symm
  have hpt6 : ∀ x₀ ∈ Ioc (0 : ℝ) 1, ∀ x₁ ∈ Ioc (0 : ℝ) 1, ∀ x₂ ∈ Ioc (0 : ℝ) 1,
      ENNReal.ofReal (g (mkT x₀ x₁ x₂) ^ 6) ≤
        (a₀ x₁ x₂ * a₁ x₀ x₂ * a₂ x₀ x₁) ^ (1 / 2 : ℝ) := fun x₀ hx₀ x₁ hx₁ x₂ hx₂ => by
    have h0 : g (mkT x₀ x₁ x₂) ^ 4 ≤ ∫ y in Ioc (0 : ℝ) 1, g (mkT y x₁ x₂) ^ 4 +
        4 * |g (mkT y x₁ x₂)| ^ 3 * |dg 0 (mkT y x₁ x₂)| := by
      have h := pow_four_le_integral_periodic (hd_coord 0 x₀ x₁ x₂)
        ((hdg_cont 0).comp (hmkT_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)))) hx₀
      have hc1 : Continuous fun y : ℝ => g (mkT y x₁ x₂) ^ 4 :=
        (hg_cont.comp (hmkT_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)))).pow 4
      have hc2 : Continuous fun y : ℝ => 4 * |g (mkT y x₁ x₂)| ^ 3 * |dg 0 (mkT y x₁ x₂)| :=
        (continuous_const.mul ((hg_cont.comp (hmkT_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)))).abs.pow 3)).mul
          ((hdg_cont 0).comp (hmkT_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)))).abs
      rw [MeasureTheory.integral_add hc1.integrableOn_Ioc hc2.integrableOn_Ioc,
          show (∫ y in Ioc (0 : ℝ) 1, 4 * |g (mkT y x₁ x₂)| ^ 3 * |dg 0 (mkT y x₁ x₂)|) =
            4 * ∫ y in Ioc (0 : ℝ) 1, |g (mkT y x₁ x₂)| ^ 3 * |dg 0 (mkT y x₁ x₂)| by
            simp_rw [mul_assoc]; exact MeasureTheory.integral_const_mul 4 _]
      exact h
    have h1 : g (mkT x₀ x₁ x₂) ^ 4 ≤ ∫ y in Ioc (0 : ℝ) 1, g (mkT x₀ y x₂) ^ 4 +
        4 * |g (mkT x₀ y x₂)| ^ 3 * |dg 1 (mkT x₀ y x₂)| := by
      have h := pow_four_le_integral_periodic (hd_coord 1 x₀ x₁ x₂)
        ((hdg_cont 1).comp (hmkT_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))) hx₁
      have hc1 : Continuous fun y : ℝ => g (mkT x₀ y x₂) ^ 4 :=
        (hg_cont.comp (hmkT_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).pow 4
      have hc2 : Continuous fun y : ℝ => 4 * |g (mkT x₀ y x₂)| ^ 3 * |dg 1 (mkT x₀ y x₂)| :=
        (continuous_const.mul ((hg_cont.comp (hmkT_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).abs.pow 3)).mul
          ((hdg_cont 1).comp (hmkT_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).abs
      rw [MeasureTheory.integral_add hc1.integrableOn_Ioc hc2.integrableOn_Ioc,
          show (∫ y in Ioc (0 : ℝ) 1, 4 * |g (mkT x₀ y x₂)| ^ 3 * |dg 1 (mkT x₀ y x₂)|) =
            4 * ∫ y in Ioc (0 : ℝ) 1, |g (mkT x₀ y x₂)| ^ 3 * |dg 1 (mkT x₀ y x₂)| by
            simp_rw [mul_assoc]; exact MeasureTheory.integral_const_mul 4 _]
      exact h
    have h2 : g (mkT x₀ x₁ x₂) ^ 4 ≤ ∫ y in Ioc (0 : ℝ) 1, g (mkT x₀ x₁ y) ^ 4 +
        4 * |g (mkT x₀ x₁ y)| ^ 3 * |dg 2 (mkT x₀ x₁ y)| := by
      have h := pow_four_le_integral_periodic (hd_coord 2 x₀ x₁ x₂)
        ((hdg_cont 2).comp (hmkT_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))) hx₂
      have hc1 : Continuous fun y : ℝ => g (mkT x₀ x₁ y) ^ 4 :=
        (hg_cont.comp (hmkT_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).pow 4
      have hc2 : Continuous fun y : ℝ => 4 * |g (mkT x₀ x₁ y)| ^ 3 * |dg 2 (mkT x₀ x₁ y)| :=
        (continuous_const.mul ((hg_cont.comp (hmkT_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).abs.pow 3)).mul
          ((hdg_cont 2).comp (hmkT_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).abs
      rw [MeasureTheory.integral_add hc1.integrableOn_Ioc hc2.integrableOn_Ioc,
          show (∫ y in Ioc (0 : ℝ) 1, 4 * |g (mkT x₀ x₁ y)| ^ 3 * |dg 2 (mkT x₀ x₁ y)|) =
            4 * ∫ y in Ioc (0 : ℝ) 1, |g (mkT x₀ x₁ y)| ^ 3 * |dg 2 (mkT x₀ x₁ y)| by
            simp_rw [mul_assoc]; exact MeasureTheory.integral_const_mul 4 _]
      exact h
    have hnn0 : 0 ≤ ∫ y in Ioc (0 : ℝ) 1, g (mkT y x₁ x₂) ^ 4 + 4 * |g (mkT y x₁ x₂)| ^ 3 * |dg 0 (mkT y x₁ x₂)| :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ => by positivity
    have hnn1 : 0 ≤ ∫ y in Ioc (0 : ℝ) 1, g (mkT x₀ y x₂) ^ 4 + 4 * |g (mkT x₀ y x₂)| ^ 3 * |dg 1 (mkT x₀ y x₂)| :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ => by positivity
    have hnn2 : 0 ≤ ∫ y in Ioc (0 : ℝ) 1, g (mkT x₀ x₁ y) ^ 4 + 4 * |g (mkT x₀ x₁ y)| ^ 3 * |dg 2 (mkT x₀ x₁ y)| :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ => by positivity
    have h12 : g (mkT x₀ x₁ x₂) ^ 12 ≤ _ :=
      calc g (mkT x₀ x₁ x₂) ^ 12 = g (mkT x₀ x₁ x₂) ^ 4 * g (mkT x₀ x₁ x₂) ^ 4 * g (mkT x₀ x₁ x₂) ^ 4 := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul h0 h1 (by positivity) hnn0) h2 (by positivity) (mul_nonneg hnn0 hnn1)
    have heq6 : ENNReal.ofReal (g (mkT x₀ x₁ x₂) ^ 6) =
        (ENNReal.ofReal (g (mkT x₀ x₁ x₂) ^ 12)) ^ (1 / 2 : ℝ) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ g (mkT x₀ x₁ x₂) ^ 12) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      congr 1
      have hsq12 : g (mkT x₀ x₁ x₂) ^ 12 = (g (mkT x₀ x₁ x₂) ^ 6) ^ (2 : ℕ) := by ring
      rw [hsq12, ← Real.rpow_natCast (g (mkT x₀ x₁ x₂) ^ 6) 2,
          ← Real.rpow_mul (by positivity : 0 ≤ g (mkT x₀ x₁ x₂) ^ 6)]
      norm_num
    rw [heq6]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    dsimp only [a₀, a₁, a₂]
    rw [← ENNReal.ofReal_mul hnn0, ← ENNReal.ofReal_mul (mul_nonneg hnn0 hnn1)]
    exact ENNReal.ofReal_le_ofReal h12
  -- Compute the three double integrals of `a₀, a₁, a₂`.
  have hI_eq : ∀ j : Fin 3,
      let val : ℝ := ∫ x : UnitAddTorus (Fin 3), g x ^ 4 + 4 * |g x| ^ 3 * |dg j x|
      (match j with
        | 0 => ∫⁻ x₁ in Ioc (0 : ℝ) 1, ∫⁻ x₂ in Ioc (0 : ℝ) 1, a₀ x₁ x₂
        | 1 => ∫⁻ x₀ in Ioc (0 : ℝ) 1, ∫⁻ x₂ in Ioc (0 : ℝ) 1, a₁ x₀ x₂
        | 2 => ∫⁻ x₀ in Ioc (0 : ℝ) 1, ∫⁻ x₁ in Ioc (0 : ℝ) 1, a₂ x₀ x₁) =
      ENNReal.ofReal val := fun j => by
    have hFc : Continuous (fun x : UnitAddTorus (Fin 3) => g x ^ 4 + 4 * |g x| ^ 3 * |dg j x|) :=
      (hg_cont.pow 4).add (continuous_const.mul (hg_cont.abs.pow 3) |>.mul (hdg_cont j).abs)
    have hFi : Integrable (fun x : UnitAddTorus (Fin 3) => g x ^ 4 + 4 * |g x| ^ 3 * |dg j x|) volume :=
      hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    dsimp only
    rw [ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ fun _ => by positivity),
        lintegral_torus3_eq_iter (fun x => ENNReal.ofReal (g x ^ 4 + 4 * |g x| ^ 3 * |dg j x|))
          (ENNReal.measurable_ofReal.comp hFc.measurable)]
    have hmp_m : Measurable fun p : ℝ × ℝ × ℝ =>
        ENNReal.ofReal (g (mkT p.1 p.2.1 p.2.2) ^ 4 + 4 * |g (mkT p.1 p.2.1 p.2.2)| ^ 3 * |dg j (mkT p.1 p.2.1 p.2.2)|) :=
      ENNReal.measurable_ofReal.comp (hFc.comp hmkT_cont).measurable
    let μ := volume.restrict (Ioc (0 : ℝ) 1)
    have _hσ : SigmaFinite μ := ⟨⟨⟨fun _ => univ, fun _ => trivial,
      fun _ => by simp [μ, Real.volume_Ioc], iUnion_const univ⟩⟩⟩
    fin_cases j
    · simp only [a₀]
      have hconv : ∀ x₁ x₂ : ℝ,
          ENNReal.ofReal (∫ y in Ioc (0 : ℝ) 1, g (mkT y x₁ x₂) ^ 4 + 4 * |g (mkT y x₁ x₂)| ^ 3 * |dg 0 (mkT y x₁ x₂)|) =
          ∫⁻ y in Ioc (0 : ℝ) 1, ENNReal.ofReal (g (mkT y x₁ x₂) ^ 4 + 4 * |g (mkT y x₁ x₂)| ^ 3 * |dg 0 (mkT y x₁ x₂)|) :=
        fun x₁ x₂ => ofReal_integral_eq_lintegral_ofReal
          ((hFc.comp (hmkT_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)))).integrableOn_Ioc)
          (ae_of_all _ fun _ => by positivity)
      simp_rw [hconv]
      let H0 : ℝ → ℝ → ℝ → ℝ≥0∞ := fun x₀ x₁ x₂ =>
        ENNReal.ofReal (g (mkT x₀ x₁ x₂) ^ 4 + 4 * |g (mkT x₀ x₁ x₂)| ^ 3 * |dg 0 (mkT x₀ x₁ x₂)|)
      have hH0 : Measurable fun p : ℝ × ℝ × ℝ => H0 p.1 p.2.1 p.2.2 := hmp_m
      calc ∫⁻ x₁, ∫⁻ x₂, ∫⁻ x₀, H0 x₀ x₁ x₂ ∂μ ∂μ ∂μ
          = ∫⁻ x₁, ∫⁻ x₀, ∫⁻ x₂, H0 x₀ x₁ x₂ ∂μ ∂μ ∂μ :=
            lintegral_congr fun x₁ =>
              lintegral_lintegral_swap (f := fun x₂ x₀ => H0 x₀ x₁ x₂)
                (hH0.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))).aemeasurable
        _ = ∫⁻ x₀, ∫⁻ x₁, ∫⁻ x₂, H0 x₀ x₁ x₂ ∂μ ∂μ ∂μ :=
            lintegral_lintegral_swap (f := fun x₁ x₀ => ∫⁻ x₂, H0 x₀ x₁ x₂ ∂μ)
              ((show Measurable fun q : ℝ × ℝ => ∫⁻ x₂, H0 q.2 q.1 x₂ ∂μ from
                (hH0.comp ((measurable_snd.comp measurable_fst).prodMk
                  ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).lintegral_prod_right').aemeasurable)
    · simp only [a₁]
      have hconv : ∀ x₀ x₂ : ℝ,
          ENNReal.ofReal (∫ y in Ioc (0 : ℝ) 1, g (mkT x₀ y x₂) ^ 4 + 4 * |g (mkT x₀ y x₂)| ^ 3 * |dg 1 (mkT x₀ y x₂)|) =
          ∫⁻ y in Ioc (0 : ℝ) 1, ENNReal.ofReal (g (mkT x₀ y x₂) ^ 4 + 4 * |g (mkT x₀ y x₂)| ^ 3 * |dg 1 (mkT x₀ y x₂)|) :=
        fun x₀ x₂ => ofReal_integral_eq_lintegral_ofReal
          ((hFc.comp (hmkT_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).integrableOn_Ioc)
          (ae_of_all _ fun _ => by positivity)
      simp_rw [hconv]
      refine lintegral_congr fun x₀ =>
        lintegral_lintegral_swap
          (hmp_m.comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))).aemeasurable
    · simp only [a₂]
      refine lintegral_congr fun x₀ => lintegral_congr fun x₁ =>
        ofReal_integral_eq_lintegral_ofReal
          ((hFc.comp (hmkT_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).integrableOn_Ioc)
          (ae_of_all _ fun _ => by positivity)
  -- Assemble the `L⁶` bound via Cauchy–Schwarz on `∫ g⁴` and `∫ |g|³ |dg|`.
  set I6 : ℝ := ∫ x : UnitAddTorus (Fin 3), g x ^ 6
  have hI6_nn : 0 ≤ I6 := integral_nonneg fun _ => by positivity
  set G : ℝ := Real.sqrt (∑ j : Fin 3, ‖partialDerivH1 j f1‖ ^ 2)
  have hG_nn : 0 ≤ G := Real.sqrt_nonneg _
  have hI6_int : Integrable (fun x : UnitAddTorus (Fin 3) => g x ^ 6) volume :=
    (hg_cont.pow 6).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI4_le : ∫ x : UnitAddTorus (Fin 3), g x ^ 4 ≤ ‖f0‖ * Real.sqrt I6 := by
    have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
      Real.HolderConjugate.two_two
      (ae_of_all _ fun x => abs_nonneg (g x))
      (ae_of_all _ fun x => by positivity : ∀ᵐ x ∂volume, 0 ≤ |g x| ^ 3)
      (by simpa only [ENNReal.ofReal_ofNat] using memLp_two_of_continuous hg_cont.abs)
      (by simpa only [ENNReal.ofReal_ofNat] using memLp_two_of_continuous (show Continuous fun x => |g x| ^ 3 from hg_cont.abs.pow 3))
    have hL : (∫ x : UnitAddTorus (Fin 3), |g x| * |g x| ^ 3) = ∫ x, g x ^ 4 :=
      integral_congr_ae (ae_of_all _ fun x => by
        dsimp only
        rw [show |g x| * |g x| ^ 3 = |g x| ^ 4 by ring, show g x ^ 4 = |g x| ^ 4 by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]])
    have hR1 : (∫ x : UnitAddTorus (Fin 3), |g x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ‖f0‖ := by
      have h : ∫ x : UnitAddTorus (Fin 3), |g x| ^ (2 : ℝ) = ‖f0‖ ^ 2 := by
        simpa [Real.rpow_two, sq_abs] using hg_L2
      rw [h, ← Real.rpow_natCast ‖f0‖ 2, ← Real.rpow_mul (norm_nonneg f0)]; norm_num
    have hR2 : (∫ x : UnitAddTorus (Fin 3), (|g x| ^ 3) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt I6 := by
      have h : ∫ x : UnitAddTorus (Fin 3), (|g x| ^ 3) ^ (2 : ℝ) = I6 :=
        integral_congr_ae (ae_of_all _ fun x => by
          dsimp only
          rw [Real.rpow_two, ← pow_mul, show 3 * 2 = 2 * 3 by rfl, pow_mul, sq_abs, ← pow_mul])
      rw [h, Real.sqrt_eq_rpow]
    change (∫ x : UnitAddTorus (Fin 3), |g x| * |g x| ^ 3) ≤
      (∫ x, |g x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * (∫ x, (|g x| ^ 3) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) at hcs
    rw [hL, hR1, hR2] at hcs; exact hcs
  have hId_le : ∀ j : Fin 3,
      ∫ x : UnitAddTorus (Fin 3), |g x| ^ 3 * |dg j x| ≤ Real.sqrt I6 * G := fun j => by
    have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
      Real.HolderConjugate.two_two
      (ae_of_all _ fun x => by positivity : ∀ᵐ x ∂volume, 0 ≤ |g x| ^ 3)
      (ae_of_all _ fun x => abs_nonneg (dg j x))
      (by simpa only [ENNReal.ofReal_ofNat] using memLp_two_of_continuous (show Continuous fun x => |g x| ^ 3 from hg_cont.abs.pow 3))
      (by simpa only [ENNReal.ofReal_ofNat] using memLp_two_of_continuous (hdg_cont j).abs)
    have hR1 : (∫ x : UnitAddTorus (Fin 3), (|g x| ^ 3) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt I6 := by
      have h : ∫ x : UnitAddTorus (Fin 3), (|g x| ^ 3) ^ (2 : ℝ) = I6 :=
        integral_congr_ae (ae_of_all _ fun x => by
          dsimp only
          rw [Real.rpow_two, ← pow_mul, show 3 * 2 = 2 * 3 by rfl, pow_mul, sq_abs, ← pow_mul])
      rw [h, Real.sqrt_eq_rpow]
    have hR2 : (∫ x : UnitAddTorus (Fin 3), |dg j x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ‖partialDerivH1 j f1‖ := by
      have h : ∫ x : UnitAddTorus (Fin 3), |dg j x| ^ (2 : ℝ) = ‖partialDerivH1 j f1‖ ^ 2 := by
        simpa [Real.rpow_two, sq_abs] using hdg_eq_norm j
      rw [h, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    have hle_G : ‖partialDerivH1 j f1‖ ≤ G :=
      Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun l : Fin 3 => ‖partialDerivH1 l f1‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    change (∫ x : UnitAddTorus (Fin 3), |g x| ^ 3 * |dg j x|) ≤
      (∫ x, (|g x| ^ 3) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * (∫ x, |dg j x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) at hcs
    rw [hR1, hR2] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left hle_G (Real.sqrt_nonneg _))
  have hval_le : ∀ j : Fin 3,
      ∫ x : UnitAddTorus (Fin 3), g x ^ 4 + 4 * |g x| ^ 3 * |dg j x| ≤
        Real.sqrt I6 * (‖f0‖ + 4 * G) := fun j => by
    have h1 : Integrable (fun x : UnitAddTorus (Fin 3) => g x ^ 4) volume :=
      (hg_cont.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h2 : Integrable (fun x : UnitAddTorus (Fin 3) => |g x| ^ 3 * |dg j x|) volume :=
      ((hg_cont.abs.pow 3).mul (hdg_cont j).abs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_add h1 (h2.const_mul 4 |>.congr (ae_of_all _ fun _ => by ring)),
        show (∫ x : UnitAddTorus (Fin 3), 4 * |g x| ^ 3 * |dg j x|) =
          4 * ∫ x : UnitAddTorus (Fin 3), |g x| ^ 3 * |dg j x| by
          simp_rw [mul_assoc]; exact MeasureTheory.integral_const_mul 4 _]
    linarith [hI4_le, hId_le j]
  have hI6_lw : ENNReal.ofReal I6 ≤ ENNReal.ofReal ((Real.sqrt I6 * (‖f0‖ + 4 * G)) ^ (3 / 2 : ℝ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hI6_int (ae_of_all _ fun _ => by positivity),
        lintegral_torus3_eq_iter (fun x => ENNReal.ofReal (g x ^ 6)) (ENNReal.measurable_ofReal.comp (hg_cont.pow 6).measurable)]
    have hle1 : ∫⁻ x₀ in Ioc (0 : ℝ) 1, ∫⁻ x₁ in Ioc (0 : ℝ) 1, ∫⁻ x₂ in Ioc (0 : ℝ) 1,
          ENNReal.ofReal (g (mkT x₀ x₁ x₂) ^ 6) ≤
        ∫⁻ x₀ in Ioc (0 : ℝ) 1, ∫⁻ x₁ in Ioc (0 : ℝ) 1, ∫⁻ x₂ in Ioc (0 : ℝ) 1,
          (a₀ x₁ x₂ * a₁ x₀ x₂ * a₂ x₀ x₁) ^ (1 / 2 : ℝ) :=
      lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun x₀ hx₀ =>
        lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun x₁ hx₁ =>
          lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun x₂ hx₂ =>
            hpt6 x₀ hx₀ x₁ hx₁ x₂ hx₂)))
    refine (hle1.trans (loomis_whitney_3d ha₀_m ha₁_m ha₂_m)).trans ?_
    have hi0 := hI_eq 0; have hi1 := hI_eq 1; have hi2 := hI_eq 2
    dsimp only at hi0 hi1 hi2
    rw [hi0, hi1, hi2]
    set B : ℝ := Real.sqrt I6 * (‖f0‖ + 4 * G)
    have hB_nn : 0 ≤ B := by positivity
    calc ENNReal.ofReal (∫ x, g x ^ 4 + 4 * |g x| ^ 3 * |dg 0 x|) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (∫ x, g x ^ 4 + 4 * |g x| ^ 3 * |dg 1 x|) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (∫ x, g x ^ 4 + 4 * |g x| ^ 3 * |dg 2 x|) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal B ^ (1 / 2 : ℝ) * ENNReal.ofReal B ^ (1 / 2 : ℝ) * ENNReal.ofReal B ^ (1 / 2 : ℝ) := by
          gcongr
          · exact hval_le 0
          · exact hval_le 1
          · exact hval_le 2
      _ = ENNReal.ofReal (B ^ (3 / 2 : ℝ)) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
              ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
              ENNReal.ofReal_rpow_of_nonneg hB_nn (by norm_num)]
          norm_num
  have hI6_real : I6 ≤ (Real.sqrt I6 * (‖f0‖ + 4 * G)) ^ (3 / 2 : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hI6_lw
  have hI6_sixth : I6 ^ (1 / 6 : ℝ) ≤ ‖f0‖ + 4 * G := by
    by_cases h0 : I6 = 0
    · rw [h0, Real.zero_rpow (by norm_num)]; positivity
    · have hpos : 0 < I6 := lt_of_le_of_ne hI6_nn (Ne.symm h0)
      have hsq : I6 ^ 2 ≤ (Real.sqrt I6 * (‖f0‖ + 4 * G)) ^ 3 := by
        have h := pow_le_pow_left₀ hI6_nn hI6_real 2
        rw [← Real.rpow_natCast ((Real.sqrt I6 * (‖f0‖ + 4 * G)) ^ (3 / 2 : ℝ)) 2,
            ← Real.rpow_mul (by positivity : 0 ≤ Real.sqrt I6 * (‖f0‖ + 4 * G)),
            show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
        exact h
      have hmul : (I6 ^ (1 / 2 : ℝ)) ^ 3 * (I6 ^ (1 / 6 : ℝ)) ^ 3 = I6 ^ 2 := by
        rw [← mul_pow, ← Real.rpow_add hpos, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hpos.le]
        norm_num
      rw [← hmul, show Real.sqrt I6 = I6 ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow I6, mul_pow] at hsq
      have hcube : (I6 ^ (1 / 6 : ℝ)) ^ 3 ≤ (‖f0‖ + 4 * G) ^ 3 :=
        le_of_mul_le_mul_left hsq (by positivity)
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge hcube (pow_lt_pow_left₀ hlt (by positivity) (by norm_num))
  have heLp_eq : eLpNorm (fun x : UnitAddTorus (Fin 3) => PeriodicSobolev.toL2Equiv 3 f0 x) 6 volume =
      ENNReal.ofReal (I6 ^ (1 / 6 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow (by norm_num : (6 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable _)]
    simp only [ENNReal.toReal_ofNat, one_div]
    have hcongr : ∫⁻ x : UnitAddTorus (Fin 3), ‖PeriodicSobolev.toL2Equiv 3 f0 x‖ₑ ^ (6 : ℝ) =
        ENNReal.ofReal I6 := by
      rw [ofReal_integral_eq_lintegral_ofReal hI6_int (ae_of_all _ fun _ => by positivity)]
      refine lintegral_congr_ae (hf_ae_eq.mono fun x hx => ?_)
      dsimp only
      rw [hx, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
          show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast,
          show (6 : ℕ) = 2 * 3 by rfl, pow_mul, sq_abs, ← pow_mul]
    rw [hcongr, ← ENNReal.ofReal_rpow_of_nonneg hI6_nn (by norm_num)]
  rw [heLp_eq]
  exact ENNReal.ofReal_le_ofReal hI6_sixth

/-- Unconditional 3D periodic Sobolev embedding `H¹(𝕋³) ↪ L⁶(𝕋³)` for any real-valued
`f ∈ H¹(𝕋³)` (proved from the smooth case by Fourier cutoff and Fatou's lemma). -/
theorem eLpNorm_six_le_sobolev_h1_of_real {f : PeriodicSobolev 3 1}
    (hf_real : PeriodicSobolev.IsRealValued f) :
    eLpNorm (fun x : UnitAddTorus (Fin 3) =>
        PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1) f) x)
      6 volume ≤
      ENNReal.ofReal (‖PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1) f‖ +
        4 * Real.sqrt (∑ j : Fin 3, ‖partialDerivH1 j f‖ ^ 2)) := by
  let fN : ℕ → PeriodicSobolev 3 3 := fun N => freqCutoffCLM 1 3 N f
  have hrealN : ∀ N, PeriodicSobolev.IsRealValued (fN N) := fun N k => by
    simp only [fN, coeff_freqCutoffCLM]
    by_cases hk : k ∈ freqCube 3 N
    · have hk' : -k ∈ freqCube 3 N := by
        rw [mem_freqCube_iff] at hk ⊢; intro i; simpa using hk i
      simp [hk, hk', hf_real k]
    · have hk' : -k ∉ freqCube 3 N := fun h => hk (by
        rw [mem_freqCube_iff] at h ⊢; intro i; simpa using h i)
      simp [hk, hk']
  let gN : ℕ → PeriodicSobolev 3 1 := fun N => PeriodicSobolev.inclusionCLM (by norm_num : (1 : ℝ) ≤ 3) (fN N)
  have hgN_lim : Tendsto gN atTop (𝓝 f) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hsum : Summable fun k : Fin 3 → ℤ => (1 + ‖torusFreq k‖ ^ 2) ^ (1 : ℝ) * ‖f.coeff k‖ ^ 2 :=
      f.summable_norm_sq
    have hlim_sum := tendsto_sum_freqCube_of_summable hsum
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim_sum (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N₀, fun N hN => ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖gN N - f‖ ^ 2 < ε ^ 2 := by
      rw [PeriodicSobolev.norm_sq_eq_tsum]
      have hsub := hsum.sum_add_tsum_compl (s := freqCube 3 N)
      have heq_t : ∑' k : Fin 3 → ℤ, (1 + ‖torusFreq k‖ ^ 2) ^ (1 : ℝ) * ‖(gN N - f).coeff k‖ ^ 2 =
          ∑' k : ↥((freqCube 3 N : Set (Fin 3 → ℤ))ᶜ),
            (1 + ‖torusFreq (k : Fin 3 → ℤ)‖ ^ 2) ^ (1 : ℝ) * ‖f.coeff k‖ ^ 2 := by
        rw [tsum_subtype ((freqCube 3 N : Set (Fin 3 → ℤ))ᶜ)
          (fun k => (1 + ‖torusFreq k‖ ^ 2) ^ (1 : ℝ) * ‖f.coeff k‖ ^ 2)]
        refine tsum_congr fun k => ?_
        by_cases hk : k ∈ freqCube 3 N
        · simp [gN, fN, hk, Set.indicator_of_notMem]
        · simp [gN, fN, hk, Set.indicator_of_mem]
      rw [heq_t]
      have hd := hN₀ N hN
      rw [Real.dist_eq, ← PeriodicSobolev.norm_sq_eq_tsum, abs_lt] at hd
      rw [← PeriodicSobolev.norm_sq_eq_tsum] at hsub
      linarith [hsub, hd.1]
    nlinarith [norm_nonneg (gN N - f)]
  have htend_eLp : Tendsto (fun N => eLpNorm
      ((fun x => PeriodicSobolev.toL2Equiv 3
          (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1) (gN N)) x) -
        fun x => PeriodicSobolev.toL2Equiv 3
          (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1) f) x) 2 volume) atTop (𝓝 0) := by
    have hcongr : ∀ N, eLpNorm
        ((fun x => PeriodicSobolev.toL2Equiv 3
            (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1) (gN N)) x) -
          fun x => PeriodicSobolev.toL2Equiv 3
            (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1) f) x) 2 volume =
        ENNReal.ofReal ‖PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1) (gN N - f)‖ := fun N => by
      have hae_sub : ((fun x => PeriodicSobolev.toL2Equiv 3
              (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1) (gN N)) x) -
            fun x => PeriodicSobolev.toL2Equiv 3
              (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1) f) x) =ᵐ[volume]
          fun x => PeriodicSobolev.toL2Equiv 3
            (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1) (gN N - f)) x := by
        rw [map_sub, map_sub]; exact (Lp.coeFn_sub _ _).symm
      rw [eLpNorm_congr_ae hae_sub, eLpNorm_two_toL2]
    simp_rw [hcongr]
    have h0 : Tendsto (fun N => ‖PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1) (gN N - f)‖) atTop (𝓝 0) := by
      have hinc := (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1)).continuous.continuousAt.tendsto.comp hgN_lim
      have hsub := tendsto_iff_norm_sub_tendsto_zero.mp hinc
      simpa only [Function.comp_def, ← map_sub] using hsub
    simpa only [Function.comp_def, ENNReal.ofReal_zero, ofReal_norm] using (ENNReal.continuous_ofReal.tendsto 0).comp h0
  let F0 : PeriodicSobolev 3 0 := PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1) f
  let Fn : ℕ → PeriodicSobolev 3 0 := fun N =>
    PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1) (gN N)
  have htend_m : TendstoInMeasure volume
      (fun N x => PeriodicSobolev.toL2Equiv 3 (Fn N) x) atTop
      (fun x => PeriodicSobolev.toL2Equiv 3 F0 x) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) htend_eLp
  obtain ⟨φ, _, hae⟩ := htend_m.exists_seq_tendsto_ae
  have hfatou : ∫⁻ x, ‖PeriodicSobolev.toL2Equiv 3 F0 x‖ₑ ^ (6 : ℝ) ≤
      liminf (fun n => ∫⁻ x, ‖PeriodicSobolev.toL2Equiv 3 (Fn (φ n)) x‖ₑ ^ (6 : ℝ)) atTop := by
    calc ∫⁻ x, ‖PeriodicSobolev.toL2Equiv 3 F0 x‖ₑ ^ (6 : ℝ)
        = ∫⁻ x, liminf (fun n => ‖PeriodicSobolev.toL2Equiv 3 (Fn (φ n)) x‖ₑ ^ (6 : ℝ)) atTop :=
          lintegral_congr_ae (hae.mono fun x hx =>
            ((ENNReal.continuous_rpow_const.continuousAt.tendsto.comp hx.enorm).liminf_eq).symm)
      _ ≤ liminf (fun n => ∫⁻ x, ‖PeriodicSobolev.toL2Equiv 3 (Fn (φ n)) x‖ₑ ^ (6 : ℝ)) atTop :=
          lintegral_liminf_le' fun n => (Lp.aestronglyMeasurable (PeriodicSobolev.toL2Equiv 3 (Fn (φ n)))).enorm.pow_const (6 : ℝ)
  have hbound_n : ∀ n, eLpNorm (fun x => PeriodicSobolev.toL2Equiv 3 (Fn (φ n)) x) 6 volume ≤
      ENNReal.ofReal (‖F0‖ + 4 * Real.sqrt (∑ j : Fin 3, ‖partialDerivH1 j f‖ ^ 2)) := fun n => by
    have hsm := eLpNorm_six_le_sobolev_h1_of_real_h3 (hrealN (φ n))
    have h0_le : ‖Fn (φ n)‖ ≤ ‖F0‖ := by
      have hsq : ‖Fn (φ n)‖ ^ 2 ≤ ‖F0‖ ^ 2 := by
        rw [PeriodicSobolev.norm_sq_eq_tsum, PeriodicSobolev.norm_sq_eq_tsum]
        refine Summable.tsum_le_tsum (fun k => ?_) (Fn (φ n)).summable_norm_sq F0.summable_norm_sq
        simp only [Fn, F0, gN, fN, PeriodicSobolev.coeff_inclusionCLM, coeff_freqCutoffCLM]
        by_cases hk : k ∈ freqCube 3 (φ n) <;> simp [hk]
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    have hd_le : ∀ j : Fin 3, ‖partialDerivH1 j (gN (φ n))‖ ^ 2 ≤ ‖partialDerivH1 j f‖ ^ 2 := fun j => by
      rw [PeriodicSobolev.norm_sq_eq_tsum, PeriodicSobolev.norm_sq_eq_tsum]
      refine Summable.tsum_le_tsum (fun k => ?_)
        (partialDerivH1 j (gN (φ n))).summable_norm_sq (partialDerivH1 j f).summable_norm_sq
      simp only [gN, fN, coeff_partialDerivH1, PeriodicSobolev.coeff_inclusionCLM, coeff_freqCutoffCLM]
      by_cases hk : k ∈ freqCube 3 (φ n)
      · simp [hk]
      · simp [hk]; positivity
    have hcomp : PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 3) (fN (φ n)) = Fn (φ n) := by
      apply PeriodicSobolev.ext_coeff; intro k; simp [Fn, gN]
    dsimp only at hsm
    rw [hcomp] at hsm
    refine hsm.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact le_of_sq_le_sq (hd_le _) (norm_nonneg _)
  change eLpNorm (fun x => PeriodicSobolev.toL2Equiv 3 F0 x) 6 volume ≤
    ENNReal.ofReal (‖F0‖ + 4 * Real.sqrt (∑ j : Fin 3, ‖partialDerivH1 j f‖ ^ 2))
  rw [eLpNorm_eq_lintegral_rpow (by norm_num : (6 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable _)]
  simp only [ENNReal.toReal_ofNat, one_div]
  refine (ENNReal.rpow_le_rpow hfatou (by norm_num)).trans ?_
  have hmono : Monotone fun x : ℝ≥0∞ => x ^ (6 : ℝ)⁻¹ := fun _ _ h =>
    ENNReal.rpow_le_rpow h (by norm_num)
  have hcont : Continuous fun x : ℝ≥0∞ => x ^ (6 : ℝ)⁻¹ := ENNReal.continuous_rpow_const
  rw [hmono.map_liminf_of_continuousAt (fun n => ∫⁻ x, ‖PeriodicSobolev.toL2Equiv 3 (Fn (φ n)) x‖ₑ ^ (6 : ℝ)) hcont.continuousAt]
  exact liminf_le_of_le (by isBoundedDefault) fun b hb => by
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ?_
    simpa only [Function.comp_def, eLpNorm_eq_lintegral_rpow (by norm_num : (6 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable _), ENNReal.toReal_ofNat, one_div] using hbound_n n

/-- Sharp mean-zero 3D periodic Sobolev inequality:
`‖f‖_{L⁶(𝕋³)} ≤ sobolevL6GradConst * √(∑ j, ‖∂_j f‖_{L²}²)` for real mean-zero `f ∈ H¹(𝕋³)`. -/
theorem eLpNorm_six_le_grad_of_mean_zero {f : PeriodicSobolev 3 1}
    (hf_real : PeriodicSobolev.IsRealValued f) (hf0 : f.coeff 0 = 0) :
    eLpNorm (fun x : UnitAddTorus (Fin 3) =>
        PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1) f) x)
      6 volume ≤
      ENNReal.ofReal (sobolevL6GradConst * Real.sqrt (∑ j : Fin 3, ‖partialDerivH1 j f‖ ^ 2)) := by
  let h01_cast : PeriodicSobolev 3 (0 + 1) = PeriodicSobolev 3 1 :=
    congrArg (PeriodicSobolev 3) (zero_add (1 : ℝ))
  let f_cast : PeriodicSobolev 3 (0 + 1) := h01_cast.mpr f
  have hf0' : f_cast.coeff 0 = 0 := (coeff_mpr_sobolev (zero_add (1 : ℝ)).symm h01_cast f 0).trans hf0
  have hp := poincare_sq_le (d := 3) 0 f_cast hf0'
  have hpd_eq : ∀ j : Fin 3, ‖partialDerivCLM j 0 f_cast‖ ^ 2 =
      ‖partialDerivH1 j f‖ ^ 2 := fun j => by
    congr 2; apply PeriodicSobolev.ext_coeff; intro k
    rw [coeff_partialDerivCLM, coeff_partialDerivH1, coeff_mpr_sobolev (zero_add (1 : ℝ)).symm h01_cast f k]
  have hinc_eq : PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 0 + 1) f_cast =
      PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1) f := by
    apply PeriodicSobolev.ext_coeff; intro k
    simp only [PeriodicSobolev.coeff_inclusionCLM]
    exact coeff_mpr_sobolev (zero_add (1 : ℝ)).symm h01_cast f k
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h0_le : ‖PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1) f‖ ≤
      (2 * Real.pi)⁻¹ * Real.sqrt (∑ j : Fin 3, ‖partialDerivH1 j f‖ ^ 2) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), inv_pow]
    refine (le_inv_mul_iff₀ (pow_pos h2pi_pos 2)).mpr ?_
    simpa only [hpd_eq, hinc_eq] using hp
  refine (eLpNorm_six_le_sobolev_h1_of_real hf_real).trans (ENNReal.ofReal_le_ofReal ?_)
  unfold sobolevL6GradConst; linarith

/-! ## `L^s` Interpolation (`2 ≤ s ≤ 6`), Ladyzhenskaya `L⁴`, and Agmon `L^∞` -/

/-- Hölder interpolation between `L²(𝕋³)` and `L⁶(𝕋³)`: for `θ ∈ [0, 1]` and
`s = 2 / (1 - 2 * θ / 3) ∈ [2, 6]`,
`‖f‖_{L^s} ≤ ‖f‖_{L²}^{1 - θ} * ‖f‖_{L⁶}^{θ}`. -/
theorem eLpNorm_interp_two_six {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] {f : α → E} (hf : AEStronglyMeasurable f μ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    let s : ℝ := 2 / (1 - 2 * θ / 3)
    eLpNorm f (ENNReal.ofReal s) μ ≤
      (eLpNorm f 2 μ) ^ (1 - θ) * (eLpNorm f 6 μ) ^ θ := by
  intro s
  have hden_pos : 0 < 1 - 2 * θ / 3 := by linarith
  have hs_pos : 0 < s := div_pos (by norm_num) hden_pos
  have hs_ne0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs_pos).ne'
  have hs_netop : ENNReal.ofReal s ≠ ⊤ := ENNReal.ofReal_ne_top
  by_cases h0 : θ = 0
  · subst h0
    simp only [s, mul_zero, zero_div, sub_zero, div_one, ENNReal.rpow_one, ENNReal.rpow_zero, mul_one]
    simp
  · by_cases h1 : θ = 1
    · subst h1
      have hs6 : s = 6 := by dsimp only [s]; norm_num
      rw [hs6]; norm_num
    · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm h0)
      have hθ_lt : θ < 1 := lt_of_le_of_ne hθ1 h1
      let a : ℝ := s * (1 - θ)
      let b : ℝ := s * θ
      let p : ℝ := 2 / a
      let q : ℝ := 6 / b
      have ha_pos : 0 < a := mul_pos hs_pos (sub_pos.mpr hθ_lt)
      have hb_pos : 0 < b := mul_pos hs_pos hθ_pos
      have hconj : p.HolderConjugate q := by
        rw [Real.holderConjugate_iff]
        have hinv : p⁻¹ + q⁻¹ = 1 := by
          dsimp only [p, q, a, b, s]
          have h3 : 3 - 2 * θ ≠ 0 := by linarith
          field_simp [hden_pos.ne', hθ_pos.ne', (sub_pos.mpr hθ_lt).ne', h3]
          ring
        refine ⟨?_, hinv⟩
        have hlt1 : p⁻¹ < 1 := by
          have : 0 < q⁻¹ := inv_pos.mpr (div_pos (by norm_num) hb_pos)
          linarith
        exact (one_lt_inv_iff₀.mpr ⟨inv_pos.mpr (div_pos (by norm_num) ha_pos), hlt1⟩) |> fun h => by
          simpa using h
      have hrew : (fun x => ‖f x‖ₑ ^ s) = fun x => ‖f x‖ₑ ^ a * ‖f x‖ₑ ^ b := funext fun x => by
        rw [← ENNReal.rpow_add_of_nonneg _ _ ha_pos.le hb_pos.le]
        congr 1; dsimp only [a, b]; ring
      have hpow_a : (fun x => (‖f x‖ₑ ^ a) ^ p) = fun x => ‖f x‖ₑ ^ (2 : ℝ) := funext fun x => by
        rw [← ENNReal.rpow_mul]; dsimp only [p]; rw [mul_div_cancel₀ 2 ha_pos.ne']
      have hpow_b : (fun x => (‖f x‖ₑ ^ b) ^ q) = fun x => ‖f x‖ₑ ^ (6 : ℝ) := funext fun x => by
        rw [← ENNReal.rpow_mul]; dsimp only [q]; rw [mul_div_cancel₀ 6 hb_pos.ne']
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj
        (hf.enorm.pow_const a) (hf.enorm.pow_const b)
      rw [eLpNorm_eq_lintegral_rpow hs_ne0 hs_netop hf,
          ENNReal.toReal_ofReal hs_pos.le, hrew]
      refine (ENNReal.rpow_le_rpow hhold (by positivity : 0 ≤ 1 / s)).trans_eq ?_
      rw [hpow_a, hpow_b, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      have hexp_a : 1 / p * (1 / s) = (1 / 2 : ℝ) * (1 - θ) := by
        dsimp only [p, a]; field_simp [hs_pos.ne', (sub_pos.mpr hθ_lt).ne']
      have hexp_b : 1 / q * (1 / s) = (1 / 6 : ℝ) * θ := by
        dsimp only [q, b]; field_simp [hs_pos.ne', hθ_pos.ne']
      rw [hexp_a, hexp_b, ENNReal.rpow_mul, ENNReal.rpow_mul]
      rw [eLpNorm_eq_lintegral_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top hf,
          eLpNorm_eq_lintegral_rpow (by norm_num : (6 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top hf]
      simp [one_div]

/-- Mean-zero 3D periodic `L^s` interpolation (`2 ≤ s ≤ 6`) controlled by `‖f‖_{L²}^{1-θ} ‖∇ f‖_{L²}^θ`. -/
theorem eLpNorm_Ls_grad_of_mean_zero {f : PeriodicSobolev 3 1}
    (hf_real : PeriodicSobolev.IsRealValued f) (hf0 : f.coeff 0 = 0)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    let s : ℝ := 2 / (1 - 2 * θ / 3)
    eLpNorm (fun x : UnitAddTorus (Fin 3) =>
        PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1) f) x)
      (ENNReal.ofReal s) volume ≤
      ENNReal.ofReal (sobolevL6GradConst ^ θ *
        ‖PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1) f‖ ^ (1 - θ) *
        Real.sqrt (∑ j : Fin 3, ‖partialDerivH1 j f‖ ^ 2) ^ θ) := by
  intro s
  have h1 := eLpNorm_interp_two_six
    (Lp.aestronglyMeasurable (PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1) f)))
    hθ0 hθ1
  rw [eLpNorm_two_toL2] at h1
  have h6 := eLpNorm_six_le_grad_of_mean_zero hf_real hf0
  calc eLpNorm _ (ENNReal.ofReal s) volume
      ≤ ENNReal.ofReal ‖PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1) f‖ ^ (1 - θ) *
          (ENNReal.ofReal (sobolevL6GradConst * Real.sqrt (∑ j : Fin 3, ‖partialDerivH1 j f‖ ^ 2))) ^ θ :=
        h1.trans (mul_le_mul_right (ENNReal.rpow_le_rpow h6 hθ0) _)
    _ = ENNReal.ofReal (sobolevL6GradConst ^ θ *
          ‖PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1) f‖ ^ (1 - θ) *
          Real.sqrt (∑ j : Fin 3, ‖partialDerivH1 j f‖ ^ 2) ^ θ) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (sub_nonneg.mpr hθ1),
            ENNReal.ofReal_rpow_of_nonneg (mul_nonneg sobolevL6GradConst_pos.le (Real.sqrt_nonneg _)) hθ0,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
            Real.mul_rpow sobolevL6GradConst_pos.le (Real.sqrt_nonneg _)]
        congr 1; ring

/-- 3D periodic Ladyzhenskaya `L⁴` inequality for real mean-zero `f ∈ H¹(𝕋³)`. -/
theorem eLpNorm_ladyzhenskaya_four {f : PeriodicSobolev 3 1}
    (hf_real : PeriodicSobolev.IsRealValued f) (hf0 : f.coeff 0 = 0) :
    eLpNorm (fun x : UnitAddTorus (Fin 3) =>
        PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1) f) x)
      4 volume ≤
      ENNReal.ofReal (sobolevL6GradConst ^ (3 / 4 : ℝ) *
        ‖PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1) f‖ ^ (1 / 4 : ℝ) *
        Real.sqrt (∑ j : Fin 3, ‖partialDerivH1 j f‖ ^ 2) ^ (3 / 4 : ℝ)) := by
  have h := eLpNorm_Ls_grad_of_mean_zero hf_real hf0 (θ := 3 / 4) (by norm_num) (by norm_num)
  have hs : ENNReal.ofReal (2 / (1 - 2 * (3 / 4 : ℝ) / 3)) = 4 := by norm_num
  have h1 : (1 : ℝ) - 3 / 4 = 1 / 4 := by norm_num
  simpa only [hs, h1] using h

/-! ## 3D Periodic Agmon Inequality `‖f‖_{L^∞} ≤ 20 ‖f‖_{H¹}^{1/2} ‖f‖_{H²}^{1/2}` -/

private theorem card_freqCube_shell_le (m : ℕ) :
    ((freqCube 3 m).filter fun k => ∃ i : Fin 3, (k i).natAbs = m).card ≤ 6 * (2 * m + 1) ^ 2 := by
  have hcov : ((freqCube 3 m).filter fun k => ∃ i : Fin 3, (k i).natAbs = m) ⊆
      Finset.univ.biUnion fun i : Fin 3 =>
        ({(m : ℤ), -(m : ℤ)} : Finset ℤ).biUnion fun s =>
          (freqCube 3 m).filter fun k => k i = s := fun k hk => by
    simp only [Finset.mem_filter] at hk
    obtain ⟨hmem, i, hi⟩ := hk
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_filter]
    refine ⟨i, k i, ?_, hmem, rfl⟩
    have := Int.natAbs_eq (k i)
    omega
  calc _ ≤ (Finset.univ.biUnion fun i : Fin 3 =>
          ({(m : ℤ), -(m : ℤ)} : Finset ℤ).biUnion fun s =>
            (freqCube 3 m).filter fun k => k i = s).card := Finset.card_le_card hcov
    _ ≤ ∑ i : Fin 3, ∑ s ∈ ({(m : ℤ), -(m : ℤ)} : Finset ℤ),
          ((freqCube 3 m).filter fun k => k i = s).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
    _ ≤ ∑ _i : Fin 3, ∑ _s ∈ ({(m : ℤ), -(m : ℤ)} : Finset ℤ), (2 * m + 1) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun s _ => ?_
        let I : Finset ℤ := Finset.Icc (-(m : ℤ)) (m : ℤ)
        have hI_card : I.card = 2 * m + 1 := by simp [I]; omega
        let emb : (ℤ × ℤ) → (Fin 3 → ℤ) := fun p =>
          match i with
          | 0 => ![s, p.1, p.2] | 1 => ![p.1, s, p.2] | 2 => ![p.1, p.2, s]
        have hsub : ((freqCube 3 m).filter fun k => k i = s) ⊆ (I ×ˢ I).image emb := fun k hk => by
          simp only [Finset.mem_filter, mem_freqCube_iff] at hk
          obtain ⟨hcube, hki⟩ := hk
          have hm : ∀ j : Fin 3, k j ∈ I := fun j => by
            have := hcube j; rw [abs_le] at this; simp only [I, Finset.mem_Icc]; exact this
          simp only [Finset.mem_image, Finset.mem_product]
          fin_cases i
          · exact ⟨(k 1, k 2), ⟨hm 1, hm 2⟩, by funext j; fin_cases j <;> simp [emb, ← hki]⟩
          · exact ⟨(k 0, k 2), ⟨hm 0, hm 2⟩, by funext j; fin_cases j <;> simp [emb, ← hki]⟩
          · exact ⟨(k 0, k 1), ⟨hm 0, hm 1⟩, by funext j; fin_cases j <;> simp [emb, ← hki]⟩
        calc ((freqCube 3 m).filter fun k => k i = s).card
            ≤ ((I ×ˢ I).image emb).card := Finset.card_le_card hsub
          _ ≤ (I ×ˢ I).card := Finset.card_image_le
          _ = (2 * m + 1) ^ 2 := by rw [Finset.card_product, hI_card, sq]
    _ ≤ 6 * (2 * m + 1) ^ 2 := by
        have hc : ({(m : ℤ), -(m : ℤ)} : Finset ℤ).card ≤ 2 := Finset.card_le_two
        calc ∑ _i : Fin 3, ∑ _s ∈ ({(m : ℤ), -(m : ℤ)} : Finset ℤ), (2 * m + 1) ^ 2
            = 3 * (({(m : ℤ), -(m : ℤ)} : Finset ℤ).card * (2 * m + 1) ^ 2) := by
              simp [Finset.sum_const]
          _ ≤ 3 * (2 * (2 * m + 1) ^ 2) := by gcongr
          _ = 6 * (2 * m + 1) ^ 2 := by ring

private theorem sum_low_weight_neg_one_le {R : ℕ} (hR : 1 ≤ R) :
    ∑ k ∈ freqCube 3 R, (1 + ‖torusFreq k‖ ^ 2) ^ (-(1 : ℝ)) ≤ 55 * (R : ℝ) := by
  have hpart : freqCube 3 R = (Finset.range (R + 1)).biUnion fun m =>
      (freqCube 3 R).filter fun k => Finset.univ.sup (fun i : Fin 3 => (k i).natAbs) = m := by
    ext k; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, mem_freqCube_iff]
    constructor
    · intro hk
      refine ⟨Finset.univ.sup fun i : Fin 3 => (k i).natAbs, ?_, hk, rfl⟩
      have hsup : Finset.univ.sup (fun i : Fin 3 => (k i).natAbs) ≤ R :=
        Finset.sup_le fun i _ => by
          have := hk i; rw [← Int.natCast_natAbs] at this; exact_mod_cast this
      omega
    · rintro ⟨_, _, hk, _⟩; exact hk
  rw [hpart, Finset.sum_biUnion]
  · calc ∑ m ∈ Finset.range (R + 1),
            ∑ k ∈ (freqCube 3 R).filter (fun k => Finset.univ.sup (fun i : Fin 3 => (k i).natAbs) = m),
              (1 + ‖torusFreq k‖ ^ 2) ^ (-(1 : ℝ))
        ≤ 1 + ∑ m ∈ Finset.Icc 1 R, (54 : ℝ) := by
          rw [show Finset.range (R + 1) = insert 0 (Finset.Icc 1 R) by
            ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
            Finset.sum_insert (by simp)]
          refine add_le_add ?_ (Finset.sum_le_sum fun m hm => ?_)
          · have hsub0 : ((freqCube 3 R).filter fun k =>
                Finset.univ.sup (fun i : Fin 3 => (k i).natAbs) = 0) ⊆ {0} := fun k hk => by
              simp only [Finset.mem_filter, Finset.mem_singleton] at hk ⊢
              funext i
              have := Finset.le_sup (f := fun j : Fin 3 => (k j).natAbs) (Finset.mem_univ i)
              rw [hk.2] at this; exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero this)
            calc _ ≤ ∑ k ∈ ({0} : Finset (Fin 3 → ℤ)), (1 + ‖torusFreq k‖ ^ 2) ^ (-(1 : ℝ)) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub0 fun _ _ _ => by positivity
              _ = 1 := by simp
          · rw [Finset.mem_Icc] at hm
            have hsubm : ((freqCube 3 R).filter fun k =>
                Finset.univ.sup (fun i : Fin 3 => (k i).natAbs) = m) ⊆
                ((freqCube 3 m).filter fun k => ∃ i : Fin 3, (k i).natAbs = m) := fun k hk => by
              simp only [Finset.mem_filter, mem_freqCube_iff] at hk ⊢
              refine ⟨fun i => ?_, ?_⟩
              · have := Finset.le_sup (f := fun j : Fin 3 => (k j).natAbs) (Finset.mem_univ i)
                rw [← Int.natCast_natAbs]; exact_mod_cast (this.trans hk.2.le)
              · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
                  (fun j : Fin 3 => (k j).natAbs)
                exact ⟨i, hi.symm.trans hk.2⟩
            have hterm : ∀ k ∈ (freqCube 3 R).filter
                (fun k => Finset.univ.sup (fun i : Fin 3 => (k i).natAbs) = m),
                (1 + ‖torusFreq k‖ ^ 2) ^ (-(1 : ℝ)) ≤ ((m : ℝ) ^ 2)⁻¹ := fun k hk => by
              simp only [Finset.mem_filter] at hk
              obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
                (fun j : Fin 3 => (k j).natAbs)
              have hki : (k i).natAbs = m := hi.symm.trans hk.2
              have hsq_le : (m : ℝ) ^ 2 ≤ 1 + ‖torusFreq k‖ ^ 2 := by
                have h1 := four_pi_sq_mul_sq_le_norm_torusFreq_sq k i
                have h2 : (m : ℝ) ≤ |2 * Real.pi * (k i : ℝ)| := by
                  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
                  have hki' : |(k i : ℝ)| = (m : ℝ) := by
                    rw [← Int.cast_abs, ← Int.natCast_natAbs, hki]; norm_cast
                  rw [hki']; nlinarith [Real.pi_gt_three]
                have h3 : (m : ℝ) ^ 2 ≤ (2 * Real.pi * (k i : ℝ)) ^ 2 := by
                  simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) h2 2
                linarith
              rw [Real.rpow_neg_one]
              exact inv_anti₀ (pow_pos (by exact_mod_cast hm.1) 2) hsq_le
            have hcard : (((freqCube 3 R).filter fun k =>
                Finset.univ.sup (fun i : Fin 3 => (k i).natAbs) = m).card : ℝ) ≤ 54 * (m : ℝ) ^ 2 := by
              have h1 : (((freqCube 3 R).filter fun k =>
                  Finset.univ.sup (fun i : Fin 3 => (k i).natAbs) = m).card : ℝ) ≤
                  6 * (2 * (m : ℝ) + 1) ^ 2 := by
                exact_mod_cast (Finset.card_le_card hsubm).trans (card_freqCube_shell_le m)
              have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
              nlinarith
            calc _ ≤ ∑ _k ∈ (freqCube 3 R).filter (fun k => Finset.univ.sup (fun i : Fin 3 => (k i).natAbs) = m),
                    ((m : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hterm
              _ = (((freqCube 3 R).filter (fun k => Finset.univ.sup (fun i : Fin 3 => (k i).natAbs) = m)).card : ℝ) *
                    ((m : ℝ) ^ 2)⁻¹ := by simp [Finset.sum_const, nsmul_eq_mul]
              _ ≤ 54 * (m : ℝ) ^ 2 * ((m : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hcard (by positivity)
              _ = 54 := by field_simp [show (m : ℝ) ≠ 0 by exact_mod_cast (by omega : m ≠ 0)]
      _ = 1 + 54 * (R : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 55 * (R : ℝ) := by
          have h1R : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
          linarith
  · intro m₁ _ m₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro k h1 h2; simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

private theorem tsum_high_weight_neg_two_le {R : ℕ} (hR : 1 ≤ R) :
    ∑' k : ↥((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ),
      (1 + ‖torusFreq (k : Fin 3 → ℤ)‖ ^ 2) ^ (-(2 : ℝ)) ≤ 54 / (R : ℝ) := by
  have hsum : Summable fun k : ↥((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ) =>
      (1 + ‖torusFreq (k : Fin 3 → ℤ)‖ ^ 2) ^ (-(2 : ℝ)) :=
    (summable_one_add_norm_torusFreq_sq_rpow_neg (d := 3) (s := 2) (by norm_num)).subtype _
  -- Bound every finite subset `S ⊆ (freqCube 3 R)ᶜ` by shelling up to `M = S.sup`.
  refine Summable.tsum_le_of_sum_le hsum fun S => ?_
  set M : ℕ := S.sup fun k => Finset.univ.sup fun i : Fin 3 => ((k : Fin 3 → ℤ) i).natAbs
  have hsub : S.image Subtype.val ⊆ (Finset.Icc (R + 1) M).biUnion fun m =>
      (freqCube 3 m).filter fun k => ∃ i : Fin 3, (k i).natAbs = m := fun k hk => by
    obtain ⟨⟨k', hk'⟩, hmemS, rfl⟩ := Finset.mem_image.mp hk
    set m : ℕ := Finset.univ.sup fun i : Fin 3 => (k' i).natAbs
    have hm_gt : R + 1 ≤ m := by
      simp only [Set.mem_compl_iff, Finset.mem_coe, mem_freqCube_iff, not_forall, not_le] at hk'
      obtain ⟨i, hi⟩ := hk'
      have h1 : R + 1 ≤ (k' i).natAbs := by
        rw [← Int.natCast_natAbs] at hi; exact_mod_cast hi
      have h2 := Finset.le_sup (f := fun j : Fin 3 => (k' j).natAbs) (Finset.mem_univ i)
      omega
    have hm_le : m ≤ M := Finset.le_sup (f := fun x : ↥((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ) =>
      Finset.univ.sup fun i : Fin 3 => ((x : Fin 3 → ℤ) i).natAbs) hmemS
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, mem_freqCube_iff]
    refine ⟨m, ⟨hm_gt, hm_le⟩, fun i => ?_, ?_⟩
    · rw [← Int.natCast_natAbs]
      exact_mod_cast (Finset.le_sup (f := fun j : Fin 3 => (k' j).natAbs) (Finset.mem_univ i))
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun j : Fin 3 => (k' j).natAbs)
      exact ⟨i, hi.symm⟩
  have hsum_biUnion_le : ∀ (I : Finset ℕ) (g : ℕ → Finset (Fin 3 → ℤ)),
      ∑ k ∈ I.biUnion g, (1 + ‖torusFreq k‖ ^ 2) ^ (-(2 : ℝ)) ≤
        ∑ m ∈ I, ∑ k ∈ g m, (1 + ‖torusFreq k‖ ^ 2) ^ (-(2 : ℝ)) := fun I g => by
    classical
    induction I using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hu := Finset.sum_union_inter (s₁ := g a) (s₂ := s.biUnion g)
        (f := fun k => (1 + ‖torusFreq k‖ ^ 2) ^ (-(2 : ℝ)))
      have hnn : 0 ≤ ∑ k ∈ g a ∩ s.biUnion g, (1 + ‖torusFreq k‖ ^ 2) ^ (-(2 : ℝ)) :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
  calc ∑ k ∈ S, (1 + ‖torusFreq (k : Fin 3 → ℤ)‖ ^ 2) ^ (-(2 : ℝ))
      = ∑ k ∈ S.image Subtype.val, (1 + ‖torusFreq k‖ ^ 2) ^ (-(2 : ℝ)) :=
        (Finset.sum_image (f := fun k : Fin 3 → ℤ => (1 + ‖torusFreq k‖ ^ 2) ^ (-(2 : ℝ)))
          fun _ _ _ _ h => Subtype.ext h).symm
    _ ≤ ∑ k ∈ (Finset.Icc (R + 1) M).biUnion (fun m =>
            (freqCube 3 m).filter fun k => ∃ i : Fin 3, (k i).natAbs = m),
          (1 + ‖torusFreq k‖ ^ 2) ^ (-(2 : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ m ∈ Finset.Icc (R + 1) M,
          ∑ k ∈ (freqCube 3 m).filter (fun k => ∃ i : Fin 3, (k i).natAbs = m),
            (1 + ‖torusFreq k‖ ^ 2) ^ (-(2 : ℝ)) :=
        hsum_biUnion_le _ _
    _ ≤ ∑ m ∈ Finset.Icc (R + 1) M, 54 * ((1 : ℝ) / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [Finset.mem_Icc] at hm
        have hm2 : 2 ≤ m := by omega
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
          have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
          linarith
        have hterm : ∀ k ∈ (freqCube 3 m).filter (fun k => ∃ i : Fin 3, (k i).natAbs = m),
            (1 + ‖torusFreq k‖ ^ 2) ^ (-(2 : ℝ)) ≤ ((m : ℝ) ^ 4)⁻¹ := fun k hk => by
          simp only [Finset.mem_filter] at hk
          obtain ⟨i, hi⟩ := hk.2
          have h1 := four_pi_sq_mul_sq_le_norm_torusFreq_sq k i
          have h2 : (m : ℝ) ≤ |2 * Real.pi * (k i : ℝ)| := by
            rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
            have hki' : |(k i : ℝ)| = (m : ℝ) := by
              rw [← Int.cast_abs, ← Int.natCast_natAbs, hi]; norm_cast
            rw [hki']; nlinarith [Real.pi_gt_three]
          have h3 : (m : ℝ) ^ 2 ≤ 1 + ‖torusFreq k‖ ^ 2 := by
            have : (m : ℝ) ^ 2 ≤ (2 * Real.pi * (k i : ℝ)) ^ 2 := by
              simpa only [sq_abs] using pow_le_pow_left₀ hm_pos.le h2 2
            linarith
          have h4 : (m : ℝ) ^ 4 ≤ (1 + ‖torusFreq k‖ ^ 2) ^ (2 : ℝ) := by
            rw [Real.rpow_two]; nlinarith [pow_le_pow_left₀ (by positivity) h3 2]
          rw [Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity) h4
        have hcard : (((freqCube 3 m).filter fun k => ∃ i : Fin 3, (k i).natAbs = m).card : ℝ) ≤
            54 * (m : ℝ) ^ 2 := by
          have h1 : (((freqCube 3 m).filter fun k => ∃ i : Fin 3, (k i).natAbs = m).card : ℝ) ≤
              6 * (2 * (m : ℝ) + 1) ^ 2 := by exact_mod_cast card_freqCube_shell_le m
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
          nlinarith
        calc _ ≤ 54 * (m : ℝ) ^ 2 * ((m : ℝ) ^ 4)⁻¹ := by
              refine (Finset.sum_le_sum hterm).trans ?_
              simp only [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 54 * ((m : ℝ) ^ 2)⁻¹ := by field_simp [hm_pos.ne']
          _ ≤ 54 * ((1 : ℝ) / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              have hdiff : (1 : ℝ) / ((m : ℝ) - 1) - 1 / (m : ℝ) = ((m : ℝ) * ((m : ℝ) - 1))⁻¹ := by
                field_simp [hm_pos.ne', hm1_pos.ne']; ring
              rw [hdiff]
              exact inv_anti₀ (mul_pos hm_pos hm1_pos) (by nlinarith)
    _ ≤ 54 / (R : ℝ) := by
        by_cases hle : R + 1 ≤ M
        · rw [← Finset.mul_sum]
          have htel : ∀ k : ℕ,
              ∑ m ∈ Finset.Icc (R + 1) (R + 1 + k), ((1 : ℝ) / ((m : ℝ) - 1) - 1 / (m : ℝ)) =
                1 / (R : ℝ) - 1 / ((R + 1 + k : ℕ) : ℝ) := fun k => by
            induction k with
            | zero =>
              simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
              push_cast; ring
            | succ k ih =>
              rw [show R + 1 + (k + 1) = (R + 1 + k) + 1 by omega,
                  Finset.sum_Icc_succ_top (by omega : R + 1 ≤ (R + 1 + k) + 1), ih]
              push_cast; ring
          have hM : M = R + 1 + (M - (R + 1)) := by omega
          rw [hM, htel]
          have hnn : 0 ≤ (1 : ℝ) / ((R + 1 + (M - (R + 1)) : ℕ) : ℝ) := by positivity
          calc 54 * (1 / (R : ℝ) - 1 / ((R + 1 + (M - (R + 1)) : ℕ) : ℝ))
              ≤ 54 * (1 / (R : ℝ)) := by nlinarith
            _ = 54 / (R : ℝ) := by ring
        · have hemp : Finset.Icc (R + 1) M = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
          rw [hemp, Finset.sum_empty]; positivity

/-- **3D Periodic Agmon Inequality** (Wiener `ℓ¹` Fourier form): for every `f ∈ H²(𝕋³)`,
`∑' k, ‖f.coeff k‖ ≤ 20 * ‖f‖_{H¹}^{1/2} * ‖f‖_{H²}^{1/2}`. -/
theorem tsum_norm_coeff_le_agmon (f : PeriodicSobolev 3 2) :
    let f1 : PeriodicSobolev 3 1 := PeriodicSobolev.inclusionCLM (by norm_num : (1 : ℝ) ≤ 2) f
    ∑' k : Fin 3 → ℤ, ‖f.coeff k‖ ≤ 20 * ‖f1‖ ^ (1 / 2 : ℝ) * ‖f‖ ^ (1 / 2 : ℝ) := by
  intro f1
  by_cases hf0 : f = 0
  · subst hf0; simp [f1]
  · have hpos2 : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    have hpos1 : 0 < ‖f1‖ := by
      refine norm_pos_iff.mpr fun h => hf0 (PeriodicSobolev.ext_coeff fun k => ?_)
      have := congrArg (fun g : PeriodicSobolev 3 1 => g.coeff k) h
      simpa [f1] using this
    have h12 : ‖f1‖ ≤ ‖f‖ := PeriodicSobolev.norm_inclusionCLM_le (by norm_num : (1 : ℝ) ≤ 2) f
    set r : ℝ := ‖f‖ / ‖f1‖
    have hr1 : 1 ≤ r := (one_le_div hpos1).mpr h12
    set R : ℕ := ⌊r⌋₊
    have hR1 : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hr1).ne'
    have hR_le : (R : ℝ) ≤ r := Nat.floor_le (by linarith)
    have hR_gt : r ≤ 2 * (R : ℝ) := by
      have h := Nat.lt_floor_add_one r
      have h1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
      linarith
    have hsum := summable_norm_coeff (d := 3) (s := 2) (by norm_num) f
    rw [← hsum.sum_add_tsum_compl (s := freqCube 3 R)]
    have hlow : ∑ k ∈ freqCube 3 R, ‖f.coeff k‖ ≤ Real.sqrt (55 * (R : ℝ)) * ‖f1‖ := by
      have hcs := Real.inner_le_Lp_mul_Lq (freqCube 3 R)
        (fun k => (1 + ‖torusFreq k‖ ^ 2) ^ (-(1 / 2 : ℝ)))
        (fun k => (1 + ‖torusFreq k‖ ^ 2) ^ (1 / 2 : ℝ) * ‖f.coeff k‖)
        Real.HolderConjugate.two_two
      have hL : ∑ k ∈ freqCube 3 R,
          (1 + ‖torusFreq k‖ ^ 2) ^ (-(1 / 2 : ℝ)) *
            ((1 + ‖torusFreq k‖ ^ 2) ^ (1 / 2 : ℝ) * ‖f.coeff k‖) =
          ∑ k ∈ freqCube 3 R, ‖f.coeff k‖ :=
        Finset.sum_congr rfl fun k _ => by
          rw [← mul_assoc, ← Real.rpow_add (one_add_norm_torusFreq_sq_pos k), neg_add_cancel,
              Real.rpow_zero, one_mul]
      have hR1_bd : (∑ k ∈ freqCube 3 R, |(1 + ‖torusFreq k‖ ^ 2) ^ (-(1 / 2 : ℝ))| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
          Real.sqrt (55 * (R : ℝ)) := by
        rw [Real.sqrt_eq_rpow]
        refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) ?_ (by norm_num)
        refine (Finset.sum_congr rfl fun k _ => ?_).le.trans (sum_low_weight_neg_one_le hR1)
        rw [abs_of_nonneg (by positivity), ← Real.rpow_mul (one_add_norm_torusFreq_sq_pos k).le]
        norm_num
      have hR2_bd : (∑ k ∈ freqCube 3 R,
          |(1 + ‖torusFreq k‖ ^ 2) ^ (1 / 2 : ℝ) * ‖f.coeff k‖| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ ‖f1‖ := by
        have hsq : ∑ k ∈ freqCube 3 R,
            |(1 + ‖torusFreq k‖ ^ 2) ^ (1 / 2 : ℝ) * ‖f.coeff k‖| ^ (2 : ℝ) ≤ ‖f1‖ ^ 2 := by
          rw [PeriodicSobolev.norm_sq_eq_tsum]
          refine (Finset.sum_congr rfl fun k _ => ?_).le.trans
            (f1.summable_norm_sq.sum_le_tsum (freqCube 3 R) fun _ _ => by positivity)
          rw [abs_of_nonneg (by positivity), Real.mul_rpow (by positivity) (norm_nonneg _),
              ← Real.rpow_mul (one_add_norm_torusFreq_sq_pos k).le, Real.rpow_two]
          simp [f1]
        have := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast ‖f1‖ 2, ← Real.rpow_mul (norm_nonneg f1),
            show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at this
        exact this
      have h1 := hcs
      rw [hL] at h1
      exact h1.trans (mul_le_mul hR1_bd hR2_bd (by positivity) (Real.sqrt_nonneg _))
    have hhigh : ∑' k : ↥((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ), ‖f.coeff k‖ ≤
        Real.sqrt (54 / (R : ℝ)) * ‖f‖ := by
      have ha_s : Summable fun k : ↥((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ) =>
          ((1 + ‖torusFreq (k : Fin 3 → ℤ)‖ ^ 2) ^ (-(1 : ℝ))) ^ (2 : ℝ) :=
        ((summable_one_add_norm_torusFreq_sq_rpow_neg (d := 3) (s := 2) (by norm_num)).subtype _).congr
          fun k => by rw [← Real.rpow_mul (one_add_norm_torusFreq_sq_pos _).le]; norm_num
      have hb_s : Summable fun k : ↥((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ) =>
          ((1 + ‖torusFreq (k : Fin 3 → ℤ)‖ ^ 2) ^ (1 : ℝ) * ‖f.coeff k‖) ^ (2 : ℝ) :=
        (f.summable_norm_sq.subtype _).congr fun k => by
          rw [Real.mul_rpow (by positivity) (norm_nonneg _),
              ← Real.rpow_mul (one_add_norm_torusFreq_sq_pos _).le, Real.rpow_two]; norm_num
      have hcs := (Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg (p := 2) (q := 2)
        Real.HolderConjugate.two_two (fun _ => by positivity) (fun _ => by positivity) ha_s hb_s).2
      have hL : ∑' k : ↥((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ),
          (1 + ‖torusFreq (k : Fin 3 → ℤ)‖ ^ 2) ^ (-(1 : ℝ)) *
            ((1 + ‖torusFreq (k : Fin 3 → ℤ)‖ ^ 2) ^ (1 : ℝ) * ‖f.coeff k‖) =
          ∑' k : ↥((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ), ‖f.coeff k‖ :=
        tsum_congr fun k => by
          rw [← mul_assoc, ← Real.rpow_add (one_add_norm_torusFreq_sq_pos _), neg_add_cancel,
              Real.rpow_zero, one_mul]
      have hR1_bd : (∑' k : ↥((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ),
          ((1 + ‖torusFreq (k : Fin 3 → ℤ)‖ ^ 2) ^ (-(1 : ℝ))) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
          Real.sqrt (54 / (R : ℝ)) := by
        rw [Real.sqrt_eq_rpow]
        refine Real.rpow_le_rpow (tsum_nonneg fun _ => by positivity) ?_ (by norm_num)
        refine (tsum_congr fun k => by
          rw [← Real.rpow_mul (one_add_norm_torusFreq_sq_pos _).le]; norm_num).le.trans
          (tsum_high_weight_neg_two_le hR1)
      have hR2_bd : (∑' k : ↥((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ),
          ((1 + ‖torusFreq (k : Fin 3 → ℤ)‖ ^ 2) ^ (1 : ℝ) * ‖f.coeff k‖) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ ‖f‖ := by
        have hsq : ∑' k : ↥((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ),
            ((1 + ‖torusFreq (k : Fin 3 → ℤ)‖ ^ 2) ^ (1 : ℝ) * ‖f.coeff k‖) ^ (2 : ℝ) ≤ ‖f‖ ^ 2 := by
          rw [PeriodicSobolev.norm_sq_eq_tsum]
          have hle_sub : ∑' k : ↥((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ),
              (1 + ‖torusFreq (k : Fin 3 → ℤ)‖ ^ 2) ^ (2 : ℝ) * ‖f.coeff k‖ ^ 2 ≤
              ∑' k : Fin 3 → ℤ, (1 + ‖torusFreq k‖ ^ 2) ^ (2 : ℝ) * ‖f.coeff k‖ ^ 2 :=
            Summable.tsum_subtype_le
              (fun k => (1 + ‖torusFreq k‖ ^ 2) ^ (2 : ℝ) * ‖f.coeff k‖ ^ 2)
              ((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ) (fun _ => by positivity) f.summable_norm_sq
          refine (tsum_congr fun k => ?_).le.trans hle_sub
          rw [Real.mul_rpow (by positivity) (norm_nonneg _),
              ← Real.rpow_mul (one_add_norm_torusFreq_sq_pos _).le, Real.rpow_two]; norm_num
        have := Real.rpow_le_rpow (tsum_nonneg fun _ => by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast ‖f‖ 2, ← Real.rpow_mul (norm_nonneg f),
            show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at this
        exact this
      rw [hL] at hcs
      exact hcs.trans (mul_le_mul hR1_bd hR2_bd (by positivity) (Real.sqrt_nonneg _))
    have ht1 : Real.sqrt (55 * (R : ℝ)) * ‖f1‖ ≤ Real.sqrt 55 * ‖f1‖ ^ (1 / 2 : ℝ) * ‖f‖ ^ (1 / 2 : ℝ) := by
      calc Real.sqrt (55 * (R : ℝ)) * ‖f1‖
          ≤ Real.sqrt (55 * r) * ‖f1‖ := by gcongr
        _ = Real.sqrt 55 * (Real.sqrt (‖f‖ / ‖f1‖) * ‖f1‖) := by rw [Real.sqrt_mul (by norm_num)]; ring
        _ = Real.sqrt 55 * ‖f1‖ ^ (1 / 2 : ℝ) * ‖f‖ ^ (1 / 2 : ℝ) := by
            rw [Real.sqrt_div hpos2.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
            have hhalf : ‖f1‖ = ‖f1‖ ^ (1 / 2 : ℝ) * ‖f1‖ ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_add hpos1]; norm_num
            nth_rw 2 [hhalf]
            rw [Real.sqrt_eq_rpow]
            field_simp [(Real.rpow_pos_of_pos hpos1 (1 / 2 : ℝ)).ne']
    have ht2 : Real.sqrt (54 / (R : ℝ)) * ‖f‖ ≤ Real.sqrt 108 * ‖f1‖ ^ (1 / 2 : ℝ) * ‖f‖ ^ (1 / 2 : ℝ) := by
      have hdiv_le : 54 / (R : ℝ) ≤ 108 / r := by
        rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < R)) (by linarith)]
        nlinarith [hR_gt]
      calc Real.sqrt (54 / (R : ℝ)) * ‖f‖
          ≤ Real.sqrt (108 / r) * ‖f‖ := by gcongr
        _ = Real.sqrt 108 * (‖f‖ / Real.sqrt (‖f‖ / ‖f1‖)) := by rw [Real.sqrt_div (by norm_num)]; ring
        _ = Real.sqrt 108 * ‖f1‖ ^ (1 / 2 : ℝ) * ‖f‖ ^ (1 / 2 : ℝ) := by
            rw [Real.sqrt_div hpos2.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
            have hhalf : ‖f‖ = ‖f‖ ^ (1 / 2 : ℝ) * ‖f‖ ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_add hpos2]; norm_num
            nth_rw 1 [hhalf]
            rw [Real.sqrt_eq_rpow]
            field_simp [(Real.rpow_pos_of_pos hpos1 (1 / 2 : ℝ)).ne', (Real.rpow_pos_of_pos hpos2 (1 / 2 : ℝ)).ne']
    have hconst : Real.sqrt 55 + Real.sqrt 108 ≤ 20 := by
      have h1 : Real.sqrt 55 ≤ 8 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have h2 : Real.sqrt 108 ≤ 11 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith
    calc ∑ k ∈ freqCube 3 R, ‖f.coeff k‖ + ∑' k : ↥((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ), ‖f.coeff k‖
        ≤ (Real.sqrt 55 + Real.sqrt 108) * (‖f1‖ ^ (1 / 2 : ℝ) * ‖f‖ ^ (1 / 2 : ℝ)) := by
          linarith [hlow, hhigh, ht1, ht2]
      _ ≤ 20 * (‖f1‖ ^ (1 / 2 : ℝ) * ‖f‖ ^ (1 / 2 : ℝ)) := by gcongr
      _ = 20 * ‖f1‖ ^ (1 / 2 : ℝ) * ‖f‖ ^ (1 / 2 : ℝ) := by ring

/-- **3D Periodic Agmon Inequality** in physical space:
`‖f‖_{L^∞(𝕋³)} ≤ 20 * ‖f‖_{H¹}^{1/2} * ‖f‖_{H²}^{1/2}`. -/
theorem norm_toContinuousMapCLM_le_agmon (f : PeriodicSobolev 3 2) :
    ‖toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) f‖ ≤
      20 * ‖PeriodicSobolev.inclusionCLM (by norm_num : (1 : ℝ) ≤ 2) f‖ ^ (1 / 2 : ℝ) *
        ‖f‖ ^ (1 / 2 : ℝ) := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
  have hhas := hasSum_toContinuousMapCLM_apply (by norm_num : (3 : ℝ) < 2 * 2) f x
  rw [← hhas.tsum_eq]
  refine (norm_tsum_le_tsum_norm ?_).trans ((tsum_congr fun k => ?_).le.trans (tsum_norm_coeff_le_agmon f))
  · exact (summable_norm_coeff (d := 3) (s := 2) (by norm_num) f).congr fun k => by
      simp [UnitAddTorus.mFourier, fourier_apply, norm_prod]
  · simp [UnitAddTorus.mFourier, fourier_apply, norm_prod]

/-! ## Prodi–Serrin Exponents and Trilinear Serrin Convective Estimates -/

/-- Classical Prodi–Serrin scaling relation: `2 ≤ p < ∞`, `3 < q ≤ ∞`, and `2 / p + 3 / q = 1`
(using `ℝ≥0∞` so the endpoint `(p, q) = (2, ⊤)` holds cleanly with `3 / ⊤ = 0`). -/
def IsProdiSerrinPair (p : ℝ) (q : ℝ≥0∞) : Prop :=
  2 ≤ p ∧ (3 : ℝ≥0∞) < q ∧ ENNReal.ofReal (2 / p) + (3 : ℝ≥0∞) / q = 1

theorem isProdiSerrinPair_two_top : IsProdiSerrinPair 2 ⊤ := by
  refine ⟨le_rfl, by simp, ?_⟩
  norm_num [ENNReal.div_top]

theorem isProdiSerrinPair_four_six : IsProdiSerrinPair 4 6 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have h1 : ENNReal.ofReal (2 / 4 : ℝ) = (1 : ℝ≥0∞) / 2 := by
    rw [show (2 / 4 : ℝ) = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num),
        one_div]; norm_num
  rw [h1]
  have h2 : (3 : ℝ≥0∞) / 6 = (1 : ℝ≥0∞) / 2 := by
    rw [show (6 : ℝ≥0∞) = 3 * 2 by norm_num, ENNReal.div_eq_div_iff] <;> norm_num
  rw [h2, ← ENNReal.add_div, show (1 : ℝ≥0∞) + 1 = 2 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]

theorem isProdiSerrinPair_eight_four : IsProdiSerrinPair 8 4 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have h1 : ENNReal.ofReal (2 / 8 : ℝ) = (1 : ℝ≥0∞) / 4 := by
    rw [show (2 / 8 : ℝ) = (4 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num),
        one_div]; norm_num
  rw [h1, ← ENNReal.add_div, show (1 : ℝ≥0∞) + 3 = 4 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]

/-- Interpolation exponent `θ = 3 / q` (`= 0` when `q = ⊤`). -/
def serrinTheta (q : ℝ≥0∞) : ℝ := 3 * (q⁻¹).toReal

theorem serrinTheta_nonneg (q : ℝ≥0∞) : 0 ≤ serrinTheta q := by
  unfold serrinTheta; positivity

theorem serrinTheta_lt_one {p : ℝ} {q : ℝ≥0∞} (hpq : IsProdiSerrinPair p q) :
    serrinTheta q < 1 := by
  unfold serrinTheta
  by_cases hq : q = ⊤
  · subst hq; simp
  · have hq3 : (3 : ℝ) < q.toReal := by
      have := (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hq).mpr hpq.2.1
      simpa using this
    rw [ENNReal.toReal_inv, ← div_eq_mul_inv]
    exact (div_lt_one (by linarith)).mpr hq3

theorem serrin_p_eq {p : ℝ} {q : ℝ≥0∞} (hpq : IsProdiSerrinPair p q) :
    p = 2 / (1 - serrinTheta q) := by
  have hp_pos : 0 < p := by linarith [hpq.1]
  have h1 : 2 / p + serrinTheta q = 1 := by
    unfold serrinTheta
    have hsum := hpq.2.2
    by_cases hq : q = ⊤
    · subst hq
      simp only [ENNReal.div_top, add_zero, ENNReal.inv_top, ENNReal.toReal_zero, mul_zero] at hsum ⊢
      exact (ENNReal.ofReal_eq_one.mp hsum)
    · have hq_ne0 : q ≠ 0 := (lt_trans (by norm_num) hpq.2.1).ne'
      have hdiv : (3 : ℝ≥0∞) / q = ENNReal.ofReal (3 * (q⁻¹).toReal) := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hq_ne0)]
        simp [ENNReal.ofReal_ofNat]
      rw [hdiv, ← ENNReal.ofReal_add (by positivity) (by positivity)] at hsum
      exact ENNReal.ofReal_eq_one.mp hsum
  have hsub : 1 - serrinTheta q = 2 / p := by linarith
  rw [hsub]; field_simp [hp_pos.ne']

/-- Prodi–Serrin `L^p(0, T; L^q(𝕋³)³)` finiteness condition `∫⁻_{[0,T)} ‖u(t)‖_{L^q}^p dt < ∞`. -/
def HasProdiSerrinNorm (p : ℝ) (q : ℝ≥0∞) (T : ℝ) (u : ℝ → PeriodicSobolevVec 3 0) : Prop :=
  ∫⁻ t in Ico (0 : ℝ) T, (velELqNorm q (u t)) ^ p < ⊤

/-- Explicit constant in the 3D periodic Serrin trilinear estimate. -/
def serrinConst (q : ℝ≥0∞) : ℝ :=
  9 * sobolevL6GradConst ^ serrinTheta q

theorem serrinConst_pos (q : ℝ≥0∞) : 0 < serrinConst q := by
  unfold serrinConst; have := sobolevL6GradConst_pos; positivity

/-- Explicit constant after applying Young's inequality with absorption weight `ε > 0`. -/
def serrinYoungConst (p : ℝ) (q : ℝ≥0∞) (ε : ℝ) : ℝ :=
  let w₁ : ℝ := (1 + serrinTheta q) / 2
  let w₂ : ℝ := 1 / p
  w₂ * (w₁ / ε) ^ (w₁ / w₂) * (serrinConst q) ^ p

theorem serrinYoungConst_pos {p : ℝ} {q : ℝ≥0∞} (hpq : IsProdiSerrinPair p q)
    {ε : ℝ} (hε : 0 < ε) : 0 < serrinYoungConst p q ε := by
  unfold serrinYoungConst
  have hp : 0 < p := by linarith [hpq.1]
  have hθ := serrinTheta_nonneg q
  have hC := serrinConst_pos q
  positivity

/-- Core weighted Young inequality unifying all Prodi–Serrin pairs including `(2, ⊤)`. -/
theorem serrin_young_absorb {p : ℝ} {q : ℝ≥0∞} (hpq : IsProdiSerrinPair p q)
    {ε A B D : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    serrinConst q * A * B ^ (1 - serrinTheta q) * D ^ (1 + serrinTheta q) ≤
      ε * D ^ 2 + serrinYoungConst p q ε * A ^ p * B ^ 2 := by
  set θ : ℝ := serrinTheta q
  have hθ0 : 0 ≤ θ := serrinTheta_nonneg q
  have hθ1 : θ < 1 := serrinTheta_lt_one hpq
  have hp_eq : p = 2 / (1 - θ) := serrin_p_eq hpq
  have hp_pos : 0 < p := by linarith [hpq.1]
  set w₁ : ℝ := (1 + θ) / 2
  set w₂ : ℝ := 1 / p
  have hw₁ : 0 < w₁ := by positivity
  have hw₂ : 0 < w₂ := by positivity
  have hw_sum : w₁ + w₂ = 1 := by
    dsimp only [w₁, w₂]; rw [hp_eq]; field_simp [(sub_pos.mpr hθ1).ne']; ring
  set X : ℝ := (ε / w₁) * D ^ 2
  set Y : ℝ := (w₁ / ε) ^ (w₁ / w₂) * (serrinConst q) ^ p * A ^ p * B ^ 2
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by have := serrinConst_pos q; positivity
  have ham := Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le hX hY hw_sum
  have hL : X ^ w₁ * Y ^ w₂ = serrinConst q * A * B ^ (1 - θ) * D ^ (1 + θ) := by
    have hp_w₂ : p * w₂ = 1 := by dsimp only [w₂]; field_simp [hp_pos.ne']
    have h2w₁ : (2 : ℝ) * w₁ = 1 + θ := by dsimp only [w₁]; ring
    have h2w₂ : (2 : ℝ) * w₂ = 1 - θ := by dsimp only [w₂]; rw [hp_eq]; field_simp [(sub_pos.mpr hθ1).ne']
    have hw_div : (w₁ / w₂) * w₂ = w₁ := div_mul_cancel₀ w₁ hw₂.ne'
    have hC := serrinConst_pos q
    dsimp only [X, Y]
    rw [Real.mul_rpow (by positivity) (sq_nonneg D),
        Real.mul_rpow (by positivity) (sq_nonneg B),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hA p),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hC.le p),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul hC.le,
        ← Real.rpow_mul hA,
        ← Real.rpow_natCast D 2, ← Real.rpow_mul hD,
        ← Real.rpow_natCast B 2, ← Real.rpow_mul hB,
        show ((2 : ℕ) : ℝ) = 2 by norm_num,
        hw_div, hp_w₂, h2w₁, h2w₂, Real.rpow_one, Real.rpow_one]
    have hcancel : (ε / w₁) ^ w₁ * (w₁ / ε) ^ w₁ = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      have : (ε / w₁) * (w₁ / ε) = 1 := by field_simp [hε.ne', hw₁.ne']
      rw [this, Real.one_rpow]
    calc (ε / w₁) ^ w₁ * D ^ (1 + θ) * ((w₁ / ε) ^ w₁ * serrinConst q * A * B ^ (1 - θ))
        = ((ε / w₁) ^ w₁ * (w₁ / ε) ^ w₁) * (serrinConst q * A * B ^ (1 - θ) * D ^ (1 + θ)) := by ring
      _ = _ := by rw [hcancel, one_mul]
  have hR : w₁ * X + w₂ * Y = ε * D ^ 2 + serrinYoungConst p q ε * A ^ p * B ^ 2 := by
    dsimp only [X, Y, serrinYoungConst, w₁, w₂, θ]
    have h1θ : 1 + serrinTheta q ≠ 0 := by linarith
    field_simp [hw₁.ne', h1θ]
  linarith [ham, hL, hR]

/-- Three-factor Hölder inequality on a probability space `𝕋³` for `1/q + 1/s + 1/2 = 1`. -/
private theorem integral_mul_three_le_holder {p : ℝ} {q : ℝ≥0∞} (hpq : IsProdiSerrinPair p q)
    {f g h : UnitAddTorus (Fin 3) → ℝ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (hh : AEStronglyMeasurable h volume)
    (hf_fin : eLpNorm f q volume ≠ ⊤) :
    let θ : ℝ := serrinTheta q
    let s : ℝ := 2 / (1 - 2 * θ / 3)
    ∫⁻ x : UnitAddTorus (Fin 3), ‖f x‖ₑ * ‖g x‖ₑ * ‖h x‖ₑ ≤
      eLpNorm f q volume * eLpNorm g (ENNReal.ofReal s) volume * eLpNorm h 2 volume := by
  intro θ s
  by_cases hq : q = ⊤
  · subst hq
    have hθ0 : θ = 0 := by simp [θ, serrinTheta]
    have hs2 : ENNReal.ofReal s = 2 := by dsimp only [s]; rw [hθ0]; norm_num
    rw [hs2]
    have hbd : ∀ᵐ x ∂volume, ‖f x‖ₑ ≤ eLpNorm f ⊤ volume := by
      rw [eLpNorm_exponent_top hf]; exact ae_le_eLpNormEssSup
    calc ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ * ‖h x‖ₑ
        ≤ ∫⁻ x, eLpNorm f ⊤ volume * (‖g x‖ₑ * ‖h x‖ₑ) :=
          lintegral_mono_ae (hbd.mono fun x hx => by rw [mul_assoc]; exact mul_le_mul_left hx _)
      _ = eLpNorm f ⊤ volume * ∫⁻ x, ‖g x‖ₑ * ‖h x‖ₑ := lintegral_const_mul' _ _ hf_fin
      _ ≤ eLpNorm f ⊤ volume * (eLpNorm g 2 volume * eLpNorm h 2 volume) := by
          refine mul_le_mul_right ?_ _
          have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
            hg.enorm hh.enorm
          simpa only [Pi.mul_apply,
            eLpNorm_eq_lintegral_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top hg,
            eLpNorm_eq_lintegral_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top hh,
            ENNReal.toReal_ofNat, one_div] using hcs
      _ = eLpNorm f ⊤ volume * eLpNorm g 2 volume * eLpNorm h 2 volume := by ring
  · have hθ_pos : 0 < θ := by
      unfold θ serrinTheta
      have hq_pos : 0 < (q⁻¹).toReal :=
        ENNReal.toReal_pos (ENNReal.inv_pos.mpr hq).ne'
          (ENNReal.inv_ne_top.mpr (lt_trans (by norm_num) hpq.2.1).ne')
      positivity
    have hθ1 : θ < 1 := serrinTheta_lt_one hpq
    have hq_real : 3 < q.toReal := by
      have := (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hq).mpr hpq.2.1
      simpa using this
    have hθ_eq : θ = 3 / q.toReal := by
      dsimp only [θ, serrinTheta]; rw [ENNReal.toReal_inv, div_eq_mul_inv]
    have hq_eq : ENNReal.ofReal q.toReal = q := ENNReal.ofReal_toReal hq
    have hs_pos : 0 < s := div_pos (by norm_num) (by linarith)
    have hconj1 : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
    have hconj2 : (q.toReal / 2).HolderConjugate (s / 2) := by
      rw [Real.holderConjugate_iff]
      have hinv : (q.toReal / 2)⁻¹ + (s / 2)⁻¹ = 1 := by
        dsimp only [s]; rw [hθ_eq]; field_simp [(by linarith : q.toReal ≠ 0)]; ring
      exact ⟨(one_lt_div (by norm_num)).mpr (by linarith), hinv⟩
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj1 (hf.enorm.mul hg.enorm) hh.enorm
    have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj2
      (hf.enorm.pow_const (2 : ℝ)) (hg.enorm.pow_const (2 : ℝ))
    have hfg : (∫⁻ x, (‖f x‖ₑ * ‖g x‖ₑ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
        eLpNorm f q volume * eLpNorm g (ENNReal.ofReal s) volume := by
      have hrew : (fun x => (‖f x‖ₑ * ‖g x‖ₑ) ^ (2 : ℝ)) = fun x => ‖f x‖ₑ ^ (2 : ℝ) * ‖g x‖ₑ ^ (2 : ℝ) :=
        funext fun x => ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      rw [hrew]
      refine (ENNReal.rpow_le_rpow h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      have hp1 : (fun x => (‖f x‖ₑ ^ (2 : ℝ)) ^ (q.toReal / 2)) = fun x => ‖f x‖ₑ ^ q.toReal :=
        funext fun x => by rw [← ENNReal.rpow_mul]; ring_nf
      have hp2 : (fun x => (‖g x‖ₑ ^ (2 : ℝ)) ^ (s / 2)) = fun x => ‖g x‖ₑ ^ s :=
        funext fun x => by rw [← ENNReal.rpow_mul]; ring_nf
      rw [hp1, hp2,
          show 1 / (q.toReal / 2) * (1 / 2 : ℝ) = 1 / q.toReal by field_simp [(by linarith : q.toReal ≠ 0)],
          show 1 / (s / 2) * (1 / 2 : ℝ) = 1 / s by field_simp [hs_pos.ne']]
      rw [← hq_eq,
          eLpNorm_eq_lintegral_rpow (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top hf,
          eLpNorm_eq_lintegral_rpow (ENNReal.ofReal_pos.mpr hs_pos).ne' ENNReal.ofReal_ne_top hg,
          ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hs_pos.le]
    calc ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ * ‖h x‖ₑ
        ≤ (∫⁻ x, (‖f x‖ₑ * ‖g x‖ₑ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
            (∫⁻ x, ‖h x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
          change ∫⁻ a, (‖f a‖ₑ * ‖g a‖ₑ) * ‖h a‖ₑ ≤ _
          simpa only [Pi.mul_apply, one_div] using h1
      _ ≤ (eLpNorm f q volume * eLpNorm g (ENNReal.ofReal s) volume) * eLpNorm h 2 volume := by
          refine mul_le_mul_left hfg _ |>.trans_eq ?_
          rw [eLpNorm_eq_lintegral_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top hh]
          simp [one_div]

private theorem meanZero_part (w : PeriodicSobolevVec 3 3) :
    ∃ w₀ : PeriodicSobolevVec 3 3,
      (∀ i : Fin 3, (w₀ i).coeff 0 = 0) ∧
      (∀ i : Fin 3, ∀ k ≠ 0, (w₀ i).coeff k = (w i).coeff k) ∧
      (IsRealVec w → IsRealVec w₀) ∧
      ‖inclusionVec (by norm_num : (0 : ℝ) ≤ 3) w₀‖ ≤ ‖inclusionVec (by norm_num : (0 : ℝ) ≤ 3) w‖ ∧
      gradNormSq (inclusionVec (by norm_num : (0 : ℝ) ≤ 3) w₀) =
        gradNormSq (inclusionVec (by norm_num : (0 : ℝ) ≤ 3) w) ∧
      (∀ j i : Fin 3, partialDerivH3 j (w₀ i) = partialDerivH3 j (w i)) := by
  let w₀ : PeriodicSobolevVec 3 3 := WithLp.toLp 2 fun i : Fin 3 =>
    PeriodicSobolev.ofCoeff 3 (fun k => if k = 0 then 0 else (w i).coeff k) <|
      (PeriodicSobolev.memℓp_weighted_iff 3 _).mpr <|
        Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => by
          by_cases hk : k = 0 <;> simp [hk]) (w i).summable_norm_sq
  refine ⟨w₀, fun i => by simp [w₀], fun i k hk => by simp [w₀, hk], ?_, ?_, ?_, ?_⟩
  · intro hr i k
    simp only [w₀, PeriodicSobolev.coeff_ofCoeff]
    by_cases hk : k = 0
    · simp [hk]
    · have hk' : -k ≠ 0 := neg_ne_zero.mpr hk
      simp [hk, hk', hr i k]
  · have hsq : ‖inclusionVec (by norm_num : (0 : ℝ) ≤ 3) w₀‖ ^ 2 ≤
        ‖inclusionVec (by norm_num : (0 : ℝ) ≤ 3) w‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [PeriodicSobolev.norm_sq_eq_tsum, PeriodicSobolev.norm_sq_eq_tsum]
      refine Summable.tsum_le_tsum (fun k => ?_)
        (inclusionVec (by norm_num : (0 : ℝ) ≤ 3) w₀ i).summable_norm_sq
        (inclusionVec (by norm_num : (0 : ℝ) ≤ 3) w i).summable_norm_sq
      simp only [w₀, coeff_inclusionVec, PeriodicSobolev.coeff_ofCoeff]
      by_cases hk : k = 0 <;> simp [hk]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  · unfold gradNormSq
    refine tsum_congr fun k => ?_
    by_cases hk : k = 0
    · simp [hk]
    · congr 1; refine Finset.sum_congr rfl fun i _ => by simp [w₀, hk]
  · intro j i; apply PeriodicSobolev.ext_coeff; intro k
    simp only [w₀, coeff_partialDerivH3, PeriodicSobolev.coeff_ofCoeff]
    by_cases hk : k = 0 <;> simp [hk]

private theorem ofReal_abs_sum_sum_mul3_le {α β : Type*} (s : Finset α) (t : Finset β)
    (a b c : α → β → ℝ) :
    ‖∑ i ∈ s, ∑ j ∈ t, a i j * b i j * c i j‖ₑ ≤
      ∑ i ∈ s, ∑ j ∈ t, ‖a i j‖ₑ * ‖b i j‖ₑ * ‖c i j‖ₑ := by
  rw [← ofReal_norm, Real.norm_eq_abs]
  calc ENNReal.ofReal |∑ i ∈ s, ∑ j ∈ t, a i j * b i j * c i j|
      ≤ ENNReal.ofReal (∑ i ∈ s, ∑ j ∈ t, |a i j * b i j * c i j|) :=
        ENNReal.ofReal_le_ofReal <| (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ i ∈ s, ∑ j ∈ t, ENNReal.ofReal |a i j * b i j * c i j| := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _]
        exact Finset.sum_congr rfl fun _ _ => ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _
    _ = ∑ i ∈ s, ∑ j ∈ t, ‖a i j‖ₑ * ‖b i j‖ₑ * ‖c i j‖ₑ := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [abs_mul, abs_mul, ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
            ENNReal.ofReal_mul (abs_nonneg _)]
        simp only [← Real.norm_eq_abs, ofReal_norm]

private theorem norm_partialDerivH1_le_sqrt_grad {v : PeriodicSobolevVec 3 1} (i j : Fin 3) :
    ‖partialDerivH1 j (v i)‖ ≤ Real.sqrt (gradNormSq (inclusionVec (by norm_num : (0 : ℝ) ≤ 1) v)) :=
  Real.le_sqrt_of_sq_le <| by
    rw [gradNormSq_eq_sum_partialDeriv v]
    have h1 := Finset.single_le_sum (f := fun l : Fin 3 => ‖partialDerivH1 l (v i)‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun m : Fin 3 => ∑ l : Fin 3, ‖partialDerivH1 l (v m)‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact h1.trans h2

private theorem eLpNorm_comp_le_velELqNorm {q : ℝ≥0∞} (u : PeriodicSobolevVec 3 0) (j : Fin 3) :
    eLpNorm (fun x : UnitAddTorus (Fin 3) => (toL2VecEquiv 3 u j x).re) q volume ≤
      velELqNorm q u :=
  eLpNorm_mono (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) fun x => by
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (PiLp.norm_apply_le (WithLp.toLp 2 fun i : Fin 3 => toL2VecEquiv 3 u i x) j)

/-- **3D Periodic Serrin Trilinear Convective Estimate**: for every Prodi–Serrin pair `(p, q)`
(`2 ≤ p < ∞`, `3 < q ≤ ∞`, `2/p + 3/q = 1`), real divergence-free `u ∈ L²(𝕋³)³` with finite
`L^q` norm, real `v ∈ H¹(𝕋³)³`, and *arbitrary* real `w ∈ H³(𝕋³)³` (no mean-zero assumption
needed),
`|b_div(u, v, w)| ≤ serrinConst q * ‖u‖_{L^q} * ‖∇ v‖_{L²} * ‖∇ w‖_{L²}^{3/q} * ‖w‖_{L²}^{1 - 3/q}`. -/
theorem abs_convectiveTrilinDiv_serrin_le {p : ℝ} {q : ℝ≥0∞} (hpq : IsProdiSerrinPair p q)
    {u : PeriodicSobolevVec 3 0} (hu_real : IsRealVec u) (hu_div : IsDivFree u)
    (hu_fin : velELqNorm q u ≠ ⊤)
    {v : PeriodicSobolevVec 3 1} (hv_real : IsRealVec v)
    {w : PeriodicSobolevVec 3 3} (hw_real : IsRealVec w) :
    let h01 : (0 : ℝ) ≤ 1 := by norm_num
    let h03 : (0 : ℝ) ≤ 3 := by norm_num
    let θ : ℝ := serrinTheta q
    |convectiveTrilinDiv u (inclusionVec h01 v) w| ≤
      serrinConst q * (velELqNorm q u).toReal *
        Real.sqrt (gradNormSq (inclusionVec h01 v)) *
        Real.sqrt (gradNormSq (inclusionVec h03 w)) ^ θ *
        ‖inclusionVec h03 w‖ ^ (1 - θ) := by
  intro h01 h03 θ
  obtain ⟨w₀, hw₀_mean, _, hw₀_real, hw₀_l2, hw₀_grad, hw₀_pd⟩ := meanZero_part w
  have hw₀_r := hw₀_real hw_real
  -- Subtracting the spatial mean leaves `b_div(u, v, w)` unchanged.
  have hsame : convectiveTrilinDiv u (inclusionVec h01 v) w =
      convectiveTrilinDiv u (inclusionVec h01 v) w₀ := by
    unfold convectiveTrilinDiv
    exact congrArg Complex.re <| Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by rw [hw₀_pd j i]
  rw [hsame]
  -- Skew-symmetry puts the derivative on `v`: `b(u, v, w₀) = -b(u, w₀, v)`.
  -- Directly compute `b_div(u, v, w₀) = ∫ ∑ u_j w₀_i ∂_j v_i` via Fourier cutoff on `v`!
  have hskew_v : convectiveTrilinDiv u (inclusionVec h01 v) w₀ =
      ∫ x : UnitAddTorus (Fin 3), ∑ i : Fin 3, ∑ j : Fin 3,
        (toL2VecEquiv 3 u j x).re *
          (toL2VecEquiv 3 (inclusionVec h03 w₀) i x).re *
          (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (v i)) x).re := by
    let vN : ℕ → PeriodicSobolevVec 3 3 := fun N => WithLp.toLp 2 fun i => freqCutoffCLM 1 3 N (v i)
    have hL : Tendsto (fun N => convectiveTrilinDiv u (inclusionVec h03 (vN N)) w₀) atTop
        (𝓝 (convectiveTrilinDiv u (inclusionVec h01 v) w₀)) := by
      have hv_lim : Tendsto (fun N => inclusionVec h03 (vN N)) atTop (𝓝 (inclusionVec h01 v)) := by
        refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
        have hi : ∀ i : Fin 3, Tendsto (fun N => ‖inclusionVec h03 (vN N) i - inclusionVec h01 v i‖ ^ 2) atTop (𝓝 0) := fun i => by
          have hsum := (inclusionVec h01 v i).summable_norm_sq
          rw [Metric.tendsto_atTop]; intro ε hε
          obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_sum_freqCube_of_summable hsum) ε hε
          refine ⟨N₀, fun N hN => ?_⟩
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _), PeriodicSobolev.norm_sq_eq_tsum]
          have hsp := hsum.sum_add_tsum_compl (s := freqCube 3 N)
          have heq : ∑' k, (1 + ‖torusFreq k‖ ^ 2) ^ (0 : ℝ) * ‖(inclusionVec h03 (vN N) i - inclusionVec h01 v i).coeff k‖ ^ 2 =
              ∑' k : ↥((freqCube 3 N : Set (Fin 3 → ℤ))ᶜ),
                (1 + ‖torusFreq (k : Fin 3 → ℤ)‖ ^ 2) ^ (0 : ℝ) * ‖(inclusionVec h01 v i).coeff k‖ ^ 2 := by
            rw [tsum_subtype ((freqCube 3 N : Set (Fin 3 → ℤ))ᶜ)
              (fun k => (1 + ‖torusFreq k‖ ^ 2) ^ (0 : ℝ) * ‖(inclusionVec h01 v i).coeff k‖ ^ 2)]
            refine tsum_congr fun k => ?_
            by_cases hk : k ∈ freqCube 3 N <;> simp [vN, hk, Set.indicator_of_mem, Set.indicator_of_notMem]
          rw [heq]; have hd := hN₀ N hN; rw [Real.dist_eq, ← PeriodicSobolev.norm_sq_eq_tsum, abs_lt] at hd
          rw [← PeriodicSobolev.norm_sq_eq_tsum] at hsp; linarith [hsp, hd.1]
        have hsq : Tendsto (fun N => ‖inclusionVec h03 (vN N) - inclusionVec h01 v‖ ^ 2) atTop (𝓝 0) := by
          simpa [PiLp.norm_sq_eq_of_L2] using tendsto_finsetSum Finset.univ fun i _ => hi i
        simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using (Real.continuous_sqrt.tendsto 0).comp hsq
      rw [Metric.tendsto_atTop]; intro ε hε
      have hcb := (tendsto_iff_norm_sub_tendsto_zero.mp hv_lim).const_mul (9 * sobolevEmbedConst 3 2 * ‖u‖ * ‖w₀‖)
      simp only [mul_zero] at hcb
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hcb ε hε
      refine ⟨N₀, fun N hN => ?_⟩
      rw [Real.dist_eq, ← convectiveTrilinDiv_sub_mid]
      have h1 := hN₀ N hN
      have hse_nn : 0 ≤ sobolevEmbedConst 3 2 := sobolevEmbedConst_nonneg 3 2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      have h2 := abs_convectiveTrilinDiv_le u (inclusionVec h03 (vN N) - inclusionVec h01 v) w₀
      exact lt_of_le_of_lt (by nlinarith [h2, hse_nn, norm_nonneg u, norm_nonneg w₀, norm_nonneg (inclusionVec h03 (vN N) - inclusionVec h01 v)]) h1
    have hR : Tendsto (fun N => ∫ x : UnitAddTorus (Fin 3), ∑ i : Fin 3, ∑ j : Fin 3,
          (toL2VecEquiv 3 u j x).re * (toL2VecEquiv 3 (inclusionVec h03 w₀) i x).re *
            (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (inclusionVec (by norm_num : (1 : ℝ) ≤ 3) (vN N) i)) x).re)
        atTop (𝓝 (∫ x : UnitAddTorus (Fin 3), ∑ i : Fin 3, ∑ j : Fin 3,
          (toL2VecEquiv 3 u j x).re * (toL2VecEquiv 3 (inclusionVec h03 w₀) i x).re *
            (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (v i)) x).re)) := by
      -- Since `w₀ ∈ H³ ↪ L^∞` and `u ∈ L²`, `u_j * w₀_i ∈ L²`, so `L²` convergence of `∂_j v_N → ∂_j v` suffices!
      have hpd_lim : ∀ i j : Fin 3,
          Tendsto (fun N => partialDerivH1 j (inclusionVec (by norm_num : (1 : ℝ) ≤ 3) (vN N) i))
            atTop (𝓝 (partialDerivH1 j (v i))) := fun i j => by
        have hsum := (partialDerivH1 j (v i)).summable_norm_sq
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_sum_freqCube_of_summable hsum) (ε ^ 2) (sq_pos_of_pos hε)
        refine ⟨N₀, fun N hN => ?_⟩
        rw [dist_eq_norm]
        have hsq : ‖partialDerivH1 j (inclusionVec (by norm_num : (1 : ℝ) ≤ 3) (vN N) i) - partialDerivH1 j (v i)‖ ^ 2 < ε ^ 2 := by
          rw [PeriodicSobolev.norm_sq_eq_tsum]
          have hsp := hsum.sum_add_tsum_compl (s := freqCube 3 N)
          have heq : ∑' k, (1 + ‖torusFreq k‖ ^ 2) ^ (0 : ℝ) *
                ‖(partialDerivH1 j (inclusionVec (by norm_num : (1 : ℝ) ≤ 3) (vN N) i) - partialDerivH1 j (v i)).coeff k‖ ^ 2 =
              ∑' k : ↥((freqCube 3 N : Set (Fin 3 → ℤ))ᶜ),
                (1 + ‖torusFreq (k : Fin 3 → ℤ)‖ ^ 2) ^ (0 : ℝ) * ‖(partialDerivH1 j (v i)).coeff k‖ ^ 2 := by
            rw [tsum_subtype ((freqCube 3 N : Set (Fin 3 → ℤ))ᶜ)
              (fun k => (1 + ‖torusFreq k‖ ^ 2) ^ (0 : ℝ) * ‖(partialDerivH1 j (v i)).coeff k‖ ^ 2)]
            refine tsum_congr fun k => ?_
            by_cases hk : k ∈ freqCube 3 N <;>
              simp [vN, hk, coeff_partialDerivH1, Set.indicator_of_mem, Set.indicator_of_notMem]
          rw [heq]; have hd := hN₀ N hN; rw [Real.dist_eq, ← PeriodicSobolev.norm_sq_eq_tsum, abs_lt] at hd
          rw [← PeriodicSobolev.norm_sq_eq_tsum] at hsp; linarith [hsp, hd.1]
        nlinarith [norm_nonneg (partialDerivH1 j (inclusionVec (by norm_num : (1 : ℝ) ≤ 3) (vN N) i) - partialDerivH1 j (v i))]
      have hterm_lim : ∀ i j : Fin 3,
          Tendsto (fun N => ∫ x : UnitAddTorus (Fin 3),
            (toL2VecEquiv 3 u j x).re * (toL2VecEquiv 3 (inclusionVec h03 w₀) i x).re *
              (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (inclusionVec (by norm_num : (1 : ℝ) ≤ 3) (vN N) i)) x).re)
          atTop (𝓝 (∫ x : UnitAddTorus (Fin 3),
            (toL2VecEquiv 3 u j x).re * (toL2VecEquiv 3 (inclusionVec h03 w₀) i x).re *
              (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (v i)) x).re)) := fun i j => by
        rw [Metric.tendsto_atTop]; intro ε hε
        set M : ℝ := linfNormVec (by norm_num : (3 : ℝ) < 2 * 3) w₀
        have hM_nn : 0 ≤ M := linfNormVec_nonneg _ _
        have hcb := (tendsto_iff_norm_sub_tendsto_zero.mp (hpd_lim i j)).const_mul (‖u j‖ * M)
        simp only [mul_zero] at hcb
        obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hcb ε hε
        refine ⟨N₀, fun N hN => ?_⟩
        rw [Real.dist_eq]
        have hw_ae : ∀ᵐ x ∂volume, |(toL2VecEquiv 3 (inclusionVec h03 w₀) i x).re| ≤ M := by
          have h1 := ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ)
            (toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 3) (w₀ i))
          rw [toLp_toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 3) (w₀ i)] at h1
          exact h1.mono fun x hx => (Complex.abs_re_le_norm _).trans
            (by rw [show toL2VecEquiv 3 (inclusionVec h03 w₀) i x = toContinuousMapCLM _ (w₀ i) x from hx]
                exact norm_apply_le_linfNormVec _ w₀ x i)
        have hint : ∀ f : PeriodicSobolev 3 0,
            Integrable (fun x => (toL2VecEquiv 3 u j x).re * (toL2VecEquiv 3 (inclusionVec h03 w₀) i x).re *
              (PeriodicSobolev.toL2Equiv 3 f x).re) volume := fun f => by
          have hfg := (Lp.memLp (toL2VecEquiv 3 u j)).integrable_mul (Lp.memLp (PeriodicSobolev.toL2Equiv 3 f))
          refine (hfg.norm.mul_const M).mono'
            ((((Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).mul
              (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))).mul
              (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))))
            (by
              filter_upwards [hw_ae] with x hx
              rw [norm_mul, norm_mul, Pi.mul_apply, norm_mul]
              calc ‖(toL2VecEquiv 3 u j x).re‖ * ‖(toL2VecEquiv 3 (inclusionVec h03 w₀) i x).re‖ *
                      ‖(PeriodicSobolev.toL2Equiv 3 f x).re‖
                  ≤ ‖toL2VecEquiv 3 u j x‖ * M * ‖PeriodicSobolev.toL2Equiv 3 f x‖ :=
                    mul_le_mul (mul_le_mul (Complex.abs_re_le_norm _) hx (abs_nonneg _) (norm_nonneg _))
                      (Complex.abs_re_le_norm _) (abs_nonneg _) (by positivity)
                _ = ‖toL2VecEquiv 3 u j x‖ * ‖PeriodicSobolev.toL2Equiv 3 f x‖ * M := by ring)
        rw [← integral_sub (hint _) (hint _)]
        let diff := partialDerivH1 j (inclusionVec (by norm_num : (1 : ℝ) ≤ 3) (vN N) i) - partialDerivH1 j (v i)
        have hdiff_ae : ∀ᵐ x ∂volume,
            (toL2VecEquiv 3 u j x).re * (toL2VecEquiv 3 (inclusionVec h03 w₀) i x).re *
              (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (inclusionVec (by norm_num : (1 : ℝ) ≤ 3) (vN N) i)) x).re -
            (toL2VecEquiv 3 u j x).re * (toL2VecEquiv 3 (inclusionVec h03 w₀) i x).re *
              (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (v i)) x).re =
            (toL2VecEquiv 3 u j x).re * (toL2VecEquiv 3 (inclusionVec h03 w₀) i x).re *
              (PeriodicSobolev.toL2Equiv 3 diff x).re := by
          have hd : ∀ᵐ x ∂volume, PeriodicSobolev.toL2Equiv 3 diff x =
              PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (inclusionVec (by norm_num : (1 : ℝ) ≤ 3) (vN N) i)) x -
              PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (v i)) x := by
            rw [map_sub]; exact Lp.coeFn_sub _ _
          exact hd.mono fun x hx => by rw [hx, Complex.sub_re]; ring
        have hle_bd : |∫ x, (toL2VecEquiv 3 u j x).re * (toL2VecEquiv 3 (inclusionVec h03 w₀) i x).re *
              (PeriodicSobolev.toL2Equiv 3 diff x).re| ≤ ‖u j‖ * M * ‖diff‖ := by
          refine abs_integral_le_integral_abs.trans ?_
          have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
            Real.HolderConjugate.two_two
            (ae_of_all _ fun x => norm_nonneg (toL2VecEquiv 3 u j x))
            (ae_of_all _ fun x => norm_nonneg (PeriodicSobolev.toL2Equiv 3 diff x))
            (by simpa only [ENNReal.ofReal_ofNat] using (Lp.memLp (toL2VecEquiv 3 u j)).norm)
            (by simpa only [ENNReal.ofReal_ofNat] using (Lp.memLp (PeriodicSobolev.toL2Equiv 3 diff)).norm)
          have hR1 : (∫ x, ‖toL2VecEquiv 3 u j x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ‖u j‖ := by
            have h : ∫⁻ x, ENNReal.ofReal (‖toL2VecEquiv 3 u j x‖ ^ 2) = ENNReal.ofReal (‖u j‖ ^ 2) := by
              have h0 := lintegral_norm_sq_toL2 (u j)
              simp_rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
                Real.rpow_two] at h0
              exact h0
            rw [← ofReal_integral_eq_lintegral_ofReal
              ((Lp.memLp (toL2VecEquiv 3 u j)).norm.integrable_sq) (ae_of_all _ fun _ => sq_nonneg _)] at h
            have heq := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).mp h
            simp only [Real.rpow_two]; rw [heq, ← Real.rpow_natCast ‖u j‖ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
          have hR2 : (∫ x, ‖PeriodicSobolev.toL2Equiv 3 diff x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ‖diff‖ := by
            have h := lintegral_norm_sq_toL2 diff
            simp_rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
              Real.rpow_two] at h
            rw [← ofReal_integral_eq_lintegral_ofReal
              ((Lp.memLp (PeriodicSobolev.toL2Equiv 3 diff)).norm.integrable_sq) (ae_of_all _ fun _ => sq_nonneg _)] at h
            have heq := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).mp h
            simp only [Real.rpow_two]; rw [heq, ← Real.rpow_natCast ‖diff‖ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
          calc _ ≤ ∫ x, M * (‖toL2VecEquiv 3 u j x‖ * ‖PeriodicSobolev.toL2Equiv 3 diff x‖) :=
                integral_mono_ae (hint diff).abs
                  (((Lp.memLp (toL2VecEquiv 3 u j)).norm.integrable_mul (Lp.memLp (PeriodicSobolev.toL2Equiv 3 diff)).norm).const_mul M)
                  (hw_ae.mono fun x hx => by
                    dsimp only
                    rw [abs_mul, abs_mul]
                    calc |(toL2VecEquiv 3 u j x).re| * |(toL2VecEquiv 3 (inclusionVec h03 w₀) i x).re| *
                            |(PeriodicSobolev.toL2Equiv 3 diff x).re|
                        ≤ ‖toL2VecEquiv 3 u j x‖ * M * ‖PeriodicSobolev.toL2Equiv 3 diff x‖ :=
                          mul_le_mul (mul_le_mul (Complex.abs_re_le_norm _) hx (abs_nonneg _) (norm_nonneg _))
                            (Complex.abs_re_le_norm _) (abs_nonneg _) (by positivity)
                      _ = M * (‖toL2VecEquiv 3 u j x‖ * ‖PeriodicSobolev.toL2Equiv 3 diff x‖) := by ring)
            _ = M * ∫ x, ‖toL2VecEquiv 3 u j x‖ * ‖PeriodicSobolev.toL2Equiv 3 diff x‖ :=
                MeasureTheory.integral_const_mul M _
            _ ≤ M * (‖u j‖ * ‖diff‖) := by rw [hR1, hR2] at hcs; exact mul_le_mul_of_nonneg_left hcs hM_nn
            _ = ‖u j‖ * M * ‖diff‖ := by ring
        rw [integral_congr_ae hdiff_ae]
        have h1 := hN₀ N hN; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
        exact hle_bd.trans_lt h1
      have hsum_eq : ∀ (f : Fin 3 → Fin 3 → PeriodicSobolev 3 0),
          (∫ x : UnitAddTorus (Fin 3), ∑ i : Fin 3, ∑ j : Fin 3,
            (toL2VecEquiv 3 u j x).re * (toL2VecEquiv 3 (inclusionVec h03 w₀) i x).re *
              (PeriodicSobolev.toL2Equiv 3 (f i j) x).re) =
          ∑ i : Fin 3, ∑ j : Fin 3, ∫ x : UnitAddTorus (Fin 3),
            (toL2VecEquiv 3 u j x).re * (toL2VecEquiv 3 (inclusionVec h03 w₀) i x).re *
              (PeriodicSobolev.toL2Equiv 3 (f i j) x).re := fun f => by
        have hint : ∀ i j : Fin 3, Integrable (fun x =>
            (toL2VecEquiv 3 u j x).re * (toL2VecEquiv 3 (inclusionVec h03 w₀) i x).re *
              (PeriodicSobolev.toL2Equiv 3 (f i j) x).re) volume := fun i j => by
          set M := linfNormVec (by norm_num : (3 : ℝ) < 2 * 3) w₀
          have hw_ae : ∀ᵐ x ∂volume, |(toL2VecEquiv 3 (inclusionVec h03 w₀) i x).re| ≤ M := by
            have h1 := ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ)
              (toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 3) (w₀ i))
            rw [toLp_toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 3) (w₀ i)] at h1
            exact h1.mono fun x hx => (Complex.abs_re_le_norm _).trans
              (by rw [show toL2VecEquiv 3 (inclusionVec h03 w₀) i x = toContinuousMapCLM _ (w₀ i) x from hx]
                  exact norm_apply_le_linfNormVec _ w₀ x i)
          exact (((Lp.memLp (toL2VecEquiv 3 u j)).integrable_mul
            (Lp.memLp (PeriodicSobolev.toL2Equiv 3 (f i j)))).norm.mul_const M).mono'
            (((Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).mul
              (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))).mul
              (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)))
            (by
              filter_upwards [hw_ae] with x hx
              rw [norm_mul, norm_mul, Pi.mul_apply, norm_mul]
              calc ‖(toL2VecEquiv 3 u j x).re‖ * ‖(toL2VecEquiv 3 (inclusionVec h03 w₀) i x).re‖ *
                      ‖(PeriodicSobolev.toL2Equiv 3 (f i j) x).re‖
                  ≤ ‖toL2VecEquiv 3 u j x‖ * M * ‖PeriodicSobolev.toL2Equiv 3 (f i j) x‖ :=
                    mul_le_mul (mul_le_mul (Complex.abs_re_le_norm _) hx (abs_nonneg _) (norm_nonneg _))
                      (Complex.abs_re_le_norm _) (abs_nonneg _) (mul_nonneg (norm_nonneg _) (linfNormVec_nonneg _ _))
                _ = ‖toL2VecEquiv 3 u j x‖ * ‖PeriodicSobolev.toL2Equiv 3 (f i j) x‖ * M := by ring)
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
        exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hint i j
      rw [hsum_eq (fun i j => partialDerivH1 j (v i))]
      exact (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => hterm_lim i j).congr
        fun N => (hsum_eq (fun i j => partialDerivH1 j (inclusionVec (by norm_num : (1 : ℝ) ≤ 3) (vN N) i))).symm
    have heq_N : ∀ N, convectiveTrilinDiv u (inclusionVec h03 (vN N)) w₀ =
        ∫ x : UnitAddTorus (Fin 3), ∑ i : Fin 3, ∑ j : Fin 3,
          (toL2VecEquiv 3 u j x).re * (toL2VecEquiv 3 (inclusionVec h03 w₀) i x).re *
            (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (inclusionVec (by norm_num : (1 : ℝ) ≤ 3) (vN N) i)) x).re := fun N => by
      have hvN_real : IsRealVec (vN N) := fun i k => by
        simp only [vN, coeff_freqCutoffCLM]
        by_cases hk : k ∈ freqCube 3 N
        · have hk' : -k ∈ freqCube 3 N := by rw [mem_freqCube_iff] at hk ⊢; intro l; simpa using hk l
          simp [hk, hk', hv_real i k]
        · have hk' : -k ∉ freqCube 3 N := fun h => hk (by rw [mem_freqCube_iff] at h ⊢; intro l; simpa using h l)
          simp [hk, hk']
      rw [convectiveTrilinDiv_skew hu_div hvN_real hw₀_r,
          convectiveTrilinDiv_eq_integral hu_real (isRealVec_inclusionVec h03 hw₀_r) hvN_real, neg_neg]
      refine integral_congr_ae ?_
      have hi : ∀ i j : Fin 3, ∀ᵐ x ∂volume,
          (toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) (partialDerivH3 j (vN N i)) x).re =
            (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (inclusionVec (by norm_num : (1 : ℝ) ≤ 3) (vN N) i)) x).re := fun i j => by
        have h1 := ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ)
          (toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) (partialDerivH3 j (vN N i)))
        rw [toLp_toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) (partialDerivH3 j (vN N i))] at h1
        have hinc : PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2) (partialDerivH3 j (vN N i)) =
            partialDerivH1 j (inclusionVec (by norm_num : (1 : ℝ) ≤ 3) (vN N) i) := by
          apply PeriodicSobolev.ext_coeff; intro k; simp [coeff_partialDerivH3, coeff_partialDerivH1]
        have h2 : PeriodicSobolev.toL2CLM (by norm_num : (0 : ℝ) ≤ 2) (partialDerivH3 j (vN N i)) =
            PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (inclusionVec (by norm_num : (1 : ℝ) ≤ 3) (vN N) i)) := by
          simp [PeriodicSobolev.toL2CLM, hinc]
        rw [h2] at h1; exact h1.mono fun x hx => by rw [hx]
      filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hi i)] with x hx
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hx i j]
    exact tendsto_nhds_unique hL (hR.congr fun N => (heq_N N).symm)
  rw [hskew_v]
  -- Bound each `(i, j)` term by three-factor Hölder + mean-zero `L^s` interpolation.
  have hterm : ∀ i j : Fin 3,
      ∫⁻ x : UnitAddTorus (Fin 3),
        ‖(toL2VecEquiv 3 u j x).re‖ₑ *
        ‖(toL2VecEquiv 3 (inclusionVec h03 w₀) i x).re‖ₑ *
        ‖(PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (v i)) x).re‖ₑ ≤
      ENNReal.ofReal (sobolevL6GradConst ^ θ * (velELqNorm q u).toReal *
        Real.sqrt (gradNormSq (inclusionVec h01 v)) *
        Real.sqrt (gradNormSq (inclusionVec h03 w)) ^ θ *
        ‖inclusionVec h03 w‖ ^ (1 - θ)) := fun i j => by
    let s : ℝ := 2 / (1 - 2 * θ / 3)
    have hθ0 : 0 ≤ θ := serrinTheta_nonneg q
    have hθ1 : θ ≤ 1 := (serrinTheta_lt_one hpq).le
    have hf_m : AEStronglyMeasurable (fun x => (toL2VecEquiv 3 u j x).re) volume :=
      Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
    have hg_m : AEStronglyMeasurable (fun x => (toL2VecEquiv 3 (inclusionVec h03 w₀) i x).re) volume :=
      Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
    have hh_m : AEStronglyMeasurable (fun x => (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (v i)) x).re) volume :=
      Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
    have hfu_le : eLpNorm (fun x => (toL2VecEquiv 3 u j x).re) q volume ≤ velELqNorm q u :=
      eLpNorm_comp_le_velELqNorm u j
    have hhold := integral_mul_three_le_holder hpq hf_m hg_m hh_m (lt_of_le_of_lt hfu_le (lt_top_iff_ne_top.mpr hu_fin)).ne
    have hgw_le : eLpNorm (fun x => (toL2VecEquiv 3 (inclusionVec h03 w₀) i x).re) (ENNReal.ofReal s) volume ≤
        ENNReal.ofReal (sobolevL6GradConst ^ θ *
          ‖inclusionVec h03 w‖ ^ (1 - θ) *
          Real.sqrt (gradNormSq (inclusionVec h03 w)) ^ θ) := by
      have h1 : eLpNorm (fun x => (toL2VecEquiv 3 (inclusionVec h03 w₀) i x).re) (ENNReal.ofReal s) volume ≤
          eLpNorm (fun x => PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1)
            (inclusionVec (by norm_num : (1 : ℝ) ≤ 3) w₀ i)) x) (ENNReal.ofReal s) volume :=
        eLpNorm_mono hg_m fun x => by
          rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans_eq (by
            have : inclusionVec h03 w₀ i =
                PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1)
                  (inclusionVec (by norm_num : (1 : ℝ) ≤ 3) w₀ i) := by
              apply PeriodicSobolev.ext_coeff; intro k; simp
            rw [show toL2VecEquiv 3 (inclusionVec h03 w₀) i =
              PeriodicSobolev.toL2Equiv 3 (inclusionVec h03 w₀ i) from rfl, this])
      have h2 := eLpNorm_Ls_grad_of_mean_zero (f := inclusionVec (by norm_num : (1 : ℝ) ≤ 3) w₀ i)
        (isRealVec_inclusionVec (by norm_num : (1 : ℝ) ≤ 3) hw₀_r i) (by simp [hw₀_mean i]) hθ0 hθ1
      refine (h1.trans h2).trans (ENNReal.ofReal_le_ofReal ?_)
      have hl2 : ‖PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1)
            (inclusionVec (by norm_num : (1 : ℝ) ≤ 3) w₀ i)‖ ≤ ‖inclusionVec h03 w‖ := by
        have heq : PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 1)
            (inclusionVec (by norm_num : (1 : ℝ) ≤ 3) w₀ i) = inclusionVec h03 w₀ i := by
          apply PeriodicSobolev.ext_coeff; intro k; simp
        rw [heq]; exact (PiLp.norm_apply_le _ i).trans hw₀_l2
      have hgr : Real.sqrt (∑ l : Fin 3, ‖partialDerivH1 l (inclusionVec (by norm_num : (1 : ℝ) ≤ 3) w₀ i)‖ ^ 2) ≤
          Real.sqrt (gradNormSq (inclusionVec h03 w)) := by
        rw [← hw₀_grad]; refine Real.sqrt_le_sqrt ?_
        have hcomp : inclusionVec h03 w₀ =
            inclusionVec h01 (inclusionVec (by norm_num : (1 : ℝ) ≤ 3) w₀) := by
          apply PiLp.ext; intro m; apply PeriodicSobolev.ext_coeff; intro k; simp
        rw [hcomp, gradNormSq_eq_sum_partialDeriv]
        exact Finset.single_le_sum (f := fun m : Fin 3 => ∑ l : Fin 3, ‖partialDerivH1 l (inclusionVec (by norm_num : (1 : ℝ) ≤ 3) w₀ m)‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hC := sobolevL6GradConst_pos
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hl2 (sub_nonneg.mpr hθ1)) (by positivity))
        (Real.rpow_le_rpow (Real.sqrt_nonneg _) hgr hθ0) (by positivity) (by positivity)
    have hhv_le : eLpNorm (fun x => (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (v i)) x).re) 2 volume ≤
        ENNReal.ofReal (Real.sqrt (gradNormSq (inclusionVec h01 v))) := by
      have h1 : eLpNorm (fun x => (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (v i)) x).re) 2 volume ≤
          eLpNorm (fun x => PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (v i)) x) 2 volume :=
        eLpNorm_mono hh_m fun x => by rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
      rw [eLpNorm_two_toL2] at h1
      exact h1.trans (ENNReal.ofReal_le_ofReal (norm_partialDerivH1_le_sqrt_grad i j))
    refine hhold.trans ?_
    calc eLpNorm (fun x => (toL2VecEquiv 3 u j x).re) q volume *
          eLpNorm (fun x => (toL2VecEquiv 3 (inclusionVec h03 w₀) i x).re) (ENNReal.ofReal s) volume *
          eLpNorm (fun x => (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (v i)) x).re) 2 volume
        ≤ ENNReal.ofReal (velELqNorm q u).toReal *
          ENNReal.ofReal (sobolevL6GradConst ^ θ * ‖inclusionVec h03 w‖ ^ (1 - θ) *
            Real.sqrt (gradNormSq (inclusionVec h03 w)) ^ θ) *
          ENNReal.ofReal (Real.sqrt (gradNormSq (inclusionVec h01 v))) := by
          gcongr
          rwa [ENNReal.ofReal_toReal hu_fin]
      _ = ENNReal.ofReal (sobolevL6GradConst ^ θ * (velELqNorm q u).toReal *
            Real.sqrt (gradNormSq (inclusionVec h01 v)) *
            Real.sqrt (gradNormSq (inclusionVec h03 w)) ^ θ *
            ‖inclusionVec h03 w‖ ^ (1 - θ)) := by
          have hC := sobolevL6GradConst_pos
          rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hL_enn : ENNReal.ofReal |∫ x : UnitAddTorus (Fin 3), ∑ i : Fin 3, ∑ j : Fin 3,
      (toL2VecEquiv 3 u j x).re * (toL2VecEquiv 3 (inclusionVec h03 w₀) i x).re *
        (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (v i)) x).re| ≤
      ∑ i : Fin 3, ∑ j : Fin 3, ∫⁻ x : UnitAddTorus (Fin 3),
        ‖(toL2VecEquiv 3 u j x).re‖ₑ * ‖(toL2VecEquiv 3 (inclusionVec h03 w₀) i x).re‖ₑ *
        ‖(PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (v i)) x).re‖ₑ := by
    refine ofReal_abs_integral_le_lintegral.trans ?_
    calc ∫⁻ x, ‖∑ i : Fin 3, ∑ j : Fin 3,
            (toL2VecEquiv 3 u j x).re * (toL2VecEquiv 3 (inclusionVec h03 w₀) i x).re *
              (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (v i)) x).re‖ₑ
        ≤ ∫⁻ x, ∑ i : Fin 3, ∑ j : Fin 3,
            ‖(toL2VecEquiv 3 u j x).re‖ₑ * ‖(toL2VecEquiv 3 (inclusionVec h03 w₀) i x).re‖ₑ *
            ‖(PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (v i)) x).re‖ₑ :=
          lintegral_mono fun x => ofReal_abs_sum_sum_mul3_le Finset.univ Finset.univ
            (fun i j => (toL2VecEquiv 3 u j x).re)
            (fun i _ => (toL2VecEquiv 3 (inclusionVec h03 w₀) i x).re)
            (fun i j => (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (v i)) x).re)
      _ = _ := by
          rw [lintegral_finsetSum' (f := fun i x => ∑ j : Fin 3,
              ‖(toL2VecEquiv 3 u j x).re‖ₑ * ‖(toL2VecEquiv 3 (inclusionVec h03 w₀) i x).re‖ₑ *
              ‖(PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (v i)) x).re‖ₑ) _ fun i _ =>
            Finset.aemeasurable_fun_sum _ fun j _ =>
              (((Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).enorm.mul
                (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).enorm).mul
                (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).enorm)]
          refine Finset.sum_congr rfl fun i _ =>
            lintegral_finsetSum' (f := fun j x =>
              ‖(toL2VecEquiv 3 u j x).re‖ₑ * ‖(toL2VecEquiv 3 (inclusionVec h03 w₀) i x).re‖ₑ *
              ‖(PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (v i)) x).re‖ₑ) _ fun j _ =>
              (((Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).enorm.mul
                (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).enorm).mul
                (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).enorm)
  have hfin_enn := hL_enn.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j)
  have hrhs_eq : ∑ _i : Fin 3, ∑ _j : Fin 3,
      ENNReal.ofReal (sobolevL6GradConst ^ θ * (velELqNorm q u).toReal *
        Real.sqrt (gradNormSq (inclusionVec h01 v)) *
        Real.sqrt (gradNormSq (inclusionVec h03 w)) ^ θ *
        ‖inclusionVec h03 w‖ ^ (1 - θ)) =
      ENNReal.ofReal (serrinConst q * (velELqNorm q u).toReal *
        Real.sqrt (gradNormSq (inclusionVec h01 v)) *
        Real.sqrt (gradNormSq (inclusionVec h03 w)) ^ θ *
        ‖inclusionVec h03 w‖ ^ (1 - θ)) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; unfold serrinConst; ring
  rw [hrhs_eq] at hfin_enn
  have hC := sobolevL6GradConst_pos
  exact (ENNReal.ofReal_le_ofReal_iff (by unfold serrinConst; positivity)).mp hfin_enn

/-- **Serrin Weak–Strong Dissipation Absorption**: for any Prodi–Serrin pair `(p, q)`, `ε > 0`,
smooth real `u ∈ H³(𝕋³)³`, and mean-zero real divergence-free `w ∈ H¹(𝕋³)³`,
`|b_div(w, w, u)| ≤ ε * ‖∇ w‖_{L²}² + serrinYoungConst p q ε * ‖u‖_{L^q}^p * ‖w‖_{L²}²`.
The mean-zero hypothesis on `w` is sharp (when `w` has nonzero mean `w̄` and `p > 2`, the
`b(w̄, w, u)` term scales as `‖u‖_{L^q}² ‖w̄‖²` rather than `‖u‖_{L^q}^p ‖w̄‖²`), and holds
automatically for differences `w = v - u` of Leray–Hopf weak solutions sharing initial data by
`IsLerayHopfWeakSolution.coeff_zero_eq`. -/
theorem abs_convectiveTrilinDiv_serrin_self_young {p : ℝ} {q : ℝ≥0∞} (hpq : IsProdiSerrinPair p q)
    {ε : ℝ} (hε : 0 < ε)
    {u : PeriodicSobolevVec 3 3} (hu_real : IsRealVec u)
    {w : PeriodicSobolevVec 3 1} (hw_real : IsRealVec w) (hw_div : IsDivFree w)
    (hw0 : ∀ i : Fin 3, (w i).coeff 0 = 0) :
    let h01 : (0 : ℝ) ≤ 1 := by norm_num
    let h03 : (0 : ℝ) ≤ 3 := by norm_num
    |convectiveTrilinDiv (inclusionVec h01 w) (inclusionVec h01 w) u| ≤
      ε * gradNormSq (inclusionVec h01 w) +
        serrinYoungConst p q ε * (velELqNorm q (inclusionVec h03 u)).toReal ^ p *
          ‖inclusionVec h01 w‖ ^ 2 := by
  intro h01 h03
  set θ : ℝ := serrinTheta q
  have hθ0 : 0 ≤ θ := serrinTheta_nonneg q
  have hθ1 : θ ≤ 1 := (serrinTheta_lt_one hpq).le
  have hu_fin : velELqNorm q (inclusionVec h03 u) ≠ ⊤ :=
    ((velELqNorm_le_linfNormVec (by norm_num : (3 : ℝ) < 2 * 3) u).trans_lt ENNReal.ofReal_lt_top).ne
  -- Approximate `w ∈ H¹` by its Fourier cutoffs `wN ∈ H³` (which stay real, div-free, mean-zero).
  let wN : ℕ → PeriodicSobolevVec 3 3 := fun N => WithLp.toLp 2 fun i => freqCutoffCLM 1 3 N (w i)
  have hbound_N : ∀ N : ℕ,
      |convectiveTrilinDiv (inclusionVec h03 (wN N)) (inclusionVec h03 (wN N)) u| ≤
        ε * gradNormSq (inclusionVec h01 w) +
          serrinYoungConst p q ε * (velELqNorm q (inclusionVec h03 u)).toReal ^ p *
            ‖inclusionVec h01 w‖ ^ 2 := fun N => by
    have hwN_real : IsRealVec (wN N) := fun i k => by
      simp only [wN, coeff_freqCutoffCLM]
      by_cases hk : k ∈ freqCube 3 N
      · have hk' : -k ∈ freqCube 3 N := by rw [mem_freqCube_iff] at hk ⊢; intro l; simpa using hk l
        simp [hk, hk', hw_real i k]
      · have hk' : -k ∉ freqCube 3 N := fun h => hk (by rw [mem_freqCube_iff] at h ⊢; intro l; simpa using h l)
        simp [hk, hk']
    have hwN_div : IsDivFree (wN N) := fun k => by
      by_cases hk : k ∈ freqCube 3 N
      · have h := hw_div k
        simpa only [wN, coeff_freqCutoffCLM, ite_eq_left hk] using h
      · simp [wN, coeff_freqCutoffCLM, hk]
    have hwN_0 : ∀ i : Fin 3, (wN N i).coeff 0 = 0 := fun i => by
      simp only [wN, coeff_freqCutoffCLM]; split_ifs <;> simp [hw0 i]
    have hskew : convectiveTrilinDiv (inclusionVec h03 (wN N)) (inclusionVec h03 (wN N)) u =
        (∫ x : UnitAddTorus (Fin 3), ∑ i : Fin 3, ∑ j : Fin 3,
          (toL2VecEquiv 3 (inclusionVec h03 u) i x).re *
          (toL2VecEquiv 3 (inclusionVec h03 (wN N)) j x).re *
          (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (inclusionVec (by norm_num : (1 : ℝ) ≤ 3) (wN N) i)) x).re) := by
      rw [convectiveTrilinDiv_skew (isDivFree_inclusionVec h03 hwN_div) hwN_real hu_real,
          convectiveTrilinDiv_eq_integral (isRealVec_inclusionVec h03 hwN_real) (isRealVec_inclusionVec h03 hu_real) hwN_real,
          neg_neg]
      refine integral_congr_ae ?_
      have hi : ∀ i j : Fin 3, ∀ᵐ x ∂volume,
          (toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) (partialDerivH3 j (wN N i)) x).re =
            (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (inclusionVec (by norm_num : (1 : ℝ) ≤ 3) (wN N) i)) x).re := fun i j => by
        have h1 := ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ)
          (toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) (partialDerivH3 j (wN N i)))
        rw [toLp_toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) (partialDerivH3 j (wN N i))] at h1
        have hinc : PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2) (partialDerivH3 j (wN N i)) =
            partialDerivH1 j (inclusionVec (by norm_num : (1 : ℝ) ≤ 3) (wN N) i) := by
          apply PeriodicSobolev.ext_coeff; intro k; simp [coeff_partialDerivH3, coeff_partialDerivH1]
        have h2 : PeriodicSobolev.toL2CLM (by norm_num : (0 : ℝ) ≤ 2) (partialDerivH3 j (wN N i)) =
            PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (inclusionVec (by norm_num : (1 : ℝ) ≤ 3) (wN N) i)) := by
          simp [PeriodicSobolev.toL2CLM, hinc]
        rw [h2] at h1; exact h1.mono fun x hx => by rw [hx]
      filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hi i)] with x hx
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hx i j]; ring
    rw [hskew]
    let wN1 : PeriodicSobolevVec 3 1 := inclusionVec (by norm_num : (1 : ℝ) ≤ 3) (wN N)
    let wN0 : PeriodicSobolevVec 3 0 := inclusionVec h03 (wN N)
    let u0 : PeriodicSobolevVec 3 0 := inclusionVec h03 u
    have hterm : ∀ i j : Fin 3,
        ∫⁻ x : UnitAddTorus (Fin 3),
          ‖(toL2VecEquiv 3 u0 i x).re‖ₑ *
          ‖(toL2VecEquiv 3 wN0 j x).re‖ₑ *
          ‖(PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (wN1 i)) x).re‖ₑ ≤
        ENNReal.ofReal (sobolevL6GradConst ^ θ * (velELqNorm q u0).toReal *
          ‖wN0‖ ^ (1 - θ) * Real.sqrt (gradNormSq wN0) ^ (1 + θ)) := fun i j => by
      let s : ℝ := 2 / (1 - 2 * θ / 3)
      have hfu_le : eLpNorm (fun x => (toL2VecEquiv 3 u0 i x).re) q volume ≤ velELqNorm q u0 :=
        eLpNorm_comp_le_velELqNorm u0 i
      have hhold := integral_mul_three_le_holder hpq
        (f := fun x => (toL2VecEquiv 3 u0 i x).re)
        (g := fun x => (toL2VecEquiv 3 wN0 j x).re)
        (h := fun x => (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (wN1 i)) x).re)
        (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
        (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
        (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
        (lt_of_le_of_lt hfu_le (lt_top_iff_ne_top.mpr hu_fin)).ne
      have hgw : eLpNorm (fun x => (toL2VecEquiv 3 wN0 j x).re) (ENNReal.ofReal s) volume ≤
          ENNReal.ofReal (sobolevL6GradConst ^ θ * ‖wN0‖ ^ (1 - θ) *
            Real.sqrt (gradNormSq wN0) ^ θ) := by
        have hinc_j : PeriodicSobolev.inclusionCLM h01 (wN1 j) = wN0 j := by
          apply PeriodicSobolev.ext_coeff; intro k; simp [wN1, wN0]
        have h1 : eLpNorm (fun x => (toL2VecEquiv 3 wN0 j x).re) (ENNReal.ofReal s) volume ≤
            eLpNorm (fun x => PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.inclusionCLM h01 (wN1 j)) x)
              (ENNReal.ofReal s) volume :=
          eLpNorm_mono (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) fun x => by
            rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans_eq (by rw [hinc_j]; rfl)
        have h2 := eLpNorm_Ls_grad_of_mean_zero (f := wN1 j)
          (isRealVec_inclusionVec (by norm_num : (1 : ℝ) ≤ 3) hwN_real j) (by simp [wN1, hwN_0 j]) hθ0 hθ1
        refine (h1.trans h2).trans (ENNReal.ofReal_le_ofReal ?_)
        have hl2 : ‖PeriodicSobolev.inclusionCLM h01 (wN1 j)‖ ≤ ‖wN0‖ := by
          rw [hinc_j]; exact PiLp.norm_apply_le wN0 j
        have hgr : Real.sqrt (∑ l : Fin 3, ‖partialDerivH1 l (wN1 j)‖ ^ 2) ≤
            Real.sqrt (gradNormSq wN0) := by
          refine Real.sqrt_le_sqrt ?_
          have hcomp : wN0 = inclusionVec h01 wN1 := by
            apply PiLp.ext; intro m; apply PeriodicSobolev.ext_coeff; intro k; simp [wN0, wN1]
          rw [hcomp, gradNormSq_eq_sum_partialDeriv]
          exact Finset.single_le_sum (f := fun m : Fin 3 => ∑ l : Fin 3, ‖partialDerivH1 l (wN1 m)‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        have hC := sobolevL6GradConst_pos
        exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hl2 (sub_nonneg.mpr hθ1)) (by positivity))
          (Real.rpow_le_rpow (Real.sqrt_nonneg _) hgr hθ0) (by positivity) (by positivity)
      have hhd : eLpNorm (fun x => (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (wN1 i)) x).re) 2 volume ≤
          ENNReal.ofReal (Real.sqrt (gradNormSq wN0)) := by
        have h1 : eLpNorm (fun x => (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (wN1 i)) x).re) 2 volume ≤
            eLpNorm (fun x => PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (wN1 i)) x) 2 volume :=
          eLpNorm_mono (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) fun x => by
            rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
        rw [eLpNorm_two_toL2] at h1
        have hcomp : wN0 = inclusionVec h01 wN1 := by
          apply PiLp.ext; intro m; apply PeriodicSobolev.ext_coeff; intro k; simp [wN0, wN1]
        rw [hcomp]
        exact h1.trans (ENNReal.ofReal_le_ofReal (norm_partialDerivH1_le_sqrt_grad i j))
      refine hhold.trans ?_
      calc _ ≤ ENNReal.ofReal (velELqNorm q u0).toReal *
            ENNReal.ofReal (sobolevL6GradConst ^ θ * ‖wN0‖ ^ (1 - θ) * Real.sqrt (gradNormSq wN0) ^ θ) *
            ENNReal.ofReal (Real.sqrt (gradNormSq wN0)) := by
            gcongr; rwa [ENNReal.ofReal_toReal hu_fin]
        _ = ENNReal.ofReal (sobolevL6GradConst ^ θ * (velELqNorm q u0).toReal *
              ‖wN0‖ ^ (1 - θ) * Real.sqrt (gradNormSq wN0) ^ (1 + θ)) := by
            have hC := sobolevL6GradConst_pos
            rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hpow : Real.sqrt (gradNormSq wN0) ^ θ * Real.sqrt (gradNormSq wN0) =
                Real.sqrt (gradNormSq wN0) ^ (1 + θ) := by
              rw [add_comm, Real.rpow_add_one' (Real.sqrt_nonneg _) (by linarith)]
            calc _ = sobolevL6GradConst ^ θ * (velELqNorm q u0).toReal * ‖wN0‖ ^ (1 - θ) *
                    (Real.sqrt (gradNormSq wN0) ^ θ * Real.sqrt (gradNormSq wN0)) := by ring
              _ = _ := by rw [hpow]
    have hL_enn : ENNReal.ofReal |∫ x : UnitAddTorus (Fin 3), ∑ i : Fin 3, ∑ j : Fin 3,
        (toL2VecEquiv 3 u0 i x).re * (toL2VecEquiv 3 wN0 j x).re *
          (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (wN1 i)) x).re| ≤
        ∑ i : Fin 3, ∑ j : Fin 3, ∫⁻ x : UnitAddTorus (Fin 3),
          ‖(toL2VecEquiv 3 u0 i x).re‖ₑ * ‖(toL2VecEquiv 3 wN0 j x).re‖ₑ *
          ‖(PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (wN1 i)) x).re‖ₑ := by
      refine ofReal_abs_integral_le_lintegral.trans ?_
      calc _ ≤ ∫⁻ x, ∑ i : Fin 3, ∑ j : Fin 3,
              ‖(toL2VecEquiv 3 u0 i x).re‖ₑ * ‖(toL2VecEquiv 3 wN0 j x).re‖ₑ *
              ‖(PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (wN1 i)) x).re‖ₑ :=
            lintegral_mono fun x => ofReal_abs_sum_sum_mul3_le Finset.univ Finset.univ
              (fun i _ => (toL2VecEquiv 3 u0 i x).re)
              (fun _ j => (toL2VecEquiv 3 wN0 j x).re)
              (fun i j => (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (wN1 i)) x).re)
        _ = _ := by
            rw [lintegral_finsetSum' (f := fun i x => ∑ j : Fin 3,
                ‖(toL2VecEquiv 3 u0 i x).re‖ₑ * ‖(toL2VecEquiv 3 wN0 j x).re‖ₑ *
                ‖(PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (wN1 i)) x).re‖ₑ) _ fun i _ =>
              Finset.aemeasurable_fun_sum _ fun j _ =>
                (((Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).enorm.mul
                  (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).enorm).mul
                  (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).enorm)]
            refine Finset.sum_congr rfl fun i _ =>
              lintegral_finsetSum' (f := fun j x =>
                ‖(toL2VecEquiv 3 u0 i x).re‖ₑ * ‖(toL2VecEquiv 3 wN0 j x).re‖ₑ *
                ‖(PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (wN1 i)) x).re‖ₑ) _ fun j _ =>
                (((Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).enorm.mul
                  (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).enorm).mul
                  (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).enorm)
    have hfin_enn := hL_enn.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j)
    have hC := sobolevL6GradConst_pos
    have hrhs_eq : ∑ _i : Fin 3, ∑ _j : Fin 3,
        ENNReal.ofReal (sobolevL6GradConst ^ θ * (velELqNorm q u0).toReal *
          ‖wN0‖ ^ (1 - θ) * Real.sqrt (gradNormSq wN0) ^ (1 + θ)) =
        ENNReal.ofReal (serrinConst q * (velELqNorm q u0).toReal *
          ‖wN0‖ ^ (1 - θ) * Real.sqrt (gradNormSq wN0) ^ (1 + θ)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; unfold serrinConst; ring
    rw [hrhs_eq] at hfin_enn
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by unfold serrinConst; positivity)).mp hfin_enn
    have hyoung := serrin_young_absorb hpq hε (A := (velELqNorm q u0).toReal)
      (B := ‖wN0‖) (D := Real.sqrt (gradNormSq wN0))
      ENNReal.toReal_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (gradNormSq_nonneg _)] at hyoung
    have hl2_le : ‖wN0‖ ≤ ‖inclusionVec h01 w‖ := by
      have hsq : ‖wN0‖ ^ 2 ≤ ‖inclusionVec h01 w‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [PeriodicSobolev.norm_sq_eq_tsum, PeriodicSobolev.norm_sq_eq_tsum]
        refine Summable.tsum_le_tsum (fun k => ?_) (wN0 i).summable_norm_sq (inclusionVec h01 w i).summable_norm_sq
        simp only [wN0, wN, coeff_inclusionVec, coeff_freqCutoffCLM]
        by_cases hk : k ∈ freqCube 3 N <;> simp [hk]
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    have hgr_le : gradNormSq wN0 ≤ gradNormSq (inclusionVec h01 w) := by
      have hcomp : wN0 = inclusionVec h01 wN1 := by
        apply PiLp.ext; intro m; apply PeriodicSobolev.ext_coeff; intro k; simp [wN0, wN1]
      rw [hcomp, gradNormSq_eq_sum_partialDeriv, gradNormSq_eq_sum_partialDeriv]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have hsq : ‖partialDerivH1 j (wN1 i)‖ ^ 2 ≤ ‖partialDerivH1 j (w i)‖ ^ 2 := by
        rw [PeriodicSobolev.norm_sq_eq_tsum, PeriodicSobolev.norm_sq_eq_tsum]
        refine Summable.tsum_le_tsum (fun k => ?_)
          (partialDerivH1 j (wN1 i)).summable_norm_sq (partialDerivH1 j (w i)).summable_norm_sq
        simp only [wN1, wN, coeff_partialDerivH1, coeff_inclusionVec, coeff_freqCutoffCLM]
        by_cases hk : k ∈ freqCube 3 N
        · simp [hk]
        · simp [hk]; positivity
      exact hsq
    have hsy_nn : 0 ≤ serrinYoungConst p q ε := (serrinYoungConst_pos hpq hε).le
    have hpow_nn : 0 ≤ (velELqNorm q u0).toReal ^ p := Real.rpow_nonneg ENNReal.toReal_nonneg p
    have hl2_sq : ‖wN0‖ ^ 2 ≤ ‖inclusionVec h01 w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hl2_le 2
    nlinarith [hreal, hyoung, hgr_le, hl2_sq, mul_nonneg hsy_nn hpow_nn]
  -- Pass `N → ∞` using `L²` convergence `wN → w` and `abs_convectiveTrilinDiv_le`.
  have hw_lim : Tendsto (fun N => inclusionVec h03 (wN N)) atTop (𝓝 (inclusionVec h01 w)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hi : ∀ i : Fin 3, Tendsto (fun N => ‖inclusionVec h03 (wN N) i - inclusionVec h01 w i‖ ^ 2) atTop (𝓝 0) := fun i => by
      have hsum := (inclusionVec h01 w i).summable_norm_sq
      rw [Metric.tendsto_atTop]; intro δ hδ
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_sum_freqCube_of_summable hsum) δ hδ
      refine ⟨N₀, fun N hN => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _), PeriodicSobolev.norm_sq_eq_tsum]
      have hsp := hsum.sum_add_tsum_compl (s := freqCube 3 N)
      have heq : ∑' k, (1 + ‖torusFreq k‖ ^ 2) ^ (0 : ℝ) * ‖(inclusionVec h03 (wN N) i - inclusionVec h01 w i).coeff k‖ ^ 2 =
          ∑' k : ↥((freqCube 3 N : Set (Fin 3 → ℤ))ᶜ),
            (1 + ‖torusFreq (k : Fin 3 → ℤ)‖ ^ 2) ^ (0 : ℝ) * ‖(inclusionVec h01 w i).coeff k‖ ^ 2 := by
        rw [tsum_subtype ((freqCube 3 N : Set (Fin 3 → ℤ))ᶜ)
          (fun k => (1 + ‖torusFreq k‖ ^ 2) ^ (0 : ℝ) * ‖(inclusionVec h01 w i).coeff k‖ ^ 2)]
        refine tsum_congr fun k => ?_
        by_cases hk : k ∈ freqCube 3 N <;> simp [wN, hk, Set.indicator_of_mem, Set.indicator_of_notMem]
      rw [heq]; have hd := hN₀ N hN; rw [Real.dist_eq, ← PeriodicSobolev.norm_sq_eq_tsum, abs_lt] at hd
      rw [← PeriodicSobolev.norm_sq_eq_tsum] at hsp; linarith [hsp, hd.1]
    have hsq : Tendsto (fun N => ‖inclusionVec h03 (wN N) - inclusionVec h01 w‖ ^ 2) atTop (𝓝 0) := by
      simpa [PiLp.norm_sq_eq_of_L2] using tendsto_finsetSum Finset.univ fun i _ => hi i
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using (Real.continuous_sqrt.tendsto 0).comp hsq
  have hconv_lim : Tendsto (fun N => |convectiveTrilinDiv (inclusionVec h03 (wN N)) (inclusionVec h03 (wN N)) u|)
      atTop (𝓝 |convectiveTrilinDiv (inclusionVec h01 w) (inclusionVec h01 w) u|) := by
    refine Continuous.tendsto continuous_abs _ |>.comp ?_
    rw [Metric.tendsto_atTop]; intro δ hδ
    have hM := (tendsto_iff_norm_sub_tendsto_zero.mp hw_lim).const_mul
      (9 * sobolevEmbedConst 3 2 * (‖inclusionVec h01 w‖ + (‖inclusionVec h01 w‖ + 1)) * ‖u‖)
    simp only [mul_zero] at hM
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (tendsto_iff_norm_sub_tendsto_zero.mp hw_lim) 1 one_pos
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hM δ hδ
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    rw [Real.dist_eq]
    have hdiff : convectiveTrilinDiv (inclusionVec h03 (wN N)) (inclusionVec h03 (wN N)) u -
        convectiveTrilinDiv (inclusionVec h01 w) (inclusionVec h01 w) u =
        convectiveTrilinDiv (inclusionVec h03 (wN N) - inclusionVec h01 w) (inclusionVec h03 (wN N)) u +
        convectiveTrilinDiv (inclusionVec h01 w) (inclusionVec h03 (wN N) - inclusionVec h01 w) u := by
      rw [convectiveTrilinDiv_sub_left, convectiveTrilinDiv_sub_mid]; ring
    rw [hdiff]
    have hbd1 := abs_convectiveTrilinDiv_le (inclusionVec h03 (wN N) - inclusionVec h01 w) (inclusionVec h03 (wN N)) u
    have hbd2 := abs_convectiveTrilinDiv_le (inclusionVec h01 w) (inclusionVec h03 (wN N) - inclusionVec h01 w) u
    have h1 := hN₁ N (le_of_max_le_left hN); rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
    have hnormN : ‖inclusionVec h03 (wN N)‖ ≤ ‖inclusionVec h01 w‖ + 1 := by
      calc ‖inclusionVec h03 (wN N)‖ = ‖inclusionVec h01 w + (inclusionVec h03 (wN N) - inclusionVec h01 w)‖ := by abel_nf
        _ ≤ ‖inclusionVec h01 w‖ + ‖inclusionVec h03 (wN N) - inclusionVec h01 w‖ := norm_add_le _ _
        _ ≤ ‖inclusionVec h01 w‖ + 1 := by linarith
    have h2 := hN₂ N (le_of_max_le_right hN)
    have hC := sobolevEmbedConst_nonneg 3 2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    have htri := abs_add_le
      (convectiveTrilinDiv (inclusionVec h03 (wN N) - inclusionVec h01 w) (inclusionVec h03 (wN N)) u)
      (convectiveTrilinDiv (inclusionVec h01 w) (inclusionVec h03 (wN N) - inclusionVec h01 w) u)
    calc |convectiveTrilinDiv (inclusionVec h03 (wN N) - inclusionVec h01 w) (inclusionVec h03 (wN N)) u +
            convectiveTrilinDiv (inclusionVec h01 w) (inclusionVec h03 (wN N) - inclusionVec h01 w) u|
        ≤ |convectiveTrilinDiv (inclusionVec h03 (wN N) - inclusionVec h01 w) (inclusionVec h03 (wN N)) u| +
          |convectiveTrilinDiv (inclusionVec h01 w) (inclusionVec h03 (wN N) - inclusionVec h01 w) u| := htri
      _ ≤ 9 * sobolevEmbedConst 3 2 * ‖inclusionVec h03 (wN N) - inclusionVec h01 w‖ * ‖inclusionVec h03 (wN N)‖ * ‖u‖ +
          9 * sobolevEmbedConst 3 2 * ‖inclusionVec h01 w‖ * ‖inclusionVec h03 (wN N) - inclusionVec h01 w‖ * ‖u‖ :=
          add_le_add hbd1 hbd2
      _ = 9 * sobolevEmbedConst 3 2 * (‖inclusionVec h01 w‖ + ‖inclusionVec h03 (wN N)‖) * ‖u‖ *
          ‖inclusionVec h03 (wN N) - inclusionVec h01 w‖ := by ring
      _ ≤ 9 * sobolevEmbedConst 3 2 * (‖inclusionVec h01 w‖ + (‖inclusionVec h01 w‖ + 1)) * ‖u‖ *
          ‖inclusionVec h03 (wN N) - inclusionVec h01 w‖ := by
          gcongr
      _ < δ := h2
  exact le_of_tendsto hconv_lim (Eventually.of_forall hbound_N)

/-- Helper: `‖∇ (∂_j u_i)‖_{L²} ≤ ‖-Δ u‖_{L²}` for every `u ∈ H²(𝕋³)³`. -/
theorem sqrt_sum_partialDeriv_partialDeriv_le_negLaplacian
    (u : PeriodicSobolevVec 3 2) (i j : Fin 3) :
    let u2j : PeriodicSobolev 3 1 := partialDerivCLM j 1 (by simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using u i)
    Real.sqrt (∑ l : Fin 3, ‖partialDerivH1 l u2j‖ ^ 2) ≤ ‖negLaplacianH2 u‖ := by
  intro u2j
  refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
  rw [PiLp.norm_sq_eq_of_L2]
  refine (le_trans ?_ (Finset.single_le_sum (f := fun m : Fin 3 => ‖negLaplacianH2 u m‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)))
  have hsum : ∀ l : Fin 3, Summable fun k : Fin 3 → ℤ =>
      (1 + ‖torusFreq k‖ ^ 2) ^ (0 : ℝ) * ‖(partialDerivH1 l u2j).coeff k‖ ^ 2 :=
    fun l => (partialDerivH1 l u2j).summable_norm_sq
  simp_rw [PeriodicSobolev.norm_sq_eq_tsum]
  rw [← Summable.tsum_finsetSum fun l _ => hsum l]
  refine Summable.tsum_le_tsum (fun k => ?_)
    (summable_sum fun l _ => hsum l) (negLaplacianH2 u i).summable_norm_sq
  have hcoeff : ∀ l : Fin 3, (partialDerivH1 l u2j).coeff k =
      Complex.I * (torusFreq k l : ℂ) * (Complex.I * (torusFreq k j : ℂ) * (u i).coeff k) := fun l => by
    simp only [u2j, coeff_partialDerivH1, coeff_partialDerivCLM]
    congr 2; exact coeff_mpr_sobolev (by norm_num) _ (u i) k
  simp only [Real.rpow_zero, one_mul, hcoeff, coeff_negLaplacianH2,
    norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← Finset.sum_mul]
  have hf : ∑ l : Fin 3, (torusFreq k l) ^ 2 = ‖torusFreq k‖ ^ 2 := by
    rw [norm_torusFreq_sq]; refine Finset.sum_congr rfl fun l _ => by rw [torusFreq_apply]
  have hj : (torusFreq k j) ^ 2 ≤ ‖torusFreq k‖ ^ 2 := by
    rw [torusFreq_apply]; exact four_pi_sq_mul_sq_le_norm_torusFreq_sq k j
  rw [hf, ← mul_assoc]
  calc ‖torusFreq k‖ ^ 2 * (torusFreq k j) ^ 2 * ‖(u i).coeff k‖ ^ 2
      ≤ ‖torusFreq k‖ ^ 2 * ‖torusFreq k‖ ^ 2 * ‖(u i).coeff k‖ ^ 2 := by gcongr
    _ = (‖torusFreq k‖ ^ 2) ^ 2 * ‖(u i).coeff k‖ ^ 2 := by ring

/-- **Serrin Enstrophy Estimate** for `u ∈ H³(𝕋³)³` (real, divergence-free):
`|Re ⟨B(u, u), -Δ u⟩_{L²}| ≤ serrinConst q * ‖u‖_{L^q} * ‖∇ u‖_{L²}^{1 - 3/q} * ‖-Δ u‖_{L²}^{1 + 3/q}`. -/
theorem abs_re_inner_lerayConvHm_negLaplacian_le {p : ℝ} {q : ℝ≥0∞} (hpq : IsProdiSerrinPair p q)
    {u : PeriodicSobolevVec 3 3} (hu_real : IsRealVec u) (hu_div : IsDivFree u) :
    let h03 : (0 : ℝ) ≤ 3 := by norm_num
    let h23 : (2 : ℝ) ≤ 3 := by norm_num
    let h02 : (0 : ℝ) ≤ (3 : ℝ) - 1 := by norm_num
    let θ : ℝ := serrinTheta q
    |(⟪inclusionVec h02 (lerayConvHm 3 le_rfl u u),
        negLaplacianH2 (inclusionVec h23 u)⟫_ℂ).re| ≤
      serrinConst q * (velELqNorm q (inclusionVec h03 u)).toReal *
        Real.sqrt (gradNormSq (inclusionVec h03 u)) ^ (1 - θ) *
        ‖negLaplacianH2 (inclusionVec h23 u)‖ ^ (1 + θ) := by
  intro h03 h23 h02 θ
  have h13 : (1 : ℝ) ≤ 3 := by norm_num
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  let u0 : PeriodicSobolevVec 3 0 := inclusionVec h03 u
  let u1 : PeriodicSobolevVec 3 1 := inclusionVec h13 u
  let u2 : PeriodicSobolevVec 3 2 := inclusionVec h23 u
  let lu : PeriodicSobolevVec 3 0 := negLaplacianH2 u2
  have hlu_div : IsDivFree lu := fun k => by
    have heq : ∑ i : Fin 3, (torusFreq k i : ℂ) * (lu i).coeff k =
        ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) * ∑ i : Fin 3, (torusFreq k i : ℂ) * (u i).coeff k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp [lu, u2, coeff_negLaplacianH2]; ring
    rw [heq, hu_div k, mul_zero]
  have hlu_real : IsRealVec lu := fun i k => by
    simp [lu, u2, coeff_negLaplacianH2, norm_neg, torusFreq_neg, hu_real i k]
  -- Drop `ℙ` because `-Δ u` is divergence-free, then write as physical-space integral!
  have hdrop : (⟪inclusionVec h02 (lerayConvHm 3 le_rfl u u), lu⟫_ℂ).re =
      ∫ x : UnitAddTorus (Fin 3), ∑ i : Fin 3, ∑ j : Fin 3,
        (toL2VecEquiv 3 u0 j x).re *
        (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (u1 i)) x).re *
        (toL2VecEquiv 3 lu i x).re := by
    have hcoeff_eq : ∀ i k, (inclusionVec h02 (lerayConvHm 3 le_rfl u u) i).coeff k =
        leraySymbol k (fun l => convectiveCoeff u0 u1 l k) i := fun i k => by
      have h01_eq : inclusionVec h01 u1 = u0 := by
        apply PiLp.ext; intro m; apply PeriodicSobolev.ext_coeff; intro k'; simp [u0, u1]
      have hinc1 : inclusionVec (by norm_num : (0 : ℝ) ≤ 3) u = inclusionVec h01 u1 := by
        apply PiLp.ext; intro m; apply PeriodicSobolev.ext_coeff; intro k'; simp [u1]
      have h1 := congrArg (fun x : PeriodicSobolevVec 3 (-3) => (x i).coeff k)
        (inclusionVec_lerayConvHm 3 le_rfl u u)
      simp only [coeff_inclusionVec, coeff_lerayConvCLM] at h1
      rw [hinc1] at h1
      rw [coeff_inclusionVec]
      refine h1.trans ?_; congr 1; funext l
      rw [← h01_eq]
      exact (convectiveCoeff_eq_divConvectiveCoeff (isDivFree_inclusionVec h13 hu_div) u1 l k).symm
    have hdrop_ip : ⟪inclusionVec h02 (lerayConvHm 3 le_rfl u u), lu⟫_ℂ =
        ⟪WithLp.toLp 2 fun i : Fin 3 =>
          ∑ j : Fin 3, PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2)
            (mulCLM (by norm_num : (3 : ℝ) < 2 * 2) (u2 j) (partialDerivH3 j (u i))), lu⟫_ℂ := by
      have hP_self : lerayProjCLM 3 0 lu = lu := (isDivFree_iff_lerayProjCLM_eq_self lu).mp hlu_div
      let convVec : PeriodicSobolevVec 3 0 := WithLp.toLp 2 fun i : Fin 3 =>
        ∑ j : Fin 3, PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2)
          (mulCLM (by norm_num : (3 : ℝ) < 2 * 2) (u2 j) (partialDerivH3 j (u i)))
      have hP_eq : inclusionVec h02 (lerayConvHm 3 le_rfl u u) = lerayProjCLM 3 0 convVec := by
        apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
        rw [hcoeff_eq i k, coeff_lerayProjCLM]
        congr 1; funext l
        rw [PeriodicSobolev.coeff_sum]; unfold convectiveCoeff
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [PeriodicSobolev.coeff_inclusionCLM, mulCLM_apply, FluidKinetic.coeff_mul]
        exact tsum_congr fun m => by simp [u0, u1, u2, coeff_partialDerivH3, coeff_partialDerivH1]
      rw [hP_eq, inner_lerayProjCLM_left, hP_self]
    rw [hdrop_ip, PiLp.inner_apply, Complex.re_sum]
    have hterm : ∀ i : Fin 3,
        (⟪∑ j : Fin 3, PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2)
            (mulCLM (by norm_num : (3 : ℝ) < 2 * 2) (u2 j) (partialDerivH3 j (u i))), lu i⟫_ℂ).re =
        ∑ j : Fin 3, ∫ x : UnitAddTorus (Fin 3),
          (toL2VecEquiv 3 u0 j x).re *
          (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (u1 i)) x).re *
          (toL2VecEquiv 3 lu i x).re := fun i => by
      rw [sum_inner, Complex.re_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← (PeriodicSobolev.toL2Equiv 3).inner_map_map, L2.inner_def,
          ← Complex.reCLM_apply,
          ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner _ _)]
      refine integral_congr_ae ?_
      have hmul := ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ)
        (toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2)
          (mulCLM (by norm_num : (3 : ℝ) < 2 * 2) (u2 j) (partialDerivH3 j (u i))))
      rw [toLp_toContinuousMapCLM, mulCLM_apply, toContinuousMapCLM_mul] at hmul
      have h1 := ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ)
        (toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) (u2 j))
      rw [toLp_toContinuousMapCLM] at h1
      have h2 := ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ)
        (toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) (partialDerivH3 j (u i)))
      rw [toLp_toContinuousMapCLM] at h2
      have hru := (PeriodicSobolev.isRealValued_iff_toL2_ae_real (by norm_num : (0 : ℝ) ≤ 2) (u2 j)).mp
        (isRealVec_inclusionVec h23 hu_real j)
      have hrd_real : PeriodicSobolev.IsRealValued (partialDerivH3 j (u i)) := fun k => by
        simp [coeff_partialDerivH3, torusFreq_neg, hu_real i k]
        left; left; exact (map_ofNat (starRingEnd ℂ) 2).symm
      have hrd := (PeriodicSobolev.isRealValued_iff_toL2_ae_real (by norm_num : (0 : ℝ) ≤ 2) (partialDerivH3 j (u i))).mp
        hrd_real
      have hrl := (PeriodicSobolev.isRealValued_iff_toL2_ae_real le_rfl (lu i)).mp (hlu_real i)
      rw [toL2CLM_zero_eq] at hrl
      have heq_u : PeriodicSobolev.toL2CLM (by norm_num : (0 : ℝ) ≤ 2) (u2 j) = toL2VecEquiv 3 u0 j := by
        change PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2) (u2 j)) =
          PeriodicSobolev.toL2Equiv 3 (u0 j)
        congr 1; apply PeriodicSobolev.ext_coeff; intro k; simp [u2, u0]
      have heq_d : PeriodicSobolev.toL2CLM (by norm_num : (0 : ℝ) ≤ 2) (partialDerivH3 j (u i)) =
          PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (u1 i)) := by
        change PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2) (partialDerivH3 j (u i))) =
          PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (u1 i))
        congr 1; apply PeriodicSobolev.ext_coeff; intro k; simp [u1, coeff_partialDerivH3, coeff_partialDerivH1]
      have heq_m : PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2)
            (mulCLM (by norm_num : (3 : ℝ) < 2 * 2) (u2 j) (partialDerivH3 j (u i)))) =
          PeriodicSobolev.toL2CLM (by norm_num : (0 : ℝ) ≤ 2)
            (FluidKinetic.mul (by norm_num : (3 : ℝ) < 2 * 2) (u2 j) (partialDerivH3 j (u i))) := by
        rw [← mulCLM_apply]; rfl
      rw [heq_u] at h1 hru; rw [heq_d] at h2 hrd; rw [← heq_m] at hmul
      filter_upwards [hmul, h1, h2, hru, hrd, hrl] with x hmx h1x h2x hrux hrdx hrlx
      simp only [Complex.reCLM_apply, RCLike.inner_apply, hmx, ContinuousMap.mul_apply, ← h1x, ← h2x]
      rw [show toL2VecEquiv 3 u0 j x = ((toL2VecEquiv 3 u0 j x).re : ℂ) from Complex.ext rfl hrux,
          show PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (u1 i)) x =
            ((PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (u1 i)) x).re : ℂ) from Complex.ext rfl hrdx,
          show toL2VecEquiv 3 lu i x = ((toL2VecEquiv 3 lu i x).re : ℂ) from Complex.ext rfl hrlx]
      simp [← Complex.ofReal_mul]
      change (PeriodicSobolev.toL2Equiv 3 (lu i) x).re *
          ((toL2VecEquiv 3 u0 j x).re *
            (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (u1 i)) x).re) =
        (toL2VecEquiv 3 u0 j x).re *
          (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (u1 i)) x).re *
          (PeriodicSobolev.toL2Equiv 3 (lu i) x).re
      ring
    simp_rw [hterm]
    have hint_ij : ∀ i j : Fin 3, Integrable (fun x =>
        (toL2VecEquiv 3 u0 j x).re *
        (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (u1 i)) x).re *
        (toL2VecEquiv 3 lu i x).re) volume := fun i j => by
      set M := linfNormVec (by norm_num : (3 : ℝ) < 2 * 3) u
      have hw_ae : ∀ᵐ x ∂volume, |(toL2VecEquiv 3 u0 j x).re| ≤ M := by
        have h1 := ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ)
          (toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 3) (u j))
        rw [toLp_toContinuousMapCLM] at h1
        exact h1.mono fun x hx => (Complex.abs_re_le_norm _).trans
          (by rw [show toL2VecEquiv 3 u0 j x = toContinuousMapCLM _ (u j) x from hx]
              exact norm_apply_le_linfNormVec _ u x j)
      exact (((Lp.memLp (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (u1 i)))).integrable_mul
        (Lp.memLp (toL2VecEquiv 3 lu i))).norm.mul_const M).mono'
        (((Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).mul
          (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))).mul
          (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)))
        (by
          filter_upwards [hw_ae] with x hx
          rw [norm_mul, norm_mul, Pi.mul_apply, norm_mul]
          calc ‖(toL2VecEquiv 3 u0 j x).re‖ *
                  ‖(PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (u1 i)) x).re‖ *
                  ‖(toL2VecEquiv 3 lu i x).re‖
              ≤ M * ‖PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (u1 i)) x‖ *
                  ‖toL2VecEquiv 3 lu i x‖ :=
                mul_le_mul (mul_le_mul hx (Complex.abs_re_le_norm _) (abs_nonneg _) (linfNormVec_nonneg _ _))
                  (Complex.abs_re_le_norm _) (abs_nonneg _) (mul_nonneg (linfNormVec_nonneg _ _) (norm_nonneg _))
            _ = _ := by ring)
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j]
    exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hint_ij i j).symm
  rw [hdrop]
  -- Apply three-factor Hölder + mean-zero `L^s` interpolation on `∂_j u_i`!
  have hu_fin : velELqNorm q u0 ≠ ⊤ :=
    ((velELqNorm_le_linfNormVec (by norm_num : (3 : ℝ) < 2 * 3) u).trans_lt ENNReal.ofReal_lt_top).ne
  have hterm : ∀ i j : Fin 3,
      ∫⁻ x : UnitAddTorus (Fin 3),
        ‖(toL2VecEquiv 3 u0 j x).re‖ₑ *
        ‖(PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (u1 i)) x).re‖ₑ *
        ‖(toL2VecEquiv 3 lu i x).re‖ₑ ≤
      ENNReal.ofReal (sobolevL6GradConst ^ θ * (velELqNorm q u0).toReal *
        Real.sqrt (gradNormSq u0) ^ (1 - θ) * ‖lu‖ ^ (1 + θ)) := fun i j => by
    let s : ℝ := 2 / (1 - 2 * θ / 3)
    have hθ0 : 0 ≤ θ := serrinTheta_nonneg q
    have hθ1 : θ ≤ 1 := (serrinTheta_lt_one hpq).le
    have hfu_le : eLpNorm (fun x => (toL2VecEquiv 3 u0 j x).re) q volume ≤ velELqNorm q u0 :=
      eLpNorm_comp_le_velELqNorm u0 j
    have hhold := integral_mul_three_le_holder hpq
      (f := fun x => (toL2VecEquiv 3 u0 j x).re)
      (g := fun x => (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (u1 i)) x).re)
      (h := fun x => (toL2VecEquiv 3 lu i x).re)
      (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      (lt_of_le_of_lt hfu_le (lt_top_iff_ne_top.mpr hu_fin)).ne
    have hgd : eLpNorm (fun x => (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (u1 i)) x).re)
        (ENNReal.ofReal s) volume ≤
        ENNReal.ofReal (sobolevL6GradConst ^ θ *
          Real.sqrt (gradNormSq u0) ^ (1 - θ) * ‖lu‖ ^ θ) := by
      let h2_eq : PeriodicSobolev 3 (1 + 1) = PeriodicSobolev 3 2 :=
        congrArg (PeriodicSobolev 3) (by norm_num : (1 : ℝ) + 1 = 2)
      let df : PeriodicSobolev 3 1 := partialDerivCLM j 1 (h2_eq.mpr (u2 i))
      have hdf_coeff : ∀ k, df.coeff k = Complex.I * (torusFreq k j : ℂ) * (u i).coeff k := fun k => by
        rw [coeff_partialDerivCLM, coeff_mpr_sobolev (by norm_num : (2 : ℝ) = 1 + 1) h2_eq (u2 i) k, coeff_inclusionVec]
      have hinc_df : PeriodicSobolev.inclusionCLM h01 df = partialDerivH1 j (u1 i) := by
        apply PeriodicSobolev.ext_coeff; intro k
        rw [PeriodicSobolev.coeff_inclusionCLM, hdf_coeff, coeff_partialDerivH1, coeff_inclusionVec]
      have h1 : eLpNorm (fun x => (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (u1 i)) x).re)
          (ENNReal.ofReal s) volume ≤
          eLpNorm (fun x => PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.inclusionCLM h01 df) x)
            (ENNReal.ofReal s) volume :=
        eLpNorm_mono (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) fun x => by
          rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans_eq (by rw [hinc_df])
      have hdf_real : PeriodicSobolev.IsRealValued df := fun k => by
        rw [hdf_coeff, hdf_coeff, torusFreq_neg]
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, hu_real i k,
          PiLp.neg_apply, Complex.ofReal_neg]
        ring
      have h2 := eLpNorm_Ls_grad_of_mean_zero (f := df) hdf_real
        (by rw [hdf_coeff]; simp) hθ0 hθ1
      refine (h1.trans h2).trans (ENNReal.ofReal_le_ofReal ?_)
      have hl2 : ‖PeriodicSobolev.inclusionCLM h01 df‖ ≤ Real.sqrt (gradNormSq u0) := by
        rw [hinc_df]
        have h01_eq : inclusionVec h01 u1 = u0 := by
          apply PiLp.ext; intro m; apply PeriodicSobolev.ext_coeff; intro k'; simp [u0, u1]
        exact h01_eq ▸ norm_partialDerivH1_le_sqrt_grad (v := u1) i j
      have hgr' : Real.sqrt (∑ l : Fin 3, ‖partialDerivH1 l df‖ ^ 2) ≤ ‖lu‖ :=
        sqrt_sum_partialDeriv_partialDeriv_le_negLaplacian u2 i j
      have hC := sobolevL6GradConst_pos
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hl2 (sub_nonneg.mpr hθ1)) (by positivity))
        (Real.rpow_le_rpow (Real.sqrt_nonneg _) hgr' hθ0) (by positivity) (by positivity)
    have hhl : eLpNorm (fun x => (toL2VecEquiv 3 lu i x).re) 2 volume ≤ ENNReal.ofReal ‖lu‖ := by
      have h1 : eLpNorm (fun x => (toL2VecEquiv 3 lu i x).re) 2 volume ≤
          eLpNorm (fun x => PeriodicSobolev.toL2Equiv 3 (lu i) x) 2 volume :=
        eLpNorm_mono (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) fun x => by
          rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
      rw [eLpNorm_two_toL2] at h1
      exact h1.trans (ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le lu i))
    refine hhold.trans ?_
    calc _ ≤ ENNReal.ofReal (velELqNorm q u0).toReal *
          ENNReal.ofReal (sobolevL6GradConst ^ θ * Real.sqrt (gradNormSq u0) ^ (1 - θ) * ‖lu‖ ^ θ) *
          ENNReal.ofReal ‖lu‖ := by
          gcongr; rwa [ENNReal.ofReal_toReal hu_fin]
      _ = ENNReal.ofReal (sobolevL6GradConst ^ θ * (velELqNorm q u0).toReal *
            Real.sqrt (gradNormSq u0) ^ (1 - θ) * ‖lu‖ ^ (1 + θ)) := by
          have hC := sobolevL6GradConst_pos
          rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow : ‖lu‖ ^ θ * ‖lu‖ = ‖lu‖ ^ (1 + θ) := by
            rw [add_comm, Real.rpow_add_one' (norm_nonneg _) (by linarith)]
          calc _ = sobolevL6GradConst ^ θ * (velELqNorm q u0).toReal *
                  Real.sqrt (gradNormSq u0) ^ (1 - θ) * (‖lu‖ ^ θ * ‖lu‖) := by ring
            _ = _ := by rw [hpow]
  have hL_enn : ENNReal.ofReal |∫ x : UnitAddTorus (Fin 3), ∑ i : Fin 3, ∑ j : Fin 3,
      (toL2VecEquiv 3 u0 j x).re *
      (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (u1 i)) x).re *
      (toL2VecEquiv 3 lu i x).re| ≤
      ∑ i : Fin 3, ∑ j : Fin 3, ∫⁻ x : UnitAddTorus (Fin 3),
        ‖(toL2VecEquiv 3 u0 j x).re‖ₑ *
        ‖(PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (u1 i)) x).re‖ₑ *
        ‖(toL2VecEquiv 3 lu i x).re‖ₑ := by
    refine ofReal_abs_integral_le_lintegral.trans ?_
    calc _ ≤ ∫⁻ x, ∑ i : Fin 3, ∑ j : Fin 3,
            ‖(toL2VecEquiv 3 u0 j x).re‖ₑ *
            ‖(PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (u1 i)) x).re‖ₑ *
            ‖(toL2VecEquiv 3 lu i x).re‖ₑ :=
          lintegral_mono fun x => ofReal_abs_sum_sum_mul3_le Finset.univ Finset.univ
            (fun _ j => (toL2VecEquiv 3 u0 j x).re)
            (fun i j => (PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (u1 i)) x).re)
            (fun i _ => (toL2VecEquiv 3 lu i x).re)
      _ = _ := by
          rw [lintegral_finsetSum' (f := fun i x => ∑ j : Fin 3,
              ‖(toL2VecEquiv 3 u0 j x).re‖ₑ *
              ‖(PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (u1 i)) x).re‖ₑ *
              ‖(toL2VecEquiv 3 lu i x).re‖ₑ) _ fun i _ =>
            Finset.aemeasurable_fun_sum _ fun j _ =>
              (((Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).enorm.mul
                (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).enorm).mul
                (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).enorm)]
          refine Finset.sum_congr rfl fun i _ =>
            lintegral_finsetSum' (f := fun j x =>
              ‖(toL2VecEquiv 3 u0 j x).re‖ₑ *
              ‖(PeriodicSobolev.toL2Equiv 3 (partialDerivH1 j (u1 i)) x).re‖ₑ *
              ‖(toL2VecEquiv 3 lu i x).re‖ₑ) _ fun j _ =>
              (((Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).enorm.mul
                (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).enorm).mul
                (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).enorm)
  have hfin_enn := hL_enn.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j)
  have hC := sobolevL6GradConst_pos
  have hrhs_eq : ∑ _i : Fin 3, ∑ _j : Fin 3,
      ENNReal.ofReal (sobolevL6GradConst ^ θ * (velELqNorm q u0).toReal *
        Real.sqrt (gradNormSq u0) ^ (1 - θ) * ‖lu‖ ^ (1 + θ)) =
      ENNReal.ofReal (serrinConst q * (velELqNorm q u0).toReal *
        Real.sqrt (gradNormSq u0) ^ (1 - θ) * ‖lu‖ ^ (1 + θ)) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; unfold serrinConst; ring
  rw [hrhs_eq] at hfin_enn
  exact (ENNReal.ofReal_le_ofReal_iff (by unfold serrinConst; positivity)).mp hfin_enn

/-- **Serrin Enstrophy Dissipation Absorption**: for any Prodi–Serrin pair `(p, q)`, `ε > 0`,
and real divergence-free `u ∈ H³(𝕋³)³`,
`|Re ⟨B(u, u), -Δ u⟩_{L²}| ≤ ε * ‖-Δ u‖_{L²}² + serrinYoungConst p q ε * ‖u‖_{L^q}^p * ‖∇ u‖_{L²}²`. -/
theorem abs_re_inner_lerayConvHm_negLaplacian_young {p : ℝ} {q : ℝ≥0∞}
    (hpq : IsProdiSerrinPair p q) {ε : ℝ} (hε : 0 < ε)
    {u : PeriodicSobolevVec 3 3} (hu_real : IsRealVec u) (hu_div : IsDivFree u) :
    let h03 : (0 : ℝ) ≤ 3 := by norm_num
    let h23 : (2 : ℝ) ≤ 3 := by norm_num
    let h02 : (0 : ℝ) ≤ (3 : ℝ) - 1 := by norm_num
    |(⟪inclusionVec h02 (lerayConvHm 3 le_rfl u u),
        negLaplacianH2 (inclusionVec h23 u)⟫_ℂ).re| ≤
      ε * ‖negLaplacianH2 (inclusionVec h23 u)‖ ^ 2 +
        serrinYoungConst p q ε * (velELqNorm q (inclusionVec h03 u)).toReal ^ p *
          gradNormSq (inclusionVec h03 u) := by
  intro h03 h23 h02
  have h1 := abs_re_inner_lerayConvHm_negLaplacian_le hpq hu_real hu_div
  have h2 := serrin_young_absorb hpq hε
    (A := (velELqNorm q (inclusionVec h03 u)).toReal)
    (B := Real.sqrt (gradNormSq (inclusionVec h03 u)))
    (D := ‖negLaplacianH2 (inclusionVec h23 u)‖)
    ENNReal.toReal_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  rw [Real.sq_sqrt (gradNormSq_nonneg _)] at h2
  exact h1.trans h2

/-! ## Conservation of Spatial Mean for Leray–Hopf Weak Solutions -/

/-- Every Leray–Hopf weak solution conserves the spatial mean mode `k = 0`:
`(u t i).coeff 0 = (u₀ i).coeff 0` for all `t ≥ 0` and `i : Fin 3`. -/
theorem IsLerayHopfWeakSolution.coeff_zero_eq {ν : ℝ} {u₀ : PeriodicSobolevVec 3 0}
    {u : ℝ → PeriodicSobolevVec 3 0} (hu : IsLerayHopfWeakSolution ν u₀ u)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin 3) :
    (u t i).coeff 0 = (u₀ i).coeff 0 := by
  let e : PeriodicSobolevVec 3 3 := modeVec 3 i 0
  have he_real : IsRealVec e := fun j k => by
    simp only [e, modeVec]; split_ifs
    · simp only [PeriodicSobolev.coeff_mode]
      by_cases hk : k = 0 <;> simp [hk]
    · simp
  have he_div : IsDivFree e := fun k => by
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [e, modeVec]; split_ifs
    · simp only [PeriodicSobolev.coeff_mode]
      by_cases hk : k = 0 <;> simp [hk]
    · simp
  have hwb := hu.weak_eq_boundary ht (φ := fun _ => e) (φ' := fun _ => 0)
    (fun s _ => hasDerivWithinAt_const s (Icc 0 t) e)
    continuousOn_const (fun _ _ => ⟨he_real, he_div⟩)
  have hlap0 : negLaplacianH3 e = 0 := by
    apply PiLp.ext; intro j; apply PeriodicSobolev.ext_coeff; intro k
    simp only [e, modeVec, coeff_negLaplacianH3, PiLp.zero_apply, PeriodicSobolev.coeff_zero]
    split_ifs
    · simp only [PeriodicSobolev.coeff_mode]
      by_cases hk : k = 0 <;> simp [hk]
    · simp
  have hconv0 : ∀ s : ℝ, convectiveTrilinDiv (u s) (u s) e = 0 := fun s => by
    unfold convectiveTrilinDiv
    suffices h : (∑ i : Fin 3, ∑ j : Fin 3,
        ∑' k : Fin 3 → ℤ,
          conj ((partialDerivH3 j (e i)).coeff k) *
            -(∑' m : Fin 3 → ℤ, (u s j).coeff m * (u s i).coeff (k - m))) = 0 by
      rw [h, Complex.zero_re]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have hpd0 : partialDerivH3 j (e i) = 0 := by
      apply PeriodicSobolev.ext_coeff; intro k
      simp only [e, modeVec, coeff_partialDerivH3, PeriodicSobolev.coeff_zero]
      split_ifs
      · simp only [PeriodicSobolev.coeff_mode]
        by_cases hk : k = 0 <;> simp [hk]
      · simp
    simp [hpd0]
  simp only [hlap0, hconv0, map_zero, inner_zero_right, Complex.zero_re,
    intervalIntegral.integral_zero, mul_zero, sub_zero, add_zero] at hwb
  have hinner_e : ∀ w : PeriodicSobolevVec 3 0,
      (⟪w, inclusionVec (by norm_num : (0 : ℝ) ≤ 3) e⟫_ℂ).re = ((w i).coeff 0).re := fun w => by
    rw [PiLp.inner_apply, Complex.re_sum, Finset.sum_eq_single i]
    · rw [PeriodicSobolev.inner_eq_tsum, tsum_eq_single 0]
      · simp [e, modeVec, PeriodicSobolev.coeff_mode]
      · intro k hk; simp [e, modeVec, PeriodicSobolev.coeff_mode, hk]
    · intro j _ hji; simp [e, modeVec, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hinner_e (u t), hinner_e u₀] at hwb
  have him_ut : ((u t i).coeff 0).im = 0 := by
    have := hu.isReal t ht i 0; simp only [neg_zero] at this
    exact Complex.conj_eq_iff_im.mp this.symm
  have him_u0 : ((u₀ i).coeff 0).im = 0 := by
    have := hu.init_eq ▸ hu.isReal 0 le_rfl i 0; simp only [neg_zero] at this
    exact Complex.conj_eq_iff_im.mp this.symm
  exact Complex.ext (by linarith [hwb]) (by rw [him_ut, him_u0])

end

end TruthMines.Core.Analysis.FluidKinetic.NavierStokes
