module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import TruthMines.Core.Analysis.FluidKinetic.NavierStokes.Galerkin

/-!
# Global Leray–Hopf Weak Solutions for 3D Periodic Incompressible Navier–Stokes

This module proves the global existence of Leray–Hopf weak solutions on `[0, ∞)` for the 3D
periodic incompressible Navier–Stokes equations on `𝕋³ = (ℝ/ℤ)³` with viscosity `ν > 0` and
arbitrary real-valued divergence-free initial data `u₀ ∈ L²_σ(𝕋³)`, following Temam
(*Navier–Stokes Equations*, Ch. III §3, Theorem 3.1) and Robinson–Rodrigo–Sadowski
(*The Three-Dimensional Navier–Stokes Equations*, Ch. 4, Theorems 4.4 and 4.6).

Main results:
* `IsLerayHopfWeakSolution`: definition of a global Leray–Hopf weak solution on `[0, ∞)`
  (reality, divergence-free condition, initial datum `u(0) = u₀`, weak continuity in `L²(𝕋³)³`,
  `L²_loc([0, ∞); H¹(𝕋³)³)` dissipation bound, strong energy inequality from `s = 0` and
  `volume`-a.e. `s ∈ [0, ∞)` for all `t ≥ s`, and weak momentum identity against `C¹` real
  divergence-free `H³(𝕋³)³` test functions).
* `IsLerayHopfWeakSolution.weak_eq`, `IsLerayHopfWeakSolution.weak_eq_integral`, and
  `IsLerayHopfWeakSolution.aestronglyMeasurable`.
* `exists_lerayHopf_weak_solution_with_approximation`: extracts a strictly monotone Galerkin
  subsequence `φ` converging uniformly on every `[0, T]` in `H⁻³(𝕋³)³`, strongly in
  `L²([0, T]; L²(𝕋³)³)`, and weakly in `L²(𝕋³)³` at every `t ≥ 0` to a global Leray–Hopf weak
  solution `u`.
* `exists_lerayHopf_weak_solution`: global existence of a Leray–Hopf weak solution for every
  `ν > 0` and real divergence-free `u₀ ∈ H⁰(𝕋³)³`.
* `exists_h1_lift_of_lerayHopf`: measurable `H¹(𝕋³)³` lift of a Leray–Hopf weak solution with
  `L²_loc([0, ∞); H¹(𝕋³)³)` integrability and energy inequality in terms of `partialDerivH1`.
* Non-vacuous witnesses: `singleModeInit` / `singleModeSolution` (explicit exact decaying
  Leray–Hopf solution with exact energy equality and strict decay) and `crossModeInit`
  (divergence-free initial datum with nonzero nonlinear Leray–convective term and strictly
  positive viscous dissipation for every Leray–Hopf solution).
-/

@[expose] public section

namespace TruthMines.Core.Analysis.FluidKinetic.NavierStokes

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate InnerProductSpace ENNReal NNReal TruthMines.Core.EuclideanPeriodization

/-! ## Leray–Hopf Weak Solution Definition -/

/-- A global Leray–Hopf weak solution of the 3D periodic incompressible Navier–Stokes equations
on `[0, ∞)` with viscosity `ν` and initial datum `u₀ ∈ H⁰(𝕋³)³`, satisfying the strong energy
inequality from `s = 0` (`energy_ineq`, with `init_eq`) and from `volume`-a.e. `s ∈ [0, ∞)`
(equivalently a.e. `s > 0`, `ae_energy_ineq`) for all `t ≥ s`. -/
structure IsLerayHopfWeakSolution (ν : ℝ) (u₀ : PeriodicSobolevVec 3 0)
    (u : ℝ → PeriodicSobolevVec 3 0) : Prop where
  isReal : ∀ t ≥ 0, IsRealVec (u t)
  isDivFree : ∀ t ≥ 0, IsDivFree (u t)
  init_eq : u 0 = u₀
  weak_continuousOn : ∀ w : PeriodicSobolevVec 3 0,
    ContinuousOn (fun t => (⟪u t, w⟫_ℂ).re) (Ici 0)
  integrable_gradNormSq : ∀ t ≥ 0,
    Integrable (fun s => gradNormSq (u s)) (volume.restrict (Icc 0 t))
  ae_hasFiniteGradNorm : ∀ t ≥ 0,
    ∀ᵐ s ∂(volume.restrict (Icc 0 t)), HasFiniteGradNorm (u s)
  energy_ineq : ∀ t ≥ 0,
    (1 / 2 : ℝ) * ‖u t‖ ^ 2 + ν * ∫ s in (0 : ℝ)..t, gradNormSq (u s) ≤ (1 / 2 : ℝ) * ‖u₀‖ ^ 2
  ae_energy_ineq : ∀ᵐ s ∂(volume.restrict (Ici 0)), ∀ t ≥ s,
    (1 / 2 : ℝ) * ‖u t‖ ^ 2 + ν * ∫ τ in s..t, gradNormSq (u τ) ≤ (1 / 2 : ℝ) * ‖u s‖ ^ 2
  weak_eq_boundary : ∀ {T : ℝ}, 0 ≤ T →
    ∀ {φ φ' : ℝ → PeriodicSobolevVec 3 3},
      (∀ t ∈ Icc 0 T, HasDerivWithinAt φ (φ' t) (Icc 0 T) t) →
      ContinuousOn φ' (Icc 0 T) →
      (∀ t ∈ Icc 0 T, IsRealVec (φ t) ∧ IsDivFree (φ t)) →
      (⟪u T, inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (φ T)⟫_ℂ).re -
          (⟪u₀, inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (φ 0)⟫_ℂ).re -
          (∫ t in (0 : ℝ)..T,
            (⟪u t, inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (φ' t)⟫_ℂ).re) +
          ν * (∫ t in (0 : ℝ)..T,
            (⟪u t, inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (negLaplacianH3 (φ t))⟫_ℂ).re) +
          (∫ t in (0 : ℝ)..T, convectiveTrilinDiv (u t) (u t) (φ t)) = 0

/-- Weak formulation for test functions vanishing at `t = T`. -/
theorem IsLerayHopfWeakSolution.weak_eq {ν : ℝ} {u₀ : PeriodicSobolevVec 3 0}
    {u : ℝ → PeriodicSobolevVec 3 0} (hu : IsLerayHopfWeakSolution ν u₀ u)
    {T : ℝ} (hT : 0 ≤ T)
    {φ φ' : ℝ → PeriodicSobolevVec 3 3}
    (hφ_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt φ (φ' t) (Icc 0 T) t)
    (hφ'_cont : ContinuousOn φ' (Icc 0 T))
    (hφ_admissible : ∀ t ∈ Icc 0 T, IsRealVec (φ t) ∧ IsDivFree (φ t))
    (hφT : φ T = 0) :
    -(∫ t in (0 : ℝ)..T,
        (⟪u t, inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (φ' t)⟫_ℂ).re) +
        ν * (∫ t in (0 : ℝ)..T,
          (⟪u t, inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (negLaplacianH3 (φ t))⟫_ℂ).re) +
        (∫ t in (0 : ℝ)..T, convectiveTrilinDiv (u t) (u t) (φ t)) =
      (⟪u₀, inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (φ 0)⟫_ℂ).re := by
  have h := hu.weak_eq_boundary hT hφ_deriv hφ'_cont hφ_admissible
  rw [hφT, map_zero, inner_zero_right, Complex.zero_re, zero_sub] at h
  linarith [h]

/-- Leray–Hopf weak momentum identity with the convective term written as a physical-space
integral over `𝕋³` (time-derivative, viscous, and initial-data terms remain `H⁰` inner products). -/
theorem IsLerayHopfWeakSolution.weak_eq_integral {ν : ℝ} {u₀ : PeriodicSobolevVec 3 0}
    {u : ℝ → PeriodicSobolevVec 3 0} (hu : IsLerayHopfWeakSolution ν u₀ u)
    {T : ℝ} (hT : 0 ≤ T)
    {φ φ' : ℝ → PeriodicSobolevVec 3 3}
    (hφ_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt φ (φ' t) (Icc 0 T) t)
    (hφ'_cont : ContinuousOn φ' (Icc 0 T))
    (hφ_admissible : ∀ t ∈ Icc 0 T, IsRealVec (φ t) ∧ IsDivFree (φ t))
    (hφT : φ T = 0) :
    -(∫ t in (0 : ℝ)..T,
        (⟪u t, inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (φ' t)⟫_ℂ).re) +
        ν * (∫ t in (0 : ℝ)..T,
          (⟪u t, inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (negLaplacianH3 (φ t))⟫_ℂ).re) +
        (∫ t in (0 : ℝ)..T,
          -∫ x : UnitAddTorus (Fin 3),
            ∑ i : Fin 3, ∑ j : Fin 3,
              (toL2VecEquiv 3 (u t) j x).re * (toL2VecEquiv 3 (u t) i x).re *
                (toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2)
                  (partialDerivH3 j (φ t i)) x).re) =
      (⟪u₀, inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (φ 0)⟫_ℂ).re := by
  have h := hu.weak_eq hT hφ_deriv hφ'_cont hφ_admissible hφT
  have heq : (∫ t in (0 : ℝ)..T, convectiveTrilinDiv (u t) (u t) (φ t)) =
      ∫ t in (0 : ℝ)..T,
        -∫ x : UnitAddTorus (Fin 3),
          ∑ i : Fin 3, ∑ j : Fin 3,
            (toL2VecEquiv 3 (u t) j x).re * (toL2VecEquiv 3 (u t) i x).re *
              (toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2)
                (partialDerivH3 j (φ t i)) x).re :=
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le hT] at ht
      exact convectiveTrilinDiv_eq_integral (hu.isReal t ht.1) (hu.isReal t ht.1)
        (hφ_admissible t ht).1
  rwa [heq] at h

/-! ## Spectral, Compactness, and Measurability Helpers -/

noncomputable def modeVec (s : ℝ) (i : Fin 3) (k : Fin 3 → ℤ) : PeriodicSobolevVec 3 s :=
  WithLp.toLp 2 fun j : Fin 3 => if j = i then PeriodicSobolev.mode s k else 0

private theorem coeff_modeVec (s : ℝ) (i j : Fin 3) (k m : Fin 3 → ℤ) :
    (modeVec s i k j).coeff m = if j = i ∧ m = k then 1 else 0 := by
  dsimp only [modeVec]
  split_ifs with h1 h2 h3
  · rw [PeriodicSobolev.coeff_mode]; exact ite_eq_left h2.2
  · rw [PeriodicSobolev.coeff_mode]; exact ite_eq_right fun hm => h2 ⟨h1, hm⟩
  · exact absurd h3.1 h1
  · exact PeriodicSobolev.coeff_zero m

private theorem inner_modeVec_right (s : ℝ) (u : PeriodicSobolevVec 3 s)
    (i : Fin 3) (k : Fin 3 → ℤ) :
    ⟪u, modeVec s i k⟫_ℂ =
      (((1 + ‖torusFreq k‖ ^ 2) ^ s : ℝ) : ℂ) * conj ((u i).coeff k) := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · rw [PeriodicSobolev.inner_eq_tsum, tsum_eq_single k]
    · simp [modeVec]
    · intro m hm; simp [modeVec, hm]
  · intro j _ hji; simp [modeVec, hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem norm_coeff_le_sobolev {s : ℝ} (f : PeriodicSobolev 3 s) (k : Fin 3 → ℤ) :
    ‖f.coeff k‖ ≤ sobolevWeight (-s) k * ‖f‖ := by
  have hsq : (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖f.coeff k‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [PeriodicSobolev.norm_sq_eq_tsum]
    exact (PeriodicSobolev.summable_norm_sq f).le_tsum k fun m _ => by positivity
  have hmul : ‖f.coeff k‖ ^ 2 ≤ (1 + ‖torusFreq k‖ ^ 2) ^ (-s) * ‖f‖ ^ 2 := by
    have hpos : 0 < (1 + ‖torusFreq k‖ ^ 2) ^ (-s) :=
      Real.rpow_pos_of_pos (one_add_norm_torusFreq_sq_pos k) (-s)
    calc ‖f.coeff k‖ ^ 2
        = (1 + ‖torusFreq k‖ ^ 2) ^ (-s) * ((1 + ‖torusFreq k‖ ^ 2) ^ s * ‖f.coeff k‖ ^ 2) := by
          rw [← mul_assoc, ← Real.rpow_add (one_add_norm_torusFreq_sq_pos k), neg_add_cancel,
            Real.rpow_zero, one_mul]
      _ ≤ (1 + ‖torusFreq k‖ ^ 2) ^ (-s) * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hpos.le
  rw [← sobolevWeight_sq (-s) k, ← mul_pow] at hmul
  exact le_of_sq_le_sq hmul (mul_nonneg (sobolevWeight_nonneg (-s) k) (norm_nonneg f))

private theorem norm_coeff_le_hneg3 (u : PeriodicSobolevVec 3 (-3))
    (i : Fin 3) (k : Fin 3 → ℤ) :
    ‖(u i).coeff k‖ ≤ sobolevWeight 3 k * ‖u‖ := by
  have h := norm_coeff_le_sobolev (u i) k
  rw [neg_neg] at h
  exact h.trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u i) (sobolevWeight_nonneg 3 k))

private theorem freqCube_mono {R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) :
    freqCube 3 R₁ ⊆ freqCube 3 R₂ := fun k hk => by
  rw [mem_freqCube_iff] at hk ⊢
  intro i
  exact (hk i).trans (by exact_mod_cast hR)

private theorem freqCutoffVec_eq_sum_modeVec (R : ℕ) (u : PeriodicSobolevVec 3 0) :
    freqCutoffVec 0 0 R u =
      ∑ i : Fin 3, ∑ k ∈ freqCube 3 R, ((u i).coeff k) • modeVec 0 i k := by
  refine PiLp.ext fun j => PeriodicSobolev.ext_coeff fun m => ?_
  rw [coeff_freqCutoffVec]
  have hsum : (∑ i : Fin 3, ∑ k ∈ freqCube 3 R, ((u i).coeff k) • modeVec 0 i k) j =
      ∑ i : Fin 3, ∑ k ∈ freqCube 3 R, ((u i).coeff k) • (modeVec 0 i k j) := by
    change (WithLp.ofLp (∑ i : Fin 3, ∑ k ∈ freqCube 3 R, ((u i).coeff k) • modeVec 0 i k)) j = _
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply]
  rw [hsum, PeriodicSobolev.coeff_sum, Finset.sum_eq_single j]
  · rw [PeriodicSobolev.coeff_sum]
    by_cases hm : m ∈ freqCube 3 R
    · rw [Finset.sum_eq_single m]
      · simp [hm, coeff_modeVec]
      · intro k _ hkm; simp [coeff_modeVec, hkm.symm]
      · intro hnot; exact absurd hm hnot
    · rw [ite_eq_right hm]
      symm
      exact Finset.sum_eq_zero fun k hk => by
        have hmk : m ≠ k := fun h => hm (h ▸ hk)
        simp [coeff_modeVec, hmk]
  · intro i _ hij
    rw [PeriodicSobolev.coeff_sum]
    exact Finset.sum_eq_zero fun k _ => by simp [coeff_modeVec, hij.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private theorem continuousOn_coeff_of_weak {u : ℝ → PeriodicSobolevVec 3 0}
    (hw : ∀ w : PeriodicSobolevVec 3 0, ContinuousOn (fun t => (⟪u t, w⟫_ℂ).re) (Ici 0))
    (i : Fin 3) (k : Fin 3 → ℤ) :
    ContinuousOn (fun t => (u t i).coeff k) (Ici 0) := by
  have hre : ContinuousOn (fun t => ((u t i).coeff k).re) (Ici 0) := by
    refine (hw (modeVec 0 i k)).congr fun t _ => ?_
    dsimp only
    rw [inner_modeVec_right, Real.rpow_zero, Complex.ofReal_one, one_mul, Complex.conj_re]
  have him : ContinuousOn (fun t => ((u t i).coeff k).im) (Ici 0) := by
    refine (hw (Complex.I • modeVec 0 i k)).congr fun t _ => ?_
    dsimp only
    rw [inner_smul_right, inner_modeVec_right, Real.rpow_zero, Complex.ofReal_one, one_mul]
    simp [Complex.mul_re, Complex.conj_im]
  refine ((Complex.continuous_ofReal.comp_continuousOn hre).add
    ((Complex.continuous_ofReal.comp_continuousOn him).mul (continuousOn_const (c := Complex.I)))).congr fun t _ => ?_
  exact (Complex.re_add_im ((u t i).coeff k)).symm

/-- Weak continuity in `L²(𝕋³)³` implies strong Bochner measurability on every `[0, t]`. -/
theorem IsLerayHopfWeakSolution.aestronglyMeasurable {ν : ℝ} {u₀ : PeriodicSobolevVec 3 0}
    {u : ℝ → PeriodicSobolevVec 3 0} (hu : IsLerayHopfWeakSolution ν u₀ u)
    {t : ℝ} (_ht : 0 ≤ t) :
    AEStronglyMeasurable u (volume.restrict (Icc 0 t)) := by
  have hcont : ∀ R : ℕ, ContinuousOn (fun s => freqCutoffVec 0 0 R (u s)) (Icc 0 t) := fun R => by
    have heq : (fun s => freqCutoffVec 0 0 R (u s)) =
        fun s => ∑ i : Fin 3, ∑ k ∈ freqCube 3 R, ((u s i).coeff k) • modeVec 0 i k :=
      funext fun s => freqCutoffVec_eq_sum_modeVec R (u s)
    rw [heq]
    exact continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun k _ =>
        ((continuousOn_coeff_of_weak hu.weak_continuousOn i k).mono Icc_subset_Ici_self).smul
          continuousOn_const
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun R => (hcont R).aestronglyMeasurable measurableSet_Icc)
    (ae_of_all _ fun s => tendsto_freqCutoffVec (u s))

private theorem exists_convergent_subseq_vec_hneg3 (u : ℕ → PeriodicSobolevVec 3 0)
    {M : ℝ} (hM : ∀ n, ‖u n‖ ≤ M) :
    ∃ (v : PeriodicSobolevVec 3 (-3)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => inclusionVec (by norm_num : (-3 : ℝ) ≤ 0) (u (φ n))) atTop (nhds v) := by
  have h0 : ∀ n, ‖u n 0‖ ≤ M := fun n => (PiLp.norm_apply_le (u n) 0).trans (hM n)
  obtain ⟨v0, φ0, hφ0, ht0⟩ :=
    exists_convergent_subseq_of_bounded (by norm_num : (-3 : ℝ) < 0) (fun n => u n 0) h0
  have h1 : ∀ n, ‖u (φ0 n) 1‖ ≤ M := fun n => (PiLp.norm_apply_le (u (φ0 n)) 1).trans (hM (φ0 n))
  obtain ⟨v1, φ1, hφ1, ht1⟩ :=
    exists_convergent_subseq_of_bounded (by norm_num : (-3 : ℝ) < 0) (fun n => u (φ0 n) 1) h1
  have h2 : ∀ n, ‖u (φ0 (φ1 n)) 2‖ ≤ M :=
    fun n => (PiLp.norm_apply_le (u (φ0 (φ1 n))) 2).trans (hM (φ0 (φ1 n)))
  obtain ⟨v2, φ2, hφ2, ht2⟩ :=
    exists_convergent_subseq_of_bounded (by norm_num : (-3 : ℝ) < 0)
      (fun n => u (φ0 (φ1 n)) 2) h2
  let v : PeriodicSobolevVec 3 (-3) := WithLp.toLp 2 ![v0, v1, v2]
  let φ : ℕ → ℕ := φ0 ∘ φ1 ∘ φ2
  refine ⟨v, φ, hφ0.comp (hφ1.comp hφ2), ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun n => ‖inclusionVec (by norm_num : (-3 : ℝ) ≤ 0) (u (φ n)) - v‖ ^ 2)
      atTop (nhds 0) := by
    have hcoord : ∀ i : Fin 3,
        Tendsto (fun n => ‖PeriodicSobolev.inclusionCLM (by norm_num : (-3 : ℝ) ≤ 0)
          (u (φ n) i) - v i‖ ^ 2) atTop (nhds 0) := fun i => by
      have hti : Tendsto (fun n => PeriodicSobolev.inclusionCLM (by norm_num : (-3 : ℝ) ≤ 0)
          (u (φ n) i)) atTop (nhds (v i)) := by
        fin_cases i
        · exact ht0.comp (hφ1.comp hφ2).tendsto_atTop
        · exact ht1.comp hφ2.tendsto_atTop
        · exact ht2
      have hn := (tendsto_iff_norm_sub_tendsto_zero.mp hti).pow 2
      simpa only [zero_pow (by norm_num : 2 ≠ 0)] using hn
    have heq : ∀ n, ‖inclusionVec (by norm_num : (-3 : ℝ) ≤ 0) (u (φ n)) - v‖ ^ 2 =
        ∑ i : Fin 3, ‖PeriodicSobolev.inclusionCLM (by norm_num : (-3 : ℝ) ≤ 0)
          (u (φ n) i) - v i‖ ^ 2 := fun n =>
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => PeriodicSobolev 3 (-3)) _
    simp_rw [heq]
    simpa using tendsto_finsetSum Finset.univ fun i _ => hcoord i
  have := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using this

private theorem exists_diagonal_subseq_hneg3 (u : ℕ → ℝ → PeriodicSobolevVec 3 0)
    {M : ℝ} (hM : ∀ N t, 0 ≤ t → ‖u N t‖ ≤ M) (q : ℕ → ℚ) (hq : ∀ m, 0 ≤ q m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ m : ℕ, ∃ v : PeriodicSobolevVec 3 (-3),
        Tendsto (fun n => inclusionVec (by norm_num : (-3 : ℝ) ≤ 0) (u (φ n) (q m)))
          atTop (nhds v) := by
  have hstep : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (τ : ℕ → ℕ) (v : PeriodicSobolevVec 3 (-3)), StrictMono τ ∧
        Tendsto (fun n => inclusionVec (by norm_num : (-3 : ℝ) ≤ 0) (u (ψ (τ n)) (q m)))
          atTop (nhds v) := fun m ψ _ => by
    obtain ⟨v, τ, hτ, ht⟩ :=
      exists_convergent_subseq_vec_hneg3 (fun n => u (ψ n) (q m))
        (fun n => hM (ψ n) (q m) (by exact_mod_cast hq m))
    exact ⟨τ, v, hτ, ht⟩
  let seq : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun m prev =>
      ⟨prev.1 ∘ (hstep m prev.1 prev.2).choose,
        prev.2.comp (hstep m prev.1 prev.2).choose_spec.choose_spec.1⟩
  have hsub_step : ∀ m : ℕ, ∀ n : ℕ, ∃ k ≥ n, (seq (m + 1)).1 n = (seq m).1 k := fun m n =>
    ⟨(hstep m (seq m).1 (seq m).2).choose n,
      (hstep m (seq m).1 (seq m).2).choose_spec.choose_spec.1.id_le n, rfl⟩
  have hsub_le : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → ∀ n, ∃ k, (seq m₂).1 n = (seq m₁).1 k := by
    intro m₁ m₂ hm
    induction hm with
    | refl => exact fun n => ⟨n, rfl⟩
    | @step m _ ih =>
      intro n
      obtain ⟨k₁, _, hk₁⟩ := hsub_step m n
      obtain ⟨k₂, hk₂⟩ := ih k₁
      exact ⟨k₂, hk₁.trans hk₂⟩
  have hmono_diag : StrictMono (fun n => (seq (n + 1)).1 n) := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    obtain ⟨k, hkge, hkeq⟩ := hsub_step (n + 1) (n + 1)
    rw [hkeq]
    exact (seq (n + 1)).2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hkge)
  refine ⟨fun n => (seq (n + 1)).1 n, hmono_diag, fun m => ?_⟩
  let v : PeriodicSobolevVec 3 (-3) := (hstep m (seq m).1 (seq m).2).choose_spec.choose
  have htv : Tendsto (fun n => inclusionVec (by norm_num : (-3 : ℝ) ≤ 0) (u ((seq (m + 1)).1 n) (q m)))
      atTop (nhds v) :=
    (hstep m (seq m).1 (seq m).2).choose_spec.choose_spec.2
  refine ⟨v, ?_⟩
  rw [Metric.tendsto_atTop] at htv ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := htv ε hε
  refine ⟨max K m, fun n hn => ?_⟩
  obtain ⟨k, hk⟩ := hsub_le (Nat.succ_le_succ (le_of_max_le_right hn)) n
  have hkn : n ≤ k := by
    have h1 : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → ∀ j, ∃ r ≥ j, (seq m₂).1 j = (seq m₁).1 r := by
      intro m₁ m₂ hm
      induction hm with
      | refl => exact fun j => ⟨j, le_rfl, rfl⟩
      | @step r _ ih =>
        intro j
        obtain ⟨k₁, hk₁ge, hk₁⟩ := hsub_step r j
        obtain ⟨k₂, hk₂ge, hk₂⟩ := ih k₁
        exact ⟨k₂, hk₁ge.trans hk₂ge, hk₁.trans hk₂⟩
    obtain ⟨r, hrge, hr⟩ := h1 (Nat.succ_le_succ (le_of_max_le_right hn)) n
    have heq : r = k := (seq (m + 1)).2.injective (hr.symm.trans hk)
    exact heq ▸ hrge
  dsimp only
  rw [hk]
  exact hK k ((le_of_max_le_left hn).trans hkn)

private noncomputable def pM (M : ℕ) (u : PeriodicSobolevVec 3 0) : ℝ :=
  ∑ k ∈ freqCube 3 M, ∑ i : Fin 3, ‖(u i).coeff k‖ ^ 2

private noncomputable def gM (M : ℕ) (u : PeriodicSobolevVec 3 0) : ℝ :=
  ∑ k ∈ freqCube 3 M, ‖torusFreq k‖ ^ 2 * ∑ i : Fin 3, ‖(u i).coeff k‖ ^ 2

private theorem pM_nonneg (M : ℕ) (u : PeriodicSobolevVec 3 0) : 0 ≤ pM M u :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem gM_nonneg (M : ℕ) (u : PeriodicSobolevVec 3 0) : 0 ≤ gM M u :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem gM_mono {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (u : PeriodicSobolevVec 3 0) :
    gM M₁ u ≤ gM M₂ u :=
  Finset.sum_le_sum_of_subset_of_nonneg (freqCube_mono hM)
    fun _ _ _ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem pM_le_norm_sq (M : ℕ) (u : PeriodicSobolevVec 3 0) :
    pM M u ≤ ‖u‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => PeriodicSobolev 3 0)]
  unfold pM
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [PeriodicSobolev.norm_sq_eq_tsum]
  have hsum : Summable fun k : Fin 3 → ℤ => ‖(u i).coeff k‖ ^ 2 := by
    simpa only [Real.rpow_zero, one_mul] using PeriodicSobolev.summable_norm_sq (u i)
  have heq : ∑' k : Fin 3 → ℤ, (1 + ‖torusFreq k‖ ^ 2) ^ (0 : ℝ) * ‖(u i).coeff k‖ ^ 2 =
      ∑' k : Fin 3 → ℤ, ‖(u i).coeff k‖ ^ 2 := tsum_congr fun k => by simp
  rw [heq]
  exact hsum.sum_le_tsum (freqCube 3 M) fun _ _ => sq_nonneg _

private theorem gM_le_gradNormSq (M : ℕ) {u : PeriodicSobolevVec 3 0} (hu : HasFiniteGradNorm u) :
    gM M u ≤ gradNormSq u :=
  hu.sum_le_tsum (freqCube 3 M) fun _ _ =>
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem hasFiniteGradNorm_of_galerkin {N : ℕ} {u : PeriodicSobolevVec 3 0}
    (hproj : galerkinProj N 0 u = u) : HasFiniteGradNorm u := by
  refine summable_of_ne_finset_zero (s := freqCube 3 N) fun k hk => ?_
  have hz : ∀ i : Fin 3, (u i).coeff k = 0 := fun i => by
    rw [← hproj, coeff_galerkinProj, ite_eq_right hk]
  simp [hz]

private theorem norm_sq_le_friedrichs (R : ℕ) {w : PeriodicSobolevVec 3 0}
    (hw : HasFiniteGradNorm w) :
    ‖w‖ ^ 2 ≤ pM R w + (1 + 1 / (2 * Real.pi) ^ 2) * freqTailBound 2 R * gradNormSq w := by
  have hsum_w : Summable fun k : Fin 3 → ℤ => ∑ i : Fin 3, ‖(w i).coeff k‖ ^ 2 :=
    summable_sum fun i _ => by
      simpa only [Real.rpow_zero, one_mul] using PeriodicSobolev.summable_norm_sq (w i)
  have hnorm_eq : ‖w‖ ^ 2 = ∑' k : Fin 3 → ℤ, ∑ i : Fin 3, ‖(w i).coeff k‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => PeriodicSobolev 3 0)]
    have hi : ∀ i : Fin 3, ‖w i‖ ^ 2 = ∑' k : Fin 3 → ℤ, ‖(w i).coeff k‖ ^ 2 := fun i => by
      rw [PeriodicSobolev.norm_sq_eq_tsum]; exact tsum_congr fun k => by simp
    simp_rw [hi]
    exact (Summable.tsum_finsetSum fun i _ => by
      simpa only [Real.rpow_zero, one_mul] using PeriodicSobolev.summable_norm_sq (w i)).symm
  rw [hnorm_eq, ← hsum_w.sum_add_tsum_compl (s := freqCube 3 R)]
  refine add_le_add le_rfl ?_
  let cπ : ℝ := 1 + 1 / (2 * Real.pi) ^ 2
  have hcπ_nn : 0 ≤ cπ := by dsimp only [cπ]; positivity
  have htail_le : ∑' k : ↥((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ), ∑ i : Fin 3, ‖(w i).coeff k‖ ^ 2 ≤
      ∑' k : Fin 3 → ℤ, (cπ * freqTailBound 2 R) *
        (‖torusFreq k‖ ^ 2 * ∑ i : Fin 3, ‖(w i).coeff k‖ ^ 2) := by
    rw [show (∑' k : ↥((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ),
        ∑ i : Fin 3, ‖(w i).coeff (k : Fin 3 → ℤ)‖ ^ 2) =
      ∑' k : Fin 3 → ℤ, ((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ).indicator
        (fun k => ∑ i : Fin 3, ‖(w i).coeff k‖ ^ 2) k from
      tsum_subtype ((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ)
        (fun k => ∑ i : Fin 3, ‖(w i).coeff k‖ ^ 2)]
    have hsub : Summable ((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ.indicator
        fun k : Fin 3 → ℤ => ∑ i : Fin 3, ‖(w i).coeff k‖ ^ 2) :=
      hsum_w.indicator _
    refine hsub.tsum_le_tsum (fun k => ?_) (hw.mul_left _)
    by_cases hk : k ∈ freqCube 3 R
    · simp only [Set.indicator_of_notMem (show k ∉ (freqCube 3 R : Set (Fin 3 → ℤ))ᶜ by simp [hk])]
      exact mul_nonneg (mul_nonneg hcπ_nn (freqTailBound_nonneg 2 R))
        (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    · simp only [Set.indicator_of_mem (show k ∈ (freqCube 3 R : Set (Fin 3 → ℤ))ᶜ from hk)]
      have hge := norm_torusFreq_sq_ge_of_not_mem_freqCube hk
      have hpi_pos : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
      have hR1 : (1 : ℝ) ≤ ((R : ℝ) + 1) ^ 2 := by
        have : (1 : ℝ) ≤ (R : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) R]
        nlinarith
      have hge' : (2 * Real.pi * ((R : ℝ) + 1)) ^ 2 ≤ ‖torusFreq k‖ ^ 2 := by
        simpa only [Nat.cast_add, Nat.cast_one] using hge
      have hbase : (2 * Real.pi) ^ 2 ≤ (2 * Real.pi * ((R : ℝ) + 1)) ^ 2 := by
        rw [mul_pow (2 * Real.pi) ((R : ℝ) + 1) 2]
        exact le_mul_of_one_le_right hpi_pos.le hR1
      have h1 : 1 ≤ cπ * freqTailBound 2 R * ‖torusFreq k‖ ^ 2 := by
        have hden : 0 < 1 + (2 * Real.pi * ((R : ℝ) + 1)) ^ 2 := by positivity
        have hft : freqTailBound 2 R = (1 + (2 * Real.pi * ((R : ℝ) + 1)) ^ 2)⁻¹ := by
          unfold freqTailBound
          rw [show (-(2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
          push_cast; rfl
        rw [hft]
        have h2 : 1 + (2 * Real.pi * ((R : ℝ) + 1)) ^ 2 ≤ cπ * ‖torusFreq k‖ ^ 2 := by
          have hstep : 1 + (2 * Real.pi * ((R : ℝ) + 1)) ^ 2 ≤
              cπ * (2 * Real.pi * ((R : ℝ) + 1)) ^ 2 := by
            dsimp only [cπ]
            have hmul : (1 / (2 * Real.pi) ^ 2) * (2 * Real.pi) ^ 2 = 1 := by field_simp
            nlinarith [hbase, hmul]
          exact hstep.trans (mul_le_mul_of_nonneg_left hge' hcπ_nn)
        calc (1 : ℝ) = (1 + (2 * Real.pi * ((R : ℝ) + 1)) ^ 2)⁻¹ *
              (1 + (2 * Real.pi * ((R : ℝ) + 1)) ^ 2) := (inv_mul_cancel₀ hden.ne').symm
          _ ≤ (1 + (2 * Real.pi * ((R : ℝ) + 1)) ^ 2)⁻¹ * (cπ * ‖torusFreq k‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hden.le)
          _ = cπ * (1 + (2 * Real.pi * ((R : ℝ) + 1)) ^ 2)⁻¹ * ‖torusFreq k‖ ^ 2 := by ring
      calc ∑ i : Fin 3, ‖(w i).coeff k‖ ^ 2
          = 1 * ∑ i : Fin 3, ‖(w i).coeff k‖ ^ 2 := (one_mul _).symm
        _ ≤ (cπ * freqTailBound 2 R * ‖torusFreq k‖ ^ 2) * ∑ i : Fin 3, ‖(w i).coeff k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = cπ * freqTailBound 2 R * (‖torusFreq k‖ ^ 2 * ∑ i : Fin 3, ‖(w i).coeff k‖ ^ 2) := by
            ring
  simpa only [gradNormSq, ← tsum_mul_left] using htail_le

private theorem gradNormSq_sub_le {u v : PeriodicSobolevVec 3 0}
    (hu : HasFiniteGradNorm u) (hv : HasFiniteGradNorm v) :
    gradNormSq (u - v) ≤ 2 * gradNormSq u + 2 * gradNormSq v := by
  have hpt : ∀ k : Fin 3 → ℤ,
      ‖torusFreq k‖ ^ 2 * ∑ i : Fin 3, ‖((u - v) i).coeff k‖ ^ 2 ≤
        2 * (‖torusFreq k‖ ^ 2 * ∑ i : Fin 3, ‖(u i).coeff k‖ ^ 2) +
          2 * (‖torusFreq k‖ ^ 2 * ∑ i : Fin 3, ‖(v i).coeff k‖ ^ 2) := fun k => by
    have hsum : ∑ i : Fin 3, ‖((u - v) i).coeff k‖ ^ 2 ≤
        2 * ∑ i : Fin 3, ‖(u i).coeff k‖ ^ 2 + 2 * ∑ i : Fin 3, ‖(v i).coeff k‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      change (u i - v i).coeff k |> fun x => ‖x‖ ^ 2 ≤ _
      rw [PeriodicSobolev.coeff_sub]
      have h1 : ‖(u i).coeff k - (v i).coeff k‖ ≤ ‖(u i).coeff k‖ + ‖(v i).coeff k‖ :=
        norm_sub_le _ _
      nlinarith [norm_nonneg ((u i).coeff k), norm_nonneg ((v i).coeff k),
        norm_nonneg ((u i).coeff k - (v i).coeff k),
        sq_nonneg (‖(u i).coeff k‖ - ‖(v i).coeff k‖)]
    calc ‖torusFreq k‖ ^ 2 * ∑ i : Fin 3, ‖((u - v) i).coeff k‖ ^ 2
        ≤ ‖torusFreq k‖ ^ 2 *
            (2 * ∑ i : Fin 3, ‖(u i).coeff k‖ ^ 2 + 2 * ∑ i : Fin 3, ‖(v i).coeff k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ = _ := by ring
  have hsub : HasFiniteGradNorm (u - v) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      hpt ((hu.mul_left 2).add (hv.mul_left 2))
  calc gradNormSq (u - v)
      ≤ ∑' k, (2 * (‖torusFreq k‖ ^ 2 * ∑ i : Fin 3, ‖(u i).coeff k‖ ^ 2) +
          2 * (‖torusFreq k‖ ^ 2 * ∑ i : Fin 3, ‖(v i).coeff k‖ ^ 2)) :=
        hsub.tsum_le_tsum hpt ((hu.mul_left 2).add (hv.mul_left 2))
    _ = 2 * gradNormSq u + 2 * gradNormSq v := by
        rw [(hu.mul_left 2).tsum_add (hv.mul_left 2), tsum_mul_left, tsum_mul_left]
        rfl


private theorem tendsto_galerkinProj_uniform_on_Icc {T : ℝ} {φ : ℝ → PeriodicSobolevVec 3 3}
    (hφ_cont : ContinuousOn φ (Icc 0 T))
    (hφ_div : ∀ t ∈ Icc 0 T, IsDivFree (φ t)) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t ∈ Icc 0 T,
      ‖galerkinProj N 3 (φ t) - φ t‖ < ε := by
  intro ε hε
  have hcover : Icc 0 T ⊆ ⋃ t ∈ Icc 0 T, {s ∈ Icc 0 T | ‖φ s - φ t‖ < ε / 4} := fun t ht =>
    mem_biUnion ht ⟨ht, by simp [hε]⟩
  have hopen : ∀ t ∈ Icc 0 T,
      IsOpen ((fun s : ↥(Icc 0 T) => ‖φ s.1 - φ t‖) ⁻¹' Iio (ε / 4)) := fun t _ =>
    isOpen_Iio.preimage ((continuous_norm.comp
      ((continuousOn_iff_continuous_domRestrict.mp hφ_cont).sub continuous_const)))
  have hcomp : IsCompact (univ : Set ↥(Icc 0 T)) :=
    isCompact_univ_iff.mpr (isCompact_iff_compactSpace.mp isCompact_Icc)
  obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover
    (fun t : ↥(Icc 0 T) => (fun s : ↥(Icc 0 T) => ‖φ s.1 - φ t.1‖) ⁻¹' Iio (ε / 4))
    (fun t => hopen t.1 t.2)
    (fun s _ => mem_iUnion.mpr ⟨s, by simp [hε]⟩)
  have hN_each : ∀ t : ↥(Icc 0 T), ∃ Nt : ℕ, ∀ N ≥ Nt, ‖galerkinProj N 3 (φ t.1) - φ t.1‖ < ε / 2 :=
    fun t => by
      have ht := Metric.tendsto_atTop.mp (tendsto_galerkinProj (hφ_div t.1 t.2)) (ε / 2) (by positivity)
      obtain ⟨Nt, hNt⟩ := ht
      exact ⟨Nt, fun N hN => by simpa [dist_eq_norm] using hNt N hN⟩
  choose Nt hNt using hN_each
  let N₀ : ℕ := F.sup Nt
  refine ⟨N₀, fun N hN s hs => ?_⟩
  have hmem := hF (mem_univ (⟨s, hs⟩ : ↥(Icc 0 T)))
  simp only [mem_iUnion, mem_preimage, mem_Iio] at hmem
  obtain ⟨t, htF, hdist⟩ := hmem
  have hN_ge : Nt t ≤ N := (Finset.le_sup htF).trans hN
  have htri : ‖galerkinProj N 3 (φ s) - φ s‖ ≤
      ‖galerkinProj N 3 (φ s - φ t.1)‖ + ‖galerkinProj N 3 (φ t.1) - φ t.1‖ + ‖φ t.1 - φ s‖ := by
    have heq : galerkinProj N 3 (φ s) - φ s =
        galerkinProj N 3 (φ s - φ t.1) + (galerkinProj N 3 (φ t.1) - φ t.1) + (φ t.1 - φ s) := by
      rw [map_sub]; abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h1 : ‖galerkinProj N 3 (φ s - φ t.1)‖ < ε / 4 :=
    (norm_galerkinProj_le N 3 _).trans_lt hdist
  have h2 : ‖galerkinProj N 3 (φ t.1) - φ t.1‖ < ε / 2 := hNt t N hN_ge
  have h3 : ‖φ t.1 - φ s‖ < ε / 4 := by rwa [norm_sub_rev]
  linarith

private theorem continuous_convectiveTrilinDiv :
    Continuous fun p : PeriodicSobolevVec 3 0 × PeriodicSobolevVec 3 0 × PeriodicSobolevVec 3 3 =>
      convectiveTrilinDiv p.1 p.2.1 p.2.2 := by
  rw [Metric.continuous_iff]
  intro ⟨u, v, w⟩ ε hε
  let C : ℝ := 9 * sobolevEmbedConst 3 2
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (sobolevEmbedConst_nonneg 3 2)
  let M : ℝ := 1 + ‖u‖ + ‖v‖ + ‖w‖
  have hM : 0 < M := by positivity
  let δ : ℝ := min 1 (ε / (3 * (C + 1) * M ^ 2))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun ⟨u', v', w'⟩ hdist => ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at hdist
  obtain ⟨hdu, hdv, hdw⟩ := hdist
  rw [dist_eq_norm] at hdu hdv hdw
  have hu' : ‖u'‖ ≤ M := by
    have : ‖u'‖ ≤ ‖u‖ + ‖u' - u‖ := by simpa using norm_add_le u (u' - u)
    have h1 : ‖u' - u‖ ≤ 1 := hdu.le.trans (min_le_left _ _)
    linarith [norm_nonneg v, norm_nonneg w]
  have hw' : ‖w'‖ ≤ M := by
    have : ‖w'‖ ≤ ‖w‖ + ‖w' - w‖ := by simpa using norm_add_le w (w' - w)
    have h1 : ‖w' - w‖ ≤ 1 := hdw.le.trans (min_le_left _ _)
    linarith [norm_nonneg u, norm_nonneg v]
  have hvM : ‖v‖ ≤ M := by linarith [norm_nonneg u, norm_nonneg w]
  have hwM : ‖w‖ ≤ M := by linarith [norm_nonneg u, norm_nonneg v]
  have hdiff : convectiveTrilinDiv u' v' w' - convectiveTrilinDiv u v w =
      convectiveTrilinDiv (u' - u) v w + convectiveTrilinDiv u' (v' - v) w +
        convectiveTrilinDiv u' v' (w' - w) := by
    rw [convectiveTrilinDiv_sub_left, convectiveTrilinDiv_sub_mid, convectiveTrilinDiv_sub_right]
    ring
  rw [Real.dist_eq, hdiff]
  have h1 : |convectiveTrilinDiv (u' - u) v w| < ε / 3 := by
    have hle := abs_convectiveTrilinDiv_le (u' - u) v w
    have hb : C * ‖u' - u‖ * ‖v‖ * ‖w‖ ≤ (C + 1) * M ^ 2 * ‖u' - u‖ := by
      have hvw : ‖v‖ * ‖w‖ ≤ M ^ 2 := by
        simpa [sq] using mul_le_mul hvM hwM (norm_nonneg _) hM.le
      calc C * ‖u' - u‖ * ‖v‖ * ‖w‖ = C * (‖v‖ * ‖w‖) * ‖u' - u‖ := by ring
        _ ≤ (C + 1) * M ^ 2 * ‖u' - u‖ := by gcongr; linarith
    have hlt : ‖u' - u‖ < ε / (3 * (C + 1) * M ^ 2) := hdu.trans_le (min_le_right _ _)
    calc |convectiveTrilinDiv (u' - u) v w|
        ≤ (C + 1) * M ^ 2 * ‖u' - u‖ := hle.trans hb
      _ < (C + 1) * M ^ 2 * (ε / (3 * (C + 1) * M ^ 2)) :=
          mul_lt_mul_of_pos_left hlt (by positivity)
      _ = ε / 3 := by field_simp
  have h2 : |convectiveTrilinDiv u' (v' - v) w| < ε / 3 := by
    have hle := abs_convectiveTrilinDiv_le u' (v' - v) w
    have hb : C * ‖u'‖ * ‖v' - v‖ * ‖w‖ ≤ (C + 1) * M ^ 2 * ‖v' - v‖ := by
      have huw : ‖u'‖ * ‖w‖ ≤ M ^ 2 := by
        simpa [sq] using mul_le_mul hu' hwM (norm_nonneg _) hM.le
      calc C * ‖u'‖ * ‖v' - v‖ * ‖w‖ = C * (‖u'‖ * ‖w‖) * ‖v' - v‖ := by ring
        _ ≤ (C + 1) * M ^ 2 * ‖v' - v‖ := by gcongr; linarith
    have hlt : ‖v' - v‖ < ε / (3 * (C + 1) * M ^ 2) := hdv.trans_le (min_le_right _ _)
    calc |convectiveTrilinDiv u' (v' - v) w|
        ≤ (C + 1) * M ^ 2 * ‖v' - v‖ := hle.trans hb
      _ < (C + 1) * M ^ 2 * (ε / (3 * (C + 1) * M ^ 2)) :=
          mul_lt_mul_of_pos_left hlt (by positivity)
      _ = ε / 3 := by field_simp
  have h3 : |convectiveTrilinDiv u' v' (w' - w)| < ε / 3 := by
    have hv' : ‖v'‖ ≤ M := by
      have : ‖v'‖ ≤ ‖v‖ + ‖v' - v‖ := by simpa using norm_add_le v (v' - v)
      have h1 : ‖v' - v‖ ≤ 1 := hdv.le.trans (min_le_left _ _)
      linarith [norm_nonneg u, norm_nonneg w]
    have hle := abs_convectiveTrilinDiv_le u' v' (w' - w)
    have hb : C * ‖u'‖ * ‖v'‖ * ‖w' - w‖ ≤ (C + 1) * M ^ 2 * ‖w' - w‖ := by
      have huv : ‖u'‖ * ‖v'‖ ≤ M ^ 2 := by
        simpa [sq] using mul_le_mul hu' hv' (norm_nonneg _) hM.le
      calc C * ‖u'‖ * ‖v'‖ * ‖w' - w‖ = C * (‖u'‖ * ‖v'‖) * ‖w' - w‖ := by ring
        _ ≤ (C + 1) * M ^ 2 * ‖w' - w‖ := by gcongr; linarith
    have hlt : ‖w' - w‖ < ε / (3 * (C + 1) * M ^ 2) := hdw.trans_le (min_le_right _ _)
    calc |convectiveTrilinDiv u' v' (w' - w)|
        ≤ (C + 1) * M ^ 2 * ‖w' - w‖ := hle.trans hb
      _ < (C + 1) * M ^ 2 * (ε / (3 * (C + 1) * M ^ 2)) :=
          mul_lt_mul_of_pos_left hlt (by positivity)
      _ = ε / 3 := by field_simp
  have htri1 := abs_add_le (convectiveTrilinDiv (u' - u) v w + convectiveTrilinDiv u' (v' - v) w) (convectiveTrilinDiv u' v' (w' - w))
  have htri2 := abs_add_le (convectiveTrilinDiv (u' - u) v w) (convectiveTrilinDiv u' (v' - v) w)
  linarith


/-! ## Global Existence of Leray–Hopf Weak Solutions -/

private theorem strong_L1_of_strong_L2 {M : ℝ}
    {f : ℕ → ℝ → PeriodicSobolevVec 3 0} {u : ℝ → PeriodicSobolevVec 3 0}
    (hf_cont : ∀ n, ContinuousOn (f n) (Ici 0))
    (hf_bd : ∀ n t, 0 ≤ t → ‖f n t‖ ≤ M)
    (hu_bd : ∀ t ≥ 0, ‖u t‖ ≤ M)
    (hu_meas : ∀ T ≥ 0, AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hstrong_L2 : ∀ T ≥ 0,
      Tendsto (fun n => ∫ s in (0 : ℝ)..T, ‖f n s - u s‖ ^ 2) atTop (nhds 0))
    {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun n => ∫ s in (0 : ℝ)..T, ‖f n s - u s‖) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (2 * (T + 1))
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp (hstrong_L2 T hT) (2 * δ * ε) (by positivity)
  refine ⟨n₀, fun n hn => ?_⟩
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..T, ‖f n s - u s‖ :=
    intervalIntegral.integral_nonneg hT fun _ _ => norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hl2 : ∫ s in (0 : ℝ)..T, ‖f n s - u s‖ ^ 2 < 2 * δ * ε := by
    have hsq_nn : 0 ≤ ∫ s in (0 : ℝ)..T, ‖f n s - u s‖ ^ 2 :=
      intervalIntegral.integral_nonneg hT fun _ _ => sq_nonneg _
    have hd := hn₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsq_nn] at hd
    exact hd
  have hsub_meas : AEStronglyMeasurable (fun s => ‖f n s - u s‖) (volume.restrict (Icc 0 T)) :=
    (((hf_cont n).mono Icc_subset_Ici_self).aestronglyMeasurable measurableSet_Icc |>.sub
      (hu_meas T hT)).norm
  have h1_int : Integrable (fun s => ‖f n s - u s‖) (volume.restrict (Icc 0 T)) :=
    (integrable_const (2 * M)).mono' hsub_meas
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (by linarith [hf_bd n s hs.1, hu_bd s hs.1]))
  have h2_int : Integrable (fun s => ‖f n s - u s‖ ^ 2) (volume.restrict (Icc 0 T)) :=
    (integrable_const ((2 * M) ^ 2)).mono' (hsub_meas.pow 2)
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hbd : ‖f n s - u s‖ ≤ 2 * M :=
          (norm_sub_le _ _).trans (by linarith [hf_bd n s hs.1, hu_bd s hs.1])
        exact pow_le_pow_left₀ (norm_nonneg _) hbd 2)
  have hamgm : ∀ s : ℝ, ‖f n s - u s‖ ≤ δ + ‖f n s - u s‖ ^ 2 / (4 * δ) := fun s => by
    have hmul : 4 * δ * ‖f n s - u s‖ ≤ 4 * δ ^ 2 + ‖f n s - u s‖ ^ 2 := by
      nlinarith [sq_nonneg (‖f n s - u s‖ - 2 * δ)]
    have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 4 * δ)
    have hl : 4 * δ * ‖f n s - u s‖ / (4 * δ) = ‖f n s - u s‖ := by field_simp
    have hr : (4 * δ ^ 2 + ‖f n s - u s‖ ^ 2) / (4 * δ) =
        δ + ‖f n s - u s‖ ^ 2 / (4 * δ) := by field_simp
    linarith
  have hle : ∫ s in Icc 0 T, ‖f n s - u s‖ ≤
      T * δ + (∫ s in Icc 0 T, ‖f n s - u s‖ ^ 2) / (4 * δ) := by
    have hr_int : Integrable (fun s => δ + ‖f n s - u s‖ ^ 2 / (4 * δ))
        (volume.restrict (Icc 0 T)) :=
      (integrable_const δ).add (h2_int.div_const (4 * δ))
    have h := integral_mono_ae h1_int hr_int (ae_of_all _ hamgm)
    have hconst : ∫ _ in Icc 0 T, δ = T * δ := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ T - 0), sub_zero]
    have hdiv : ∫ a in Icc 0 T, ‖f n a - u a‖ ^ 2 / (4 * δ) =
        (∫ a in Icc 0 T, ‖f n a - u a‖ ^ 2) / (4 * δ) := integral_div (4 * δ) _
    have hsum : ∫ a in Icc 0 T, (δ + ‖f n a - u a‖ ^ 2 / (4 * δ)) =
        (∫ _ in Icc 0 T, δ) + ∫ a in Icc 0 T, ‖f n a - u a‖ ^ 2 / (4 * δ) :=
      integral_add (integrable_const δ) (h2_int.div_const (4 * δ))
    exact h.trans_eq (by rw [hsum, hconst, hdiv])
  have hl2' : ∫ s in Icc 0 T, ‖f n s - u s‖ ^ 2 < 2 * δ * ε := by
    rwa [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc] at hl2
  have hterm1 : T * δ < ε / 2 := by
    have hpos : 0 < 2 * (T + 1) := by linarith
    dsimp only [δ]
    calc T * (ε / (2 * (T + 1))) < (T + 1) * (ε / (2 * (T + 1))) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hε hpos)
      _ = ε / 2 := by field_simp
  have hterm2 : (∫ s in Icc 0 T, ‖f n s - u s‖ ^ 2) / (4 * δ) < ε / 2 := by
    have hpos : 0 < 4 * δ := by positivity
    calc (∫ s in Icc 0 T, ‖f n s - u s‖ ^ 2) / (4 * δ)
        < (2 * δ * ε) / (4 * δ) := div_lt_div_of_pos_right hl2' hpos
      _ = ε / 2 := by field_simp; norm_num
  rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
  linarith

private theorem convectiveTrilinDiv_galerkin_sub_le
    {u1 u2 : PeriodicSobolevVec 3 0} {w1 w2 : PeriodicSobolevVec 3 3}
    {M U η : ℝ} (hU : 0 ≤ U)
    (hu1 : ‖u1‖ ≤ U) (hu2 : ‖u2‖ ≤ U) (hw2 : ‖w2‖ ≤ M) (hdw : ‖w1 - w2‖ ≤ η) :
    |convectiveTrilinDiv u1 u1 w1 - convectiveTrilinDiv u2 u2 w2| ≤
      (9 * sobolevEmbedConst 3 2) * U ^ 2 * η +
        (2 * (9 * sobolevEmbedConst 3 2) * U * M) * ‖u1 - u2‖ := by
  let C : ℝ := 9 * sobolevEmbedConst 3 2
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (sobolevEmbedConst_nonneg 3 2)
  have hsplit :
      convectiveTrilinDiv u1 u1 w1 - convectiveTrilinDiv u2 u2 w2 =
        convectiveTrilinDiv u1 u1 (w1 - w2) +
          convectiveTrilinDiv (u1 - u2) u1 w2 +
          convectiveTrilinDiv u2 (u1 - u2) w2 := by
    rw [convectiveTrilinDiv_sub_right, convectiveTrilinDiv_sub_left, convectiveTrilinDiv_sub_mid]
    ring
  rw [hsplit]
  have ha : |convectiveTrilinDiv u1 u1 (w1 - w2)| ≤ C * U ^ 2 * η := by
    calc |convectiveTrilinDiv u1 u1 (w1 - w2)|
        ≤ C * ‖u1‖ * ‖u1‖ * ‖w1 - w2‖ := abs_convectiveTrilinDiv_le _ _ _
      _ ≤ C * U * U * η := by gcongr
      _ = C * U ^ 2 * η := by ring
  have hb : |convectiveTrilinDiv (u1 - u2) u1 w2| ≤ C * U * M * ‖u1 - u2‖ := by
    calc |convectiveTrilinDiv (u1 - u2) u1 w2|
        ≤ C * ‖u1 - u2‖ * ‖u1‖ * ‖w2‖ := abs_convectiveTrilinDiv_le _ _ _
      _ ≤ C * ‖u1 - u2‖ * U * M := by gcongr
      _ = C * U * M * ‖u1 - u2‖ := by ring
  have hc : |convectiveTrilinDiv u2 (u1 - u2) w2| ≤ C * U * M * ‖u1 - u2‖ := by
    calc |convectiveTrilinDiv u2 (u1 - u2) w2|
        ≤ C * ‖u2‖ * ‖u1 - u2‖ * ‖w2‖ := abs_convectiveTrilinDiv_le _ _ _
      _ ≤ C * U * ‖u1 - u2‖ * M := by gcongr
      _ = C * U * M * ‖u1 - u2‖ := by ring
  have htri := (abs_add_le
      (convectiveTrilinDiv u1 u1 (w1 - w2) + convectiveTrilinDiv (u1 - u2) u1 w2)
      (convectiveTrilinDiv u2 (u1 - u2) w2)).trans
    (add_le_add (abs_add_le (convectiveTrilinDiv u1 u1 (w1 - w2))
      (convectiveTrilinDiv (u1 - u2) u1 w2)) le_rfl)
  linarith

private theorem continuousOn_convectiveTrilinDiv_comp {s : Set ℝ}
    {g : ℝ → PeriodicSobolevVec 3 0 × PeriodicSobolevVec 3 0 × PeriodicSobolevVec 3 3}
    (hg : ContinuousOn g s) :
    ContinuousOn (fun t => convectiveTrilinDiv (g t).1 (g t).2.1 (g t).2.2) s :=
  Continuous.comp_continuousOn
    (g := fun p : PeriodicSobolevVec 3 0 × PeriodicSobolevVec 3 0 × PeriodicSobolevVec 3 3 =>
      convectiveTrilinDiv p.1 p.2.1 p.2.2)
    (f := g)
    continuous_convectiveTrilinDiv hg

private theorem integrable_convectiveTrilinDiv_comp {T U M : ℝ} (hU : 0 ≤ U)
    {u v : ℝ → PeriodicSobolevVec 3 0} {w : ℝ → PeriodicSobolevVec 3 3}
    (hmeas : AEStronglyMeasurable (fun t => (u t, (v t, w t))) (volume.restrict (Icc 0 T)))
    (hu : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ U) (hv : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ U)
    (hw : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ M) :
    Integrable (fun t => convectiveTrilinDiv (u t) (v t) (w t)) (volume.restrict (Icc 0 T)) := by
  let C : ℝ := 9 * sobolevEmbedConst 3 2
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (sobolevEmbedConst_nonneg 3 2)
  have hmeas_b : AEStronglyMeasurable (fun t => convectiveTrilinDiv (u t) (v t) (w t))
      (volume.restrict (Icc 0 T)) :=
    Continuous.comp_aestronglyMeasurable
      (g := fun p : PeriodicSobolevVec 3 0 × PeriodicSobolevVec 3 0 × PeriodicSobolevVec 3 3 =>
        convectiveTrilinDiv p.1 p.2.1 p.2.2)
      (f := fun t => (u t, (v t, w t)))
      continuous_convectiveTrilinDiv hmeas
  refine (integrable_const (C * U ^ 2 * M)).mono' hmeas_b ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  calc |convectiveTrilinDiv (u t) (v t) (w t)|
      ≤ C * ‖u t‖ * ‖v t‖ * ‖w t‖ := abs_convectiveTrilinDiv_le _ _ _
    _ ≤ C * U * U * M := by have h1 := hu t ht; have h2 := hv t ht; have h3 := hw t ht; gcongr
    _ = C * U ^ 2 * M := by ring

private theorem lerayHopf_convective_step
    {f u : ℝ → PeriodicSobolevVec 3 0} {ψ : ℝ → PeriodicSobolevVec 3 3}
    {N : ℕ} {T U Mψ0 ε K1 K2 : ℝ}
    (hT : 0 ≤ T) (hU : 0 ≤ U) (hK1 : 0 < K1) (hK2 : 0 < K2)
    (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_bd : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ U)
    (hu_bd : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ U)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hψ_cont : ContinuousOn ψ (Icc 0 T))
    (hψ_bd : ∀ t ∈ Icc 0 T, ‖ψ t‖ ≤ Mψ0)
    (hK1_ge : (9 * sobolevEmbedConst 3 2) * U ^ 2 * (T + 1) < K1)
    (hK2_ge : 2 * (9 * sobolevEmbedConst 3 2) * U * Mψ0 ≤ K2)
    (hproj : ∀ t ∈ Icc 0 T, ‖galerkinProj N 3 (ψ t) - ψ t‖ ≤ ε / (2 * K1))
    (hl1 : ∫ t in (0 : ℝ)..T, ‖f t - u t‖ < ε / (2 * K2))
    (hε : 0 < ε) :
    dist (∫ t in (0 : ℝ)..T, convectiveTrilinDiv (f t) (f t) (galerkinProj N 3 (ψ t)))
      (∫ t in (0 : ℝ)..T, convectiveTrilinDiv (u t) (u t) (ψ t)) < ε := by
  let C : ℝ := 9 * sobolevEmbedConst 3 2
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (sobolevEmbedConst_nonneg 3 2)
  have h2 : ContinuousOn (fun t => galerkinProj N 3 (ψ t)) (Icc 0 T) :=
    (galerkinProj N 3).continuous.comp_continuousOn hψ_cont
  have hpair_cont :
      ContinuousOn (fun t => (f t, (f t, galerkinProj N 3 (ψ t)))) (Icc 0 T) :=
    hf_cont.prodMk (hf_cont.prodMk h2)
  have hn_cont : ContinuousOn (fun t =>
      convectiveTrilinDiv (f t) (f t) (galerkinProj N 3 (ψ t))) (Icc 0 T) :=
    continuousOn_convectiveTrilinDiv_comp
      (g := fun t => (f t, (f t, galerkinProj N 3 (ψ t)))) hpair_cont
  have hpair_meas :
      AEStronglyMeasurable (fun t => (u t, (u t, ψ t))) (volume.restrict (Icc 0 T)) :=
    hu_meas.prodMk (hu_meas.prodMk (hψ_cont.aestronglyMeasurable measurableSet_Icc))
  have hu_int : Integrable (fun t => convectiveTrilinDiv (u t) (u t) (ψ t))
      (volume.restrict (Icc 0 T)) :=
    integrable_convectiveTrilinDiv_comp hU hpair_meas (fun t ht => hu_bd t ht)
      (fun t ht => hu_bd t ht) (fun t ht => hψ_bd t ht)
  have hn_iint : IntervalIntegrable (fun t => convectiveTrilinDiv (f t) (f t) (galerkinProj N 3 (ψ t))) volume 0 T :=
    hn_cont.intervalIntegrable_of_Icc hT
  have hu_iint := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hu_int
  have hdiff_meas : AEStronglyMeasurable (fun t => ‖f t - u t‖) (volume.restrict (Icc 0 T)) :=
    ((hf_cont.aestronglyMeasurable measurableSet_Icc).sub hu_meas).norm
  have hdiff_int : Integrable (fun t => ‖f t - u t‖) (volume.restrict (Icc 0 T)) := by
    refine (integrable_const (2 * U)).mono' hdiff_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (by linarith [hf_bd t ht, hu_bd t ht])
  have hdiff_iint : IntervalIntegrable (fun t => ‖f t - u t‖) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hdiff_int
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hn_iint hu_iint]
  calc |∫ t in (0 : ℝ)..T,
          (convectiveTrilinDiv (f t) (f t) (galerkinProj N 3 (ψ t)) -
            convectiveTrilinDiv (u t) (u t) (ψ t))|
      ≤ ∫ t in (0 : ℝ)..T,
          |convectiveTrilinDiv (f t) (f t) (galerkinProj N 3 (ψ t)) -
            convectiveTrilinDiv (u t) (u t) (ψ t)| :=
        intervalIntegral.abs_integral_le_integral_abs hT
    _ ≤ ∫ t in (0 : ℝ)..T,
          (C * U ^ 2 * (ε / (2 * K1)) + (2 * C * U * Mψ0) * ‖f t - u t‖) :=
        intervalIntegral.integral_mono_on hT
          ((hn_iint.sub hu_iint).abs)
          (intervalIntegrable_const.add (hdiff_iint.const_mul (2 * C * U * Mψ0)))
          fun t ht =>
            convectiveTrilinDiv_galerkin_sub_le hU
              (hf_bd t ht) (hu_bd t ht) (hψ_bd t ht) (hproj t ht)
    _ = T * (C * U ^ 2 * (ε / (2 * K1))) +
          (2 * C * U * Mψ0) * ∫ t in (0 : ℝ)..T, ‖f t - u t‖ := by
        rw [intervalIntegral.integral_add intervalIntegrable_const (hdiff_iint.const_mul (2 * C * U * Mψ0)),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
        simp
    _ < ε / 2 + ε / 2 := by
        have hεK1 : 0 < ε / (2 * K1) := by positivity
        have ht1 : T * (C * U ^ 2 * (ε / (2 * K1))) < ε / 2 := by
          calc T * (C * U ^ 2 * (ε / (2 * K1)))
              = (C * U ^ 2 * T) * (ε / (2 * K1)) := by ring
            _ ≤ (C * U ^ 2 * (T + 1)) * (ε / (2 * K1)) := by gcongr; linarith
            _ < K1 * (ε / (2 * K1)) := mul_lt_mul_of_pos_right hK1_ge hεK1
            _ = ε / 2 := by field_simp
        have hli_nn : 0 ≤ ∫ t in (0 : ℝ)..T, ‖f t - u t‖ :=
          intervalIntegral.integral_nonneg hT fun _ _ => norm_nonneg _
        have ht2 : (2 * C * U * Mψ0) * ∫ t in (0 : ℝ)..T, ‖f t - u t‖ < ε / 2 := by
          calc (2 * C * U * Mψ0) * ∫ t in (0 : ℝ)..T, ‖f t - u t‖
              ≤ K2 * ∫ t in (0 : ℝ)..T, ‖f t - u t‖ :=
                mul_le_mul_of_nonneg_right hK2_ge hli_nn
            _ < K2 * (ε / (2 * K2)) := mul_lt_mul_of_pos_left hl1 hK2
            _ = ε / 2 := by field_simp
        linarith
    _ = ε := by ring

private theorem lerayHopf_pass_convective_limit {ν : ℝ} {u₀ : PeriodicSobolevVec 3 0}
    (S : ∀ N : ℕ, GalerkinSolution ν N u₀) (φ : ℕ → ℕ) (hφ_mono : StrictMono φ)
    {u : ℝ → PeriodicSobolevVec 3 0}
    (hu_bd : ∀ t ≥ 0, ‖u t‖ ≤ ‖u₀‖)
    (huN_bd : ∀ N t, 0 ≤ t → ‖((S N).traj t).1‖ ≤ ‖u₀‖)
    (huN_cont : ∀ N, ContinuousOn (fun t => ((S N).traj t).1) (Ici 0))
    (hu_meas : ∀ T ≥ 0, AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hstrong_L1 : ∀ T ≥ 0,
      Tendsto (fun n => ∫ s in (0 : ℝ)..T, ‖((S (φ n)).traj s).1 - u s‖) atTop (nhds 0))
    {T : ℝ} (hT : 0 ≤ T)
    {ψ : ℝ → PeriodicSobolevVec 3 3}
    (hψ_cont : ContinuousOn ψ (Icc 0 T))
    (hψ_div : ∀ t ∈ Icc 0 T, IsDivFree (ψ t))
    {Mψ0 : ℝ} (hMψ0 : 0 ≤ Mψ0) (hMψ_bd : ∀ t ∈ Icc 0 T, ‖ψ t‖ ≤ Mψ0) :
    Tendsto
      (fun n => ∫ t in (0 : ℝ)..T,
        convectiveTrilinDiv (((S (φ n)).traj t).1) (((S (φ n)).traj t).1) (galerkinProj (φ n) 3 (ψ t)))
      atTop
      (nhds (∫ t in (0 : ℝ)..T, convectiveTrilinDiv (u t) (u t) (ψ t))) := by
  let C : ℝ := 9 * sobolevEmbedConst 3 2
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (sobolevEmbedConst_nonneg 3 2)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K1 : ℝ := C * ‖u₀‖ ^ 2 * (T + 1) + 1
  have hK1 : 0 < K1 := by positivity
  obtain ⟨N1, hN1⟩ := tendsto_galerkinProj_uniform_on_Icc hψ_cont hψ_div (ε / (2 * K1)) (by positivity)
  let K2 : ℝ := 2 * C * ‖u₀‖ * Mψ0 + 1
  have hK2 : 0 < K2 := by positivity
  obtain ⟨n2, hn2⟩ := Metric.tendsto_atTop.mp (hstrong_L1 T hT) (ε / (2 * K2)) (by positivity)
  obtain ⟨n1, hn1⟩ := eventually_atTop.mp (hφ_mono.tendsto_atTop.eventually_ge_atTop N1)
  refine ⟨max n1 n2, fun n hn => ?_⟩
  have hφ_ge : N1 ≤ φ n := hn1 n (le_of_max_le_left hn)
  have hl1 : ∫ t in (0 : ℝ)..T, ‖((S (φ n)).traj t).1 - u t‖ < ε / (2 * K2) := by
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, ‖((S (φ n)).traj t).1 - u t‖ :=
      intervalIntegral.integral_nonneg hT fun _ _ => norm_nonneg _
    have hd := hn2 n (le_of_max_le_right hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
    exact hd
  exact lerayHopf_convective_step hT (norm_nonneg u₀) hK1 hK2
    ((huN_cont (φ n)).mono Icc_subset_Ici_self)
    (fun t ht => huN_bd (φ n) t ht.1)
    (fun t ht => hu_bd t ht.1)
    (hu_meas T hT) hψ_cont hMψ_bd
    (by dsimp only [K1, C]; linarith)
    (by dsimp only [K2, C]; linarith)
    (fun t ht => (hN1 (φ n) hφ_ge t ht).le)
    hl1 hε

private theorem lerayHopf_pass_weak_limit {ν : ℝ} {u₀ : PeriodicSobolevVec 3 0}
    (hu₀_div : IsDivFree u₀)
    (S : ∀ N : ℕ, GalerkinSolution ν N u₀) (φ : ℕ → ℕ) (hφ_mono : StrictMono φ)
    {u : ℝ → PeriodicSobolevVec 3 0}
    (hu_bd : ∀ t ≥ 0, ‖u t‖ ≤ ‖u₀‖)
    (huN_bd : ∀ N t, 0 ≤ t → ‖((S N).traj t).1‖ ≤ ‖u₀‖)
    (huN_cont : ∀ N, ContinuousOn (fun t => ((S N).traj t).1) (Ici 0))
    (hu_meas : ∀ T ≥ 0, AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hweak_unif : ∀ T ≥ 0, ∀ w : PeriodicSobolevVec 3 0,
      TendstoUniformlyOn (fun n t => (⟪((S (φ n)).traj t).1, w⟫_ℂ).re)
        (fun t => (⟪u t, w⟫_ℂ).re) atTop (Icc 0 T))
    (hstrong_L1 : ∀ T ≥ 0,
      Tendsto (fun n => ∫ s in (0 : ℝ)..T, ‖((S (φ n)).traj s).1 - u s‖) atTop (nhds 0))
    {T : ℝ} (hT : 0 ≤ T)
    {ψ ψ' : ℝ → PeriodicSobolevVec 3 3}
    (hψ_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (ψ' t) (Icc 0 T) t)
    (hψ'_cont : ContinuousOn ψ' (Icc 0 T))
    (hψ_adm : ∀ t ∈ Icc 0 T, IsRealVec (ψ t) ∧ IsDivFree (ψ t)) :
    (⟪u T, inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (ψ T)⟫_ℂ).re -
        (⟪u₀, inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (ψ 0)⟫_ℂ).re -
        (∫ t in (0 : ℝ)..T,
          (⟪u t, inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (ψ' t)⟫_ℂ).re) +
        ν * (∫ t in (0 : ℝ)..T,
          (⟪u t, inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (negLaplacianH3 (ψ t))⟫_ℂ).re) +
        (∫ t in (0 : ℝ)..T, convectiveTrilinDiv (u t) (u t) (ψ t)) = 0 := by
  let uN : ℕ → ℝ → PeriodicSobolevVec 3 0 := fun N t => ((S N).traj t).1
  have hψ_cont : ContinuousOn ψ (Icc 0 T) := fun t ht => (hψ_deriv t ht).continuousWithinAt
  let inc3 : PeriodicSobolevVec 3 3 →L[ℂ] PeriodicSobolevVec 3 0 :=
    inclusionVec (by norm_num : (0 : ℝ) ≤ 3)
  let inc1 : PeriodicSobolevVec 3 1 →L[ℂ] PeriodicSobolevVec 3 0 :=
    inclusionVec (by norm_num : (0 : ℝ) ≤ 1)
  -- Bound continuous functions on compact [0, T].
  obtain ⟨Mψ, hMψ⟩ := (isCompact_Icc.image_of_continuousOn hψ_cont).isBounded.subset_closedBall 0
  obtain ⟨Mψ', hMψ'⟩ :=
    (isCompact_Icc.image_of_continuousOn (inc3.continuous.comp_continuousOn hψ'_cont)).isBounded.subset_closedBall 0
  obtain ⟨Mlap, hMlap⟩ :=
    (isCompact_Icc.image_of_continuousOn
      ((inc1.comp negLaplacianH3).continuous.comp_continuousOn hψ_cont)).isBounded.subset_closedBall 0
  have hMψ_bd : ∀ t ∈ Icc 0 T, ‖ψ t‖ ≤ max Mψ 0 := fun t ht => by
    have h := hMψ ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact h.trans (le_max_left _ _)
  have hMψ'_bd : ∀ t ∈ Icc 0 T, ‖inc3 (ψ' t)‖ ≤ max Mψ' 0 := fun t ht => by
    have h := hMψ' ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact h.trans (le_max_left _ _)
  have hMlap_bd : ∀ t ∈ Icc 0 T, ‖inc1 (negLaplacianH3 (ψ t))‖ ≤ max Mlap 0 := fun t ht => by
    have h := hMlap ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact h.trans (le_max_left _ _)
  -- Helper for linear inner-product integral convergence.
  have hlin_lim : ∀ (g : ℝ → PeriodicSobolevVec 3 0) {Mg : ℝ}, 0 ≤ Mg →
      ContinuousOn g (Icc 0 T) → (∀ t ∈ Icc 0 T, ‖g t‖ ≤ Mg) →
      Tendsto (fun n => ∫ t in (0 : ℝ)..T, (⟪uN (φ n) t, g t⟫_ℂ).re)
        atTop (nhds (∫ t in (0 : ℝ)..T, (⟪u t, g t⟫_ℂ).re)) := by
    intro g Mg hMg hg_cont hg_bd
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa only [mul_zero] using (hstrong_L1 T hT).const_mul Mg)
    have hn_int : IntervalIntegrable (fun t => (⟪uN (φ n) t, g t⟫_ℂ).re) volume 0 T :=
      (Complex.continuous_re.comp_continuousOn
        (((huN_cont (φ n)).mono Icc_subset_Ici_self).inner hg_cont)).intervalIntegrable_of_Icc hT
    have hu_int : Integrable (fun t => (⟪u t, g t⟫_ℂ).re) (volume.restrict (Icc 0 T)) :=
      (integrable_const (‖u₀‖ * Mg)).mono'
        (Complex.continuous_re.comp_aestronglyMeasurable
          ((hu_meas T hT).inner (hg_cont.aestronglyMeasurable measurableSet_Icc)))
        ((ae_restrict_mem measurableSet_Icc).mono fun t ht =>
          (Complex.abs_re_le_norm _).trans <| (norm_inner_le_norm _ _).trans
            (mul_le_mul (hu_bd t ht.1) (hg_bd t ht) (norm_nonneg _) (norm_nonneg _)))
    have hu_iint : IntervalIntegrable (fun t => (⟪u t, g t⟫_ℂ).re) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hu_int
    have hdiff_int : Integrable (fun t => ‖uN (φ n) t - u t‖) (volume.restrict (Icc 0 T)) :=
      (integrable_const (2 * ‖u₀‖)).mono'
        ((((huN_cont (φ n)).mono Icc_subset_Ici_self).aestronglyMeasurable measurableSet_Icc).sub
          (hu_meas T hT)).norm
        ((ae_restrict_mem measurableSet_Icc).mono fun t ht => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (by linarith [huN_bd (φ n) t ht.1, hu_bd t ht.1]))
    rw [Real.norm_eq_abs, ← intervalIntegral.integral_sub hn_int hu_iint]
    calc |∫ t in (0 : ℝ)..T, ((⟪uN (φ n) t, g t⟫_ℂ).re - (⟪u t, g t⟫_ℂ).re)|
        ≤ ∫ t in (0 : ℝ)..T, |(⟪uN (φ n) t, g t⟫_ℂ).re - (⟪u t, g t⟫_ℂ).re| :=
          intervalIntegral.abs_integral_le_integral_abs hT
      _ ≤ ∫ t in (0 : ℝ)..T, Mg * ‖uN (φ n) t - u t‖ :=
          intervalIntegral.integral_mono_on hT
            ((hn_int.sub hu_iint).abs)
            (((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hdiff_int).const_mul Mg)
            fun t ht => by
              rw [← Complex.sub_re, ← inner_sub_left]
              exact (Complex.abs_re_le_norm _).trans <|
                (norm_inner_le_norm _ _).trans <|
                  (mul_le_mul_of_nonneg_left (hg_bd t ht) (norm_nonneg _)).trans_eq (mul_comm _ _)
      _ = Mg * ∫ t in (0 : ℝ)..T, ‖uN (φ n) t - u t‖ := intervalIntegral.integral_const_mul _ _
  have hT_lim : Tendsto (fun n => (⟪uN (φ n) T, inc3 (ψ T)⟫_ℂ).re)
      atTop (nhds (⟪u T, inc3 (ψ T)⟫_ℂ).re) :=
    (hweak_unif T hT (inc3 (ψ T))).tendsto_at ⟨hT, le_rfl⟩
  have h0_lim : Tendsto (fun n => (⟪galerkinProj (φ n) 0 u₀, inc3 (ψ 0)⟫_ℂ).re)
      atTop (nhds (⟪u₀, inc3 (ψ 0)⟫_ℂ).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      (((tendsto_galerkinProj hu₀_div).comp hφ_mono.tendsto_atTop).inner tendsto_const_nhds)
  have h1_lim := hlin_lim (fun t => inc3 (ψ' t)) (le_max_right _ _)
    (inc3.continuous.comp_continuousOn hψ'_cont) hMψ'_bd
  have h2_lim := hlin_lim (fun t => inc1 (negLaplacianH3 (ψ t))) (le_max_right _ _)
    ((inc1.comp negLaplacianH3).continuous.comp_continuousOn hψ_cont) hMlap_bd
  have h3_lim := lerayHopf_pass_convective_limit S φ hφ_mono hu_bd huN_bd huN_cont hu_meas
    hstrong_L1 hT hψ_cont (fun t ht => (hψ_adm t ht).2) (le_max_right Mψ 0) hMψ_bd
  have htotal := (((hT_lim.sub h0_lim).sub h1_lim).add (h2_lim.const_mul ν)).add h3_lim
  have hzero : Tendsto
      (fun n =>
        (⟪uN (φ n) T, inc3 (ψ T)⟫_ℂ).re -
          (⟪galerkinProj (φ n) 0 u₀, inc3 (ψ 0)⟫_ℂ).re -
          (∫ t in (0 : ℝ)..T, (⟪uN (φ n) t, inc3 (ψ' t)⟫_ℂ).re) +
          ν * (∫ t in (0 : ℝ)..T, (⟪uN (φ n) t, inc1 (negLaplacianH3 (ψ t))⟫_ℂ).re) +
          (∫ t in (0 : ℝ)..T,
            convectiveTrilinDiv (uN (φ n) t) (uN (φ n) t) (galerkinProj (φ n) 3 (ψ t))))
      atTop (nhds 0) :=
    tendsto_const_nhds.congr fun n => (galerkin_weak_eq_boundary (S (φ n)) hT hψ_deriv hψ'_cont).symm
  exact tendsto_nhds_unique htotal hzero

private theorem exists_ae_subseq_of_tendsto_L2 {M : ℝ}
    {f : ℕ → ℝ → PeriodicSobolevVec 3 0} {u : ℝ → PeriodicSobolevVec 3 0}
    (hf_cont : ∀ n, ContinuousOn (f n) (Ici 0))
    (hf_bd : ∀ n t, 0 ≤ t → ‖f n t‖ ≤ M)
    (hu_bd : ∀ t ≥ 0, ‖u t‖ ≤ M)
    (hu_meas : ∀ T ≥ 0, AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hstrong_L2 : ∀ T ≥ 0,
      Tendsto (fun n => ∫ s in (0 : ℝ)..T, ‖f n s - u s‖ ^ 2) atTop (nhds 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ s ∂(volume.restrict (Ici 0)), Tendsto (fun n => f (ψ n) s) atTop (nhds (u s)) := by
  have hpick : ∀ (k prev : ℕ), ∃ m > prev,
      ∫ s in (0 : ℝ)..(k : ℝ), ‖f m s - u s‖ ^ 2 ≤ (1 / 2 : ℝ) ^ k := fun k prev => by
    obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp
      (hstrong_L2 k (Nat.cast_nonneg k)) ((1 / 2 : ℝ) ^ k) (by positivity)
    refine ⟨max n₀ (prev + 1), by omega, ?_⟩
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..(k : ℝ), ‖f (max n₀ (prev + 1)) s - u s‖ ^ 2 :=
      intervalIntegral.integral_nonneg (Nat.cast_nonneg k) fun _ _ => sq_nonneg _
    have hd := hn₀ (max n₀ (prev + 1)) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
    exact hd.le
  let ψ : ℕ → ℕ := Nat.rec (hpick 0 0).choose fun k prev => (hpick (k + 1) prev).choose
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k =>
    (hpick (k + 1) (ψ k)).choose_spec.1
  have hψ_bd : ∀ k : ℕ,
      ∫ s in (0 : ℝ)..(k : ℝ), ‖f (ψ k) s - u s‖ ^ 2 ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    cases k with
    | zero => exact (hpick 0 0).choose_spec.2
    | succ k => exact (hpick (k + 1) (ψ k)).choose_spec.2
  have hIcc : ∀ N : ℕ,
      ∀ᵐ s ∂(volume.restrict (Icc 0 (N : ℝ))),
        Tendsto (fun n => f (ψ n) s) atTop (nhds (u s)) := by
    intro N
    have hmeas_n : ∀ n : ℕ,
        AEMeasurable (fun s => ENNReal.ofReal (‖f (ψ (N + n)) s - u s‖ ^ 2))
          (volume.restrict (Icc 0 (N : ℝ))) := fun n =>
      ((((hf_cont (ψ (N + n))).mono Icc_subset_Ici_self).aestronglyMeasurable
          measurableSet_Icc).sub (hu_meas N (Nat.cast_nonneg N))).norm.pow 2
        |>.aemeasurable.ennreal_ofReal
    have hlint_n : ∀ n : ℕ,
        ∫⁻ s in Icc 0 (N : ℝ), ENNReal.ofReal (‖f (ψ (N + n)) s - u s‖ ^ 2) ∂volume ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (N + n)) := fun n => by
      let K : ℕ := N + n
      have hsub : Icc (0 : ℝ) (N : ℝ) ⊆ Icc (0 : ℝ) (K : ℝ) :=
        Icc_subset_Icc_right (by exact_mod_cast Nat.le_add_right N n)
      have hsm_big : AEStronglyMeasurable (fun s => ‖f (ψ K) s - u s‖ ^ 2)
          (volume.restrict (Icc 0 (K : ℝ))) :=
        ((((hf_cont (ψ K)).mono Icc_subset_Ici_self).aestronglyMeasurable
          measurableSet_Icc).sub (hu_meas (K : ℝ) (Nat.cast_nonneg K))).norm.pow 2
      have hint_big : Integrable (fun s => ‖f (ψ K) s - u s‖ ^ 2)
          (volume.restrict (Icc 0 (K : ℝ))) :=
        (integrable_const ((2 * M) ^ 2)).mono' hsm_big
          ((ae_restrict_mem measurableSet_Icc).mono fun s hs => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _)
              ((norm_sub_le _ _).trans
                (by linarith [hf_bd (ψ K) s hs.1, hu_bd s hs.1])) 2)
      have hint_small := hint_big.mono_measure (Measure.restrict_mono hsub le_rfl)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_small (ae_of_all _ fun _ => sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hmono : ∫ s in Icc 0 (N : ℝ), ‖f (ψ K) s - u s‖ ^ 2 ≤
          ∫ s in Icc 0 (K : ℝ), ‖f (ψ K) s - u s‖ ^ 2 :=
        setIntegral_mono_set hint_big (ae_of_all _ fun _ => sq_nonneg _) hsub.eventuallyLE
      refine hmono.trans ?_
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (Nat.cast_nonneg K)]
      exact hψ_bd K
    have htsum_lt :
        ∫⁻ s in Icc 0 (N : ℝ),
          (∑' n : ℕ, ENNReal.ofReal (‖f (ψ (N + n)) s - u s‖ ^ 2)) ∂volume < ⊤ := by
      rw [lintegral_tsum hmeas_n]
      refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hlint_n) ?_
      have hgeom : Summable fun n : ℕ => (1 / 2 : ℝ) ^ (N + n) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
          (add_right_injective N)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hgeom]
      exact ENNReal.ofReal_lt_top
    have hae_fin := ae_lt_top' (AEMeasurable.tsum hmeas_n) htsum_lt.ne
    filter_upwards [hae_fin] with s hs
    have hsumm : Summable fun n : ℕ => ‖f (ψ (N + n)) s - u s‖ ^ 2 := by
      refine summable_of_sum_le (c := (∑' n : ℕ,
          ENNReal.ofReal (‖f (ψ (N + n)) s - u s‖ ^ 2)).toReal) (fun _ => sq_nonneg _) fun S => ?_
      have h1 : ENNReal.ofReal (∑ n ∈ S, ‖f (ψ (N + n)) s - u s‖ ^ 2) ≤
          ∑' n : ℕ, ENNReal.ofReal (‖f (ψ (N + n)) s - u s‖ ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
        exact ENNReal.sum_le_tsum S
      exact (ENNReal.ofReal_le_iff_le_toReal hs.ne).mp h1
    have hsq0 : Tendsto (fun n : ℕ => ‖f (ψ (N + n)) s - u s‖ ^ 2) atTop (nhds 0) :=
      hsumm.tendsto_atTop_zero
    have hnorm0 : Tendsto (fun n : ℕ => ‖f (ψ (N + n)) s - u s‖) atTop (nhds 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hsq0
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using this
    have hshift : Tendsto (fun n : ℕ => f (ψ (n + N)) s) atTop (nhds (u s)) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Nat.add_comm N] using hnorm0)
    exact (tendsto_add_atTop_iff_nat N).mp hshift
  refine ⟨ψ, hψ_mono, ?_⟩
  have hunion : Ici (0 : ℝ) = ⋃ N : ℕ, Icc (0 : ℝ) (N : ℝ) := by
    ext s; simp only [mem_Ici, mem_iUnion, mem_Icc]
    exact ⟨fun hs => ⟨⌈s⌉₊, hs, Nat.le_ceil s⟩, fun ⟨_, hs, _⟩ => hs⟩
  rw [hunion, ae_restrict_iUnion_iff]
  exact hIcc

private theorem continuousOn_gM_of_continuousOn {s : Set ℝ} {M : ℕ}
    {f : ℝ → PeriodicSobolevVec 3 0} (hf : ContinuousOn f s) :
    ContinuousOn (fun τ => gM M (f τ)) s :=
  continuousOn_finsetSum _ fun k _ =>
    continuousOn_const.mul <| continuousOn_finsetSum _ fun i _ =>
      (continuous_norm.comp_continuousOn (by
        have hc : Continuous fun v : PeriodicSobolevVec 3 0 => (v i).coeff k := by
          have heq' : (fun v : PeriodicSobolevVec 3 0 => (v i).coeff k) =
              fun v => conj ⟪v, modeVec 0 i k⟫_ℂ := funext fun v => by
            rw [inner_modeVec_right, Real.rpow_zero, Complex.ofReal_one, one_mul,
              Complex.conj_conj]
          rw [heq']
          exact Complex.conjCLE.continuous.comp (continuous_id.inner continuous_const)
        exact hc.comp_continuousOn hf)).pow 2

private theorem tendsto_pM_norm_sq (v : PeriodicSobolevVec 3 0) :
    Tendsto (fun M : ℕ => pM M v) atTop (nhds (‖v‖ ^ 2)) := by
  have hsum_t : Summable fun k : Fin 3 → ℤ => ∑ i : Fin 3, ‖(v i).coeff k‖ ^ 2 :=
    summable_sum fun i _ => by
      simpa only [Real.rpow_zero, one_mul] using PeriodicSobolev.summable_norm_sq (v i)
  have heq : ‖v‖ ^ 2 = ∑' k : Fin 3 → ℤ, ∑ i : Fin 3, ‖(v i).coeff k‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => PeriodicSobolev 3 0)]
    have hi : ∀ i : Fin 3, ‖v i‖ ^ 2 = ∑' k : Fin 3 → ℤ, ‖(v i).coeff k‖ ^ 2 := fun i => by
      rw [PeriodicSobolev.norm_sq_eq_tsum]; exact tsum_congr fun k => by simp
    simp_rw [hi]
    exact (Summable.tsum_finsetSum fun i _ => by
      simpa only [Real.rpow_zero, one_mul] using PeriodicSobolev.summable_norm_sq (v i)).symm
  rw [heq]
  exact tendsto_sum_freqCube_of_summable hsum_t

private theorem lerayHopf_strong_energy_at {ν : ℝ} (hν : 0 < ν) {u₀ : PeriodicSobolevVec 3 0}
    (S : ∀ N : ℕ, GalerkinSolution ν N u₀) (χ : ℕ → ℕ)
    {u : ℝ → PeriodicSobolevVec 3 0}
    (huN_cont : ∀ N, ContinuousOn (fun τ => ((S N).traj τ).1) (Ici 0))
    (huN_grad_cont : ∀ N, ContinuousOn (fun τ => gradNormSq ((S N).traj τ).1) (Ici 0))
    (hcoeff_lim : ∀ t ≥ 0, ∀ (i : Fin 3) (k : Fin 3 → ℤ),
      Tendsto (fun n => (((S (χ n)).traj t).1 i).coeff k) atTop (nhds ((u t i).coeff k)))
    (hgM_unif : ∀ T ≥ 0, ∀ M : ℕ,
      TendstoUniformlyOn (fun n τ => gM M ((S (χ n)).traj τ).1)
        (fun τ => gM M (u τ)) atTop (Icc 0 T))
    (hgM_cont : ∀ T ≥ 0, ∀ M : ℕ, ContinuousOn (fun τ => gM M (u τ)) (Icc 0 T))
    (hgrad_props : ∀ T ≥ 0,
      (∀ᵐ τ ∂(volume.restrict (Icc 0 T)), HasFiniteGradNorm (u τ)) ∧
      Integrable (fun τ => gradNormSq (u τ)) (volume.restrict (Icc 0 T)))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hpt : Tendsto (fun n => ((S (χ n)).traj s).1) atTop (nhds (u s))) :
    (1 / 2 : ℝ) * ‖u t‖ ^ 2 + ν * ∫ τ in s..t, gradNormSq (u τ) ≤ (1 / 2 : ℝ) * ‖u s‖ ^ 2 := by
  have ht : 0 ≤ t := hs.trans hst
  obtain ⟨hae_fin, hgrad_int⟩ := hgrad_props t ht
  have hsub_st : Icc s t ⊆ Icc 0 t := Icc_subset_Icc_left hs
  have hfin_st : ∀ M : ℕ,
      (1 / 2 : ℝ) * pM M (u t) + ν * ∫ τ in s..t, gM M (u τ) ≤ (1 / 2 : ℝ) * ‖u s‖ ^ 2 := by
    intro M
    have hp_lim : Tendsto (fun n => pM M ((S (χ n)).traj t).1) atTop (nhds (pM M (u t))) := by
      unfold pM
      exact tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun i _ =>
        (hcoeff_lim t ht i k).norm.pow 2
    have hcont_n : ∀ n, ContinuousOn (fun τ => gM M ((S (χ n)).traj τ).1) (Icc s t) := fun n =>
      continuousOn_gM_of_continuousOn ((huN_cont (χ n)).mono (hsub_st.trans Icc_subset_Ici_self))
    have hcont_u : ContinuousOn (fun τ => gM M (u τ)) (Icc s t) :=
      (hgM_cont t ht M).mono hsub_st
    have hg_lim : Tendsto (fun n => ∫ τ in s..t, gM M ((S (χ n)).traj τ).1)
        atTop (nhds (∫ τ in s..t, gM M (u τ))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
        (hgM_unif t ht M) (ε / (t - s + 1)) (by positivity))
      refine ⟨n₀, fun n hn => ?_⟩
      have hsub_eq : (∫ τ in s..t, gM M ((S (χ n)).traj τ).1) - (∫ τ in s..t, gM M (u τ)) =
          ∫ τ in s..t, (gM M ((S (χ n)).traj τ).1 - gM M (u τ)) :=
        (intervalIntegral.integral_sub ((hcont_n n).intervalIntegrable_of_Icc hst)
          (hcont_u.intervalIntegrable_of_Icc hst)).symm
      rw [Real.dist_eq, hsub_eq]
      calc |∫ τ in s..t, (gM M ((S (χ n)).traj τ).1 - gM M (u τ))|
          ≤ ∫ τ in s..t, |gM M ((S (χ n)).traj τ).1 - gM M (u τ)| :=
            intervalIntegral.abs_integral_le_integral_abs hst
        _ ≤ ∫ _τ in s..t, (ε / (t - s + 1)) :=
            intervalIntegral.integral_mono_on hst
              (((hcont_n n).sub hcont_u).abs.intervalIntegrable_of_Icc hst)
              intervalIntegrable_const fun τ hτ => by
                rw [abs_sub_comm]
                have hd := hn₀ n hn τ (hsub_st hτ)
                rw [Real.dist_eq] at hd
                exact hd.le
        _ = (t - s) * (ε / (t - s + 1)) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ < (t - s + 1) * (ε / (t - s + 1)) :=
            mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
        _ = ε := by field_simp
    have hs_lim : Tendsto (fun n => (1 / 2 : ℝ) * ‖((S (χ n)).traj s).1‖ ^ 2)
        atTop (nhds ((1 / 2 : ℝ) * ‖u s‖ ^ 2)) :=
      (hpt.norm.pow 2).const_mul (1 / 2 : ℝ)
    exact le_of_tendsto_of_tendsto ((hp_lim.const_mul (1 / 2 : ℝ)).add (hg_lim.const_mul ν))
      hs_lim (eventually_atTop.mpr ⟨0, fun n _ => by
        have h1 : pM M ((S (χ n)).traj t).1 ≤ ‖((S (χ n)).traj t).1‖ ^ 2 := pM_le_norm_sq M _
        have h2 : ∫ τ in s..t, gM M ((S (χ n)).traj τ).1 ≤
            ∫ τ in s..t, gradNormSq ((S (χ n)).traj τ).1 :=
          intervalIntegral.integral_mono_on hst
            ((hcont_n n).intervalIntegrable_of_Icc hst)
            (((huN_grad_cont (χ n)).mono (hsub_st.trans Icc_subset_Ici_self)).intervalIntegrable_of_Icc hst)
            fun τ _ => gM_le_gradNormSq M (hasFiniteGradNorm_of_galerkin ((S (χ n)).traj τ).2.1)
        have hen := galerkin_energy_eq_on (hab := hst) fun τ hτ =>
          ((S (χ n)).hasDerivWithinAt τ (hs.trans hτ.1)).mono (hsub_st.trans Icc_subset_Ici_self)
        nlinarith⟩)
  have hae_fin_st : ∀ᵐ τ ∂(volume.restrict (Icc s t)), HasFiniteGradNorm (u τ) :=
    ae_restrict_of_ae_restrict_of_subset hsub_st hae_fin
  have hgrad_int_st : Integrable (fun τ => gradNormSq (u τ)) (volume.restrict (Icc s t)) :=
    hgrad_int.mono_measure (Measure.restrict_mono hsub_st le_rfl)
  have hgM_int_lim_st : Tendsto (fun M => ∫ τ in s..t, gM M (u τ))
      atTop (nhds (∫ τ in s..t, gradNormSq (u τ))) := by
    have hset : Tendsto (fun M => ∫ τ in Icc s t, gM M (u τ))
        atTop (nhds (∫ τ in Icc s t, gradNormSq (u τ))) :=
      tendsto_integral_of_dominated_convergence (fun τ => gradNormSq (u τ))
        (fun M => ((hgM_cont t ht M).mono hsub_st).aestronglyMeasurable measurableSet_Icc)
        hgrad_int_st
        (fun M => by
          filter_upwards [hae_fin_st] with τ hτ
          rw [Real.norm_of_nonneg (gM_nonneg M (u τ))]
          exact gM_le_gradNormSq M hτ)
        (by filter_upwards [hae_fin_st] with τ hτ; exact tendsto_sum_freqCube_of_summable hτ)
    have heq1 : ∀ M, ∫ τ in s..t, gM M (u τ) = ∫ τ in Icc s t, gM M (u τ) := fun M => by
      rw [intervalIntegral.integral_of_le hst, integral_Icc_eq_integral_Ioc]
    have heq2 : ∫ τ in s..t, gradNormSq (u τ) = ∫ τ in Icc s t, gradNormSq (u τ) := by
      rw [intervalIntegral.integral_of_le hst, integral_Icc_eq_integral_Ioc]
    simpa only [heq1, heq2] using hset
  exact le_of_tendsto (((tendsto_pM_norm_sq (u t)).const_mul (1 / 2 : ℝ)).add
      (hgM_int_lim_st.const_mul ν))
    (eventually_atTop.mpr ⟨0, fun M _ => hfin_st M⟩)

/-- Global existence of a Leray–Hopf weak solution together with the extracted Galerkin
subsequence converging uniformly in `H⁻³(𝕋³)³`, strongly in `L²([0, T]; L²(𝕋³)³)`, and weakly
in `L²(𝕋³)³` at every `t ≥ 0`. -/
theorem exists_lerayHopf_weak_solution_with_approximation {ν : ℝ} (hν : 0 < ν)
    {u₀ : PeriodicSobolevVec 3 0} (hu₀_real : IsRealVec u₀) (hu₀_div : IsDivFree u₀) :
    ∃ (u : ℝ → PeriodicSobolevVec 3 0) (φ : ℕ → ℕ)
      (S : ∀ N : ℕ, GalerkinSolution ν N u₀),
      StrictMono φ ∧
      IsLerayHopfWeakSolution ν u₀ u ∧
      (∀ T ≥ 0, ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t ∈ Icc 0 T,
        ‖inclusionVec (by norm_num : (-3 : ℝ) ≤ 0) ((S (φ n)).traj t).1 -
          inclusionVec (by norm_num : (-3 : ℝ) ≤ 0) (u t)‖ < ε) ∧
      (∀ T ≥ 0,
        Tendsto (fun n => ∫ s in (0 : ℝ)..T, ‖((S (φ n)).traj s).1 - u s‖ ^ 2)
          atTop (nhds 0)) ∧
      (∀ t ≥ 0, ∀ w : PeriodicSobolevVec 3 0,
        Tendsto (fun n => (⟪((S (φ n)).traj t).1, w⟫_ℂ).re) atTop (nhds (⟪u t, w⟫_ℂ).re)) := by
  have hS_ex : ∀ N : ℕ, Nonempty (GalerkinSolution ν N u₀) :=
    fun N => exists_galerkin_solution hν N hu₀_real
  let S : ∀ N : ℕ, GalerkinSolution ν N u₀ := fun N => (hS_ex N).some
  let uN : ℕ → ℝ → PeriodicSobolevVec 3 0 := fun N t => ((S N).traj t).1
  let inc : PeriodicSobolevVec 3 0 →L[ℂ] PeriodicSobolevVec 3 (-3) :=
    inclusionVec (by norm_num : (-3 : ℝ) ≤ 0)
  let L : ℝ := ν * ‖u₀‖ + convectiveBound 3 * ‖u₀‖ ^ 2
  have hL_nn : 0 ≤ L := by
    have hc : 0 ≤ convectiveBound 3 := convectiveBound_nonneg 3
    positivity
  have huN_bd : ∀ N t, 0 ≤ t → ‖uN N t‖ ≤ ‖u₀‖ :=
    fun N t ht => norm_galerkin_le hν (S N) ht
  have huN_lip : ∀ N s t, 0 ≤ s → 0 ≤ t →
      ‖inc (uN N t) - inc (uN N s)‖ ≤ L * |t - s| :=
    fun N s t hs ht => galerkin_lipschitz_hneg3 hν (S N) hs ht
  have huN_cont : ∀ N, ContinuousOn (uN N) (Ici 0) := fun N =>
    (GalerkinSpace N).subtypeL.continuous.comp_continuousOn fun t ht =>
      ((S N).hasDerivWithinAt t ht).continuousWithinAt
  have huN_grad_bd : ∀ N t, 0 ≤ t →
      ∫ s in (0 : ℝ)..t, gradNormSq (uN N s) ≤ ‖u₀‖ ^ 2 / (2 * ν) :=
    fun N t ht => integral_gradNormSq_galerkin_le hν (S N) ht
  have huN_grad_cont : ∀ N, ContinuousOn (fun s => gradNormSq (uN N s)) (Ici 0) := fun N => by
    have heq : EqOn (fun s => gradNormSq (uN N s)) (fun s => gM N (uN N s)) (Ici 0) := by
      intro s _
      unfold gradNormSq gM
      refine tsum_eq_sum fun k hk => ?_
      have hproj := ((S N).traj s).2.1
      have hz : ∀ i : Fin 3, (uN N s i).coeff k = 0 := fun i => by
        dsimp only [uN]
        rw [← hproj, coeff_galerkinProj]; simp [hk]
      simp [hz]
    refine ContinuousOn.congr ?_ heq
    exact continuousOn_finsetSum _ fun k _ =>
      continuousOn_const.mul <| continuousOn_finsetSum _ fun i _ =>
        (continuous_norm.comp_continuousOn (by
          have hc : Continuous fun v : PeriodicSobolevVec 3 0 => (v i).coeff k := by
            have heq' : (fun v : PeriodicSobolevVec 3 0 => (v i).coeff k) =
                fun v => conj ⟪v, modeVec 0 i k⟫_ℂ := funext fun v => by
              rw [inner_modeVec_right, Real.rpow_zero, Complex.ofReal_one, one_mul, Complex.conj_conj]
            rw [heq']
            exact Complex.conjCLE.continuous.comp (continuous_id.inner continuous_const)
          exact hc.comp_continuousOn (huN_cont N))).pow 2
  -- Enumerate nonnegative rationals and extract a diagonal subsequence converging in H⁻³.
  have hQ_ne : Nonempty {r : ℚ // 0 ≤ r} := ⟨⟨0, le_rfl⟩⟩
  obtain ⟨qsub, hqsurj⟩ := exists_surjective_nat {r : ℚ // 0 ≤ r}
  let q : ℕ → ℚ := fun m => (qsub m).1
  have hq_nn : ∀ m, 0 ≤ q m := fun m => (qsub m).2
  obtain ⟨φ, hφ_mono, hφ_rat⟩ := exists_diagonal_subseq_hneg3 uN huN_bd q hq_nn
  -- Uniform Cauchy on every [0, T] in H⁻³.
  have hcauchy : ∀ T ≥ 0, ∀ ε > 0, ∃ n₀ : ℕ, ∀ m ≥ n₀, ∀ n ≥ n₀, ∀ t ∈ Icc 0 T,
      ‖inc (uN (φ m) t) - inc (uN (φ n) t)‖ < ε := by
    intro T hT ε hε
    let δ : ℝ := ε / (3 * (L + 1))
    have hδ : 0 < δ := by positivity
    have hcover : ∀ t ∈ Icc 0 T, ∃ m : ℕ, |(t : ℝ) - (q m : ℝ)| < δ := fun t ht => by
      have hlo : max 0 (t - δ) < t + δ := max_lt (by linarith [ht.1]) (by linarith)
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlo
      have hr0 : (0 : ℚ) ≤ r := by
        have : (0 : ℝ) < (r : ℝ) := lt_of_le_of_lt (le_max_left _ _) hr1
        exact_mod_cast this.le
      obtain ⟨m, hm⟩ := hqsurj ⟨r, hr0⟩
      refine ⟨m, ?_⟩
      have hqm : q m = r := congrArg Subtype.val hm
      rw [hqm, abs_lt]
      constructor
      · linarith
      · have := lt_of_le_of_lt (le_max_right 0 (t - δ)) hr1
        linarith
    have hcomp : IsCompact (univ : Set ↥(Icc 0 T)) :=
      isCompact_univ_iff.mpr (isCompact_iff_compactSpace.mp isCompact_Icc)
    choose idx hidx using fun t : ↥(Icc 0 T) => hcover t.1 t.2
    obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover
      (fun t : ↥(Icc 0 T) => (fun s : ↥(Icc 0 T) => |s.1 - (q (idx t) : ℝ)|) ⁻¹' Iio δ)
      (fun t => isOpen_Iio.preimage
        (continuous_abs.comp (continuous_subtype_val.sub continuous_const)))
      (fun s _ => mem_iUnion.mpr ⟨s, hidx s⟩)
    have hN_rat : ∀ m : ℕ, ∃ Km : ℕ, ∀ i ≥ Km, ∀ j ≥ Km,
        ‖inc (uN (φ i) (q m)) - inc (uN (φ j) (q m))‖ < ε / 3 := fun m => by
      obtain ⟨v, hv⟩ := hφ_rat m
      rw [Metric.tendsto_atTop] at hv
      obtain ⟨Km, hKm⟩ := hv (ε / 6) (by positivity)
      refine ⟨Km, fun i hi j hj => ?_⟩
      have h1 : ‖inc (uN (φ i) (q m)) - v‖ < ε / 6 := by
        simpa [dist_eq_norm] using hKm i hi
      have h2 : ‖inc (uN (φ j) (q m)) - v‖ < ε / 6 := by
        simpa [dist_eq_norm] using hKm j hj
      calc ‖inc (uN (φ i) (q m)) - inc (uN (φ j) (q m))‖
          = ‖(inc (uN (φ i) (q m)) - v) - (inc (uN (φ j) (q m)) - v)‖ := by congr 1; abel
        _ ≤ ‖inc (uN (φ i) (q m)) - v‖ + ‖inc (uN (φ j) (q m)) - v‖ := norm_sub_le _ _
        _ < ε / 3 := by linarith
    choose Km hKm using hN_rat
    let n₀ : ℕ := F.sup fun t => Km (idx t)
    refine ⟨n₀, fun i hi j hj s hs => ?_⟩
    have hmem := hF (mem_univ (⟨s, hs⟩ : ↥(Icc 0 T)))
    simp only [mem_iUnion, mem_preimage, mem_Iio] at hmem
    obtain ⟨t, htF, hdist⟩ := hmem
    have hi' : Km (idx t) ≤ i := (Finset.le_sup (f := fun t => Km (idx t)) htF).trans hi
    have hj' : Km (idx t) ≤ j := (Finset.le_sup (f := fun t => Km (idx t)) htF).trans hj
    have hq_real_nn : (0 : ℝ) ≤ (q (idx t) : ℝ) := by exact_mod_cast hq_nn (idx t)
    have h1 : ‖inc (uN (φ i) s) - inc (uN (φ i) (q (idx t)))‖ < ε / 3 := by
      calc ‖inc (uN (φ i) s) - inc (uN (φ i) (q (idx t)))‖
          ≤ L * |s - (q (idx t) : ℝ)| := huN_lip (φ i) (q (idx t)) s hq_real_nn hs.1
        _ ≤ (L + 1) * |s - (q (idx t) : ℝ)| := by gcongr; linarith
        _ < (L + 1) * δ := mul_lt_mul_of_pos_left hdist (by positivity)
        _ = ε / 3 := by dsimp only [δ]; field_simp
    have h2 : ‖inc (uN (φ i) (q (idx t))) - inc (uN (φ j) (q (idx t)))‖ < ε / 3 :=
      hKm (idx t) i hi' j hj'
    have h3 : ‖inc (uN (φ j) (q (idx t))) - inc (uN (φ j) s)‖ < ε / 3 := by
      rw [norm_sub_rev]
      calc ‖inc (uN (φ j) s) - inc (uN (φ j) (q (idx t)))‖
          ≤ L * |s - (q (idx t) : ℝ)| := huN_lip (φ j) (q (idx t)) s hq_real_nn hs.1
        _ ≤ (L + 1) * |s - (q (idx t) : ℝ)| := by gcongr; linarith
        _ < (L + 1) * δ := mul_lt_mul_of_pos_left hdist (by positivity)
        _ = ε / 3 := by dsimp only [δ]; field_simp
    have htri : ‖inc (uN (φ i) s) - inc (uN (φ j) s)‖ ≤
        ‖inc (uN (φ i) s) - inc (uN (φ i) (q (idx t)))‖ +
          ‖inc (uN (φ i) (q (idx t))) - inc (uN (φ j) (q (idx t)))‖ +
          ‖inc (uN (φ j) (q (idx t))) - inc (uN (φ j) s)‖ := by
      have heq : inc (uN (φ i) s) - inc (uN (φ j) s) =
          (inc (uN (φ i) s) - inc (uN (φ i) (q (idx t)))) +
            (inc (uN (φ i) (q (idx t))) - inc (uN (φ j) (q (idx t)))) +
            (inc (uN (φ j) (q (idx t))) - inc (uN (φ j) s)) := by abel
      rw [heq]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  -- Pointwise limit U : ℝ → H⁻³(𝕋³)³ for all t ≥ 0.
  have hU_ex : ∀ t : ℝ, 0 ≤ t →
      ∃ v : PeriodicSobolevVec 3 (-3),
        Tendsto (fun n => inc (uN (φ n) t)) atTop (nhds v) := fun t ht => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    obtain ⟨n₀, hn₀⟩ := hcauchy t ht ε hε
    exact ⟨n₀, fun m hm n hn => by simpa [dist_eq_norm] using hn₀ m hm n hn t ⟨ht, le_rfl⟩⟩
  let U : ℝ → PeriodicSobolevVec 3 (-3) := fun t =>
    if ht : 0 ≤ t then (hU_ex t ht).choose else 0
  have hU_lim : ∀ t ≥ 0, Tendsto (fun n => inc (uN (φ n) t)) atTop (nhds (U t)) := fun t ht => by
    simp only [U, dite_eq_left ht]
    exact (hU_ex t ht).choose_spec
  have hU_unif : ∀ T ≥ 0, ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t ∈ Icc 0 T,
      ‖inc (uN (φ n) t) - U t‖ < ε := by
    intro T hT ε hε
    obtain ⟨n₀, hn₀⟩ := hcauchy T hT (ε / 2) (by positivity)
    refine ⟨n₀, fun n hn t ht => ?_⟩
    have hle : ‖inc (uN (φ n) t) - U t‖ ≤ ε / 2 := by
      have htend : Tendsto (fun m => ‖inc (uN (φ n) t) - inc (uN (φ m) t)‖)
          atTop (nhds ‖inc (uN (φ n) t) - U t‖) :=
        (tendsto_const_nhds.sub (hU_lim t ht.1)).norm
      exact le_of_tendsto htend <| eventually_atTop.mpr ⟨n₀, fun m hm =>
        (hn₀ n hn m hm t ht).le⟩
    linarith
  have hcoeff_unif : ∀ T ≥ 0, ∀ (i : Fin 3) (k : Fin 3 → ℤ),
      TendstoUniformlyOn (fun n t => (uN (φ n) t i).coeff k)
        (fun t => (U t i).coeff k) atTop (Icc 0 T) := by
    intro T hT i k
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let W : ℝ := sobolevWeight 3 k
    have hW : 0 < W := sobolevWeight_pos 3 k
    obtain ⟨n₀, hn₀⟩ := hU_unif T hT (ε / W) (div_pos hε hW)
    refine eventually_atTop.mpr ⟨n₀, fun n hn t ht => ?_⟩
    rw [dist_comm, dist_eq_norm]
    have hle := norm_coeff_le_hneg3 (inc (uN (φ n) t) - U t) i k
    have hrew : ((inc (uN (φ n) t) - U t) i).coeff k =
        (uN (φ n) t i).coeff k - (U t i).coeff k := by
      simp [inc]
    rw [hrew] at hle
    exact hle.trans_lt <| (mul_lt_mul_of_pos_left (hn₀ n hn t ht) hW).trans_eq (by field_simp)
  -- Show U t lies in L²(𝕋³)³ with ‖u t‖ ≤ ‖u₀‖ for every t ≥ 0.
  have hU_memL2 : ∀ t ≥ 0, ∀ i : Fin 3,
      Memℓp (fun k : Fin 3 → ℤ => (sobolevWeight 0 k : ℂ) * (U t i).coeff k) 2 := by
    intro t ht i
    rw [PeriodicSobolev.memℓp_weighted_iff]
    have hfin : ∀ S : Finset (Fin 3 → ℤ),
        ∑ k ∈ S, (1 + ‖torusFreq k‖ ^ 2) ^ (0 : ℝ) * ‖(U t i).coeff k‖ ^ 2 ≤ ‖u₀‖ ^ 2 := fun S => by
      have htend : Tendsto (fun n => ∑ k ∈ S, ‖(uN (φ n) t i).coeff k‖ ^ 2)
          atTop (nhds (∑ k ∈ S, ‖(U t i).coeff k‖ ^ 2)) :=
        tendsto_finsetSum S fun k _ => by
          have hc : Tendsto (fun n => (uN (φ n) t i).coeff k) atTop (nhds ((U t i).coeff k)) :=
            (hcoeff_unif t ht i k).tendsto_at ⟨ht, le_rfl⟩
          exact hc.norm.pow 2
      have hle : ∑ k ∈ S, ‖(U t i).coeff k‖ ^ 2 ≤ ‖u₀‖ ^ 2 :=
        le_of_tendsto htend <| eventually_atTop.mpr ⟨0, fun n _ => by
          have hs := PeriodicSobolev.summable_norm_sq (uN (φ n) t i)
          have h1 : ∑ k ∈ S, ‖(uN (φ n) t i).coeff k‖ ^ 2 ≤ ‖uN (φ n) t i‖ ^ 2 := by
            rw [PeriodicSobolev.norm_sq_eq_tsum]
            have := hs.sum_le_tsum S fun _ _ => by positivity
            simpa only [Real.rpow_zero, one_mul] using this
          exact h1.trans (pow_le_pow_left₀ (norm_nonneg _)
            ((PiLp.norm_apply_le _ i).trans (huN_bd (φ n) t ht)) 2)⟩
      simpa only [Real.rpow_zero, one_mul] using hle
    exact summable_of_sum_le (fun _ => by positivity) hfin
  let u : ℝ → PeriodicSobolevVec 3 0 := fun t =>
    if ht : 0 ≤ t then
      WithLp.toLp 2 fun i : Fin 3 => PeriodicSobolev.ofCoeff 0 (U t i).coeff (hU_memL2 t ht i)
    else 0
  have hu_coeff : ∀ {t : ℝ}, 0 ≤ t → ∀ i k, (u t i).coeff k = (U t i).coeff k := by
    intro t ht i k
    simp only [u, dite_eq_left ht]
    exact PeriodicSobolev.coeff_ofCoeff 0 (U t i).coeff (hU_memL2 t ht i) k
  have hinc_u : ∀ {t : ℝ}, 0 ≤ t → inc (u t) = U t := fun ht =>
    PiLp.ext fun i => PeriodicSobolev.ext_coeff fun k => by
      simp [inc, hu_coeff ht]
  have hU_unif_u : ∀ T ≥ 0, ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t ∈ Icc 0 T,
      ‖inc (uN (φ n) t) - inc (u t)‖ < ε := fun T hT ε hε => by
    obtain ⟨n₀, hn₀⟩ := hU_unif T hT ε hε
    exact ⟨n₀, fun n hn t ht => by rw [hinc_u ht.1]; exact hn₀ n hn t ht⟩
  have hu_bd : ∀ t ≥ 0, ‖u t‖ ≤ ‖u₀‖ := fun t ht => by
    have hsq : ‖u t‖ ^ 2 ≤ ‖u₀‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => PeriodicSobolev 3 0)]
      have hfin : ∀ M : ℕ, pM M (u t) ≤ ‖u₀‖ ^ 2 := fun M => by
        have htend : Tendsto (fun n => pM M (uN (φ n) t)) atTop (nhds (pM M (u t))) := by
          unfold pM
          refine tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun i _ => ?_
          rw [hu_coeff ht]
          exact ((hcoeff_unif t ht i k).tendsto_at ⟨ht, le_rfl⟩).norm.pow 2
        exact le_of_tendsto htend <| eventually_atTop.mpr ⟨0, fun n _ =>
          (pM_le_norm_sq M _).trans (pow_le_pow_left₀ (norm_nonneg _) (huN_bd (φ n) t ht) 2)⟩
      have hsum_eq : ∑ i : Fin 3, ‖u t i‖ ^ 2 =
          ∑' k : Fin 3 → ℤ, ∑ i : Fin 3, ‖(u t i).coeff k‖ ^ 2 := by
        have hi : ∀ i : Fin 3, ‖u t i‖ ^ 2 = ∑' k : Fin 3 → ℤ, ‖(u t i).coeff k‖ ^ 2 := fun i => by
          rw [PeriodicSobolev.norm_sq_eq_tsum]; exact tsum_congr fun k => by simp
        simp_rw [hi]
        exact (Summable.tsum_finsetSum fun i _ => by
          simpa only [Real.rpow_zero, one_mul] using PeriodicSobolev.summable_norm_sq (u t i)).symm
      rw [hsum_eq]
      have hsum_t : Summable fun k : Fin 3 → ℤ => ∑ i : Fin 3, ‖(u t i).coeff k‖ ^ 2 :=
        summable_sum fun i _ => by
          simpa only [Real.rpow_zero, one_mul] using PeriodicSobolev.summable_norm_sq (u t i)
      exact le_of_tendsto (tendsto_sum_freqCube_of_summable hsum_t)
        (eventually_atTop.mpr ⟨0, fun M _ => hfin M⟩)
    exact le_of_sq_le_sq hsq (norm_nonneg u₀)
  -- Reality, divergence-free condition, and initial condition.
  have hu_real : ∀ t ≥ 0, IsRealVec (u t) := fun t ht i k => by
    rw [hu_coeff ht, hu_coeff ht]
    have h1 := (hcoeff_unif t ht i (-k)).tendsto_at ⟨ht, le_rfl⟩
    have h2 : Tendsto (fun n => conj ((uN (φ n) t i).coeff k))
        atTop (nhds (conj ((U t i).coeff k))) :=
      Complex.conjCLE.continuous.continuousAt.tendsto.comp
        ((hcoeff_unif t ht i k).tendsto_at ⟨ht, le_rfl⟩)
    have h1' : Tendsto (fun n => conj ((uN (φ n) t i).coeff k))
        atTop (nhds ((U t i).coeff (-k))) :=
      h1.congr fun n => ((S (φ n)).traj t).2.2 i k
    exact tendsto_nhds_unique h1' h2
  have hu_div : ∀ t ≥ 0, IsDivFree (u t) := fun t ht k => by
    have htend : Tendsto (fun n => ∑ i : Fin 3, (torusFreq k i : ℂ) * (uN (φ n) t i).coeff k)
        atTop (nhds (∑ i : Fin 3, (torusFreq k i : ℂ) * (u t i).coeff k)) :=
      tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul <| by
        rw [hu_coeff ht]; exact (hcoeff_unif t ht i k).tendsto_at ⟨ht, le_rfl⟩
    have hzero : Tendsto (fun n => ∑ i : Fin 3, (torusFreq k i : ℂ) * (uN (φ n) t i).coeff k)
        atTop (nhds 0) :=
      tendsto_const_nhds.congr fun n => by
        have hp : galerkinProj (φ n) 0 (uN (φ n) t) = uN (φ n) t := ((S (φ n)).traj t).2.1
        have h0 := isDivFree_galerkinProj (φ n) 0 (uN (φ n) t) k
        rw [hp] at h0
        exact h0.symm
    exact tendsto_nhds_unique htend hzero
  have hu_init : u 0 = u₀ := by
    refine PiLp.ext fun i => PeriodicSobolev.ext_coeff fun k => ?_
    rw [hu_coeff le_rfl]
    have h1 := (hcoeff_unif 0 le_rfl i k).tendsto_at ⟨le_rfl, le_rfl⟩
    have h2 : Tendsto (fun n => (galerkinProj (φ n) 0 u₀ i).coeff k) atTop (nhds ((u₀ i).coeff k)) := by
      have hp := (tendsto_galerkinProj hu₀_div).comp hφ_mono.tendsto_atTop
      have hc : Continuous fun v : PeriodicSobolevVec 3 0 => (v i).coeff k := by
        have heq' : (fun v : PeriodicSobolevVec 3 0 => (v i).coeff k) =
            fun v => conj ⟪v, modeVec 0 i k⟫_ℂ := funext fun v => by
          rw [inner_modeVec_right, Real.rpow_zero, Complex.ofReal_one, one_mul, Complex.conj_conj]
        rw [heq']
        exact Complex.conjCLE.continuous.comp (continuous_id.inner continuous_const)
      exact hc.continuousAt.tendsto.comp hp
    have h1' : Tendsto (fun n => (galerkinProj (φ n) 0 u₀ i).coeff k)
        atTop (nhds ((U 0 i).coeff k)) :=
      h1.congr fun n => by
        dsimp only [uN]
        rw [(S (φ n)).init_eq]
    exact tendsto_nhds_unique h1' h2
  -- Weak convergence uniformly on every [0, T] and weak continuity of u in L².
  have hweak_unif : ∀ T ≥ 0, ∀ w : PeriodicSobolevVec 3 0,
      TendstoUniformlyOn (fun n t => (⟪uN (φ n) t, w⟫_ℂ).re)
        (fun t => (⟪u t, w⟫_ℂ).re) atTop (Icc 0 T) := by
    intro T hT w
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hcut := Metric.tendsto_atTop.mp (tendsto_freqCutoffVec w)
      (ε / (4 * (‖u₀‖ + 1))) (by positivity)
    obtain ⟨R, hR⟩ := hcut
    let wR : PeriodicSobolevVec 3 0 := freqCutoffVec 0 0 R w
    let wR3 : PeriodicSobolevVec 3 3 := freqCutoffVec 0 3 R w
    have hR_err : ‖w - wR‖ < ε / (4 * (‖u₀‖ + 1)) := by
      simpa [wR, dist_eq_norm, norm_sub_rev] using hR R le_rfl
    obtain ⟨n₀, hn₀⟩ := hU_unif_u T hT (ε / (2 * (‖wR3‖ + 1))) (by positivity)
    refine eventually_atTop.mpr ⟨n₀, fun n hn t ht => ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have hpair_eq : (⟪uN (φ n) t - u t, wR⟫_ℂ).re =
        (sobolevPairing 3 (inc (uN (φ n) t) - inc (u t)) wR3).re := by
      rw [PiLp.inner_apply, sobolevPairing, Complex.re_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [PeriodicSobolev.inner_eq_tsum,
        tsum_eq_sum (s := freqCube 3 R) (fun k hk => by simp [wR, coeff_freqCutoffVec, hk]),
        tsum_eq_sum (s := freqCube 3 R) (fun k hk => by simp [wR3, coeff_freqCutoffVec, hk]),
        Complex.re_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hc : (((uN (φ n) t - u t) i).coeff k) = (uN (φ n) t i).coeff k - (u t i).coeff k :=
        PeriodicSobolev.coeff_sub _ _ _
      have hc' : (((inc (uN (φ n) t) - inc (u t)) i).coeff k) =
          (uN (φ n) t i).coeff k - (u t i).coeff k := by
        change (inc (uN (φ n) t) i - inc (u t) i).coeff k = _
        rw [PeriodicSobolev.coeff_sub, coeff_inclusionVec, coeff_inclusionVec]
      simp only [Real.rpow_zero, Complex.ofReal_one, one_mul, hc, hc', wR, wR3,
        coeff_freqCutoffVec, hk, ite_true]
      rw [← Complex.conj_re (conj (((uN (φ n) t).ofLp i).coeff k - ((u t).ofLp i).coeff k) *
        (w.ofLp i).coeff k), map_mul, starRingEnd_self_apply, mul_comm]
    have hsplit : (⟪uN (φ n) t, w⟫_ℂ).re - (⟪u t, w⟫_ℂ).re =
        (⟪uN (φ n) t - u t, wR⟫_ℂ).re + (⟪uN (φ n) t - u t, w - wR⟫_ℂ).re := by
      rw [← Complex.sub_re, ← Complex.add_re, ← inner_add_right, ← inner_sub_left]
      congr 1; congr 1; abel
    have h1 : |(⟪uN (φ n) t - u t, wR⟫_ℂ).re| < ε / 2 := by
      rw [hpair_eq]
      calc |(sobolevPairing 3 (inc (uN (φ n) t) - inc (u t)) wR3).re|
          ≤ ‖sobolevPairing 3 (inc (uN (φ n) t) - inc (u t)) wR3‖ := Complex.abs_re_le_norm _
        _ ≤ ‖inc (uN (φ n) t) - inc (u t)‖ * ‖wR3‖ := norm_sobolevPairing_le 3 _ _
        _ ≤ ‖inc (uN (φ n) t) - inc (u t)‖ * (‖wR3‖ + 1) := by gcongr; linarith
        _ < (ε / (2 * (‖wR3‖ + 1))) * (‖wR3‖ + 1) :=
            mul_lt_mul_of_pos_right (hn₀ n hn t ht) (by positivity)
        _ = ε / 2 := by field_simp
    have h2 : |(⟪uN (φ n) t - u t, w - wR⟫_ℂ).re| < ε / 2 := by
      have hdiff_bd : ‖uN (φ n) t - u t‖ ≤ 2 * (‖u₀‖ + 1) := by
        calc ‖uN (φ n) t - u t‖ ≤ ‖uN (φ n) t‖ + ‖u t‖ := norm_sub_le _ _
          _ ≤ ‖u₀‖ + ‖u₀‖ := add_le_add (huN_bd (φ n) t ht.1) (hu_bd t ht.1)
          _ ≤ 2 * (‖u₀‖ + 1) := by linarith
      calc |(⟪uN (φ n) t - u t, w - wR⟫_ℂ).re|
          ≤ ‖⟪uN (φ n) t - u t, w - wR⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖uN (φ n) t - u t‖ * ‖w - wR‖ := norm_inner_le_norm _ _
        _ ≤ (2 * (‖u₀‖ + 1)) * ‖w - wR‖ :=
            mul_le_mul_of_nonneg_right hdiff_bd (norm_nonneg _)
        _ < (2 * (‖u₀‖ + 1)) * (ε / (4 * (‖u₀‖ + 1))) :=
            mul_lt_mul_of_pos_left hR_err (by positivity)
        _ = ε / 2 := by field_simp; ring
    rw [hsplit]
    exact (abs_add_le _ _).trans_lt (by linarith)
  have hu_weak_cont : ∀ w : PeriodicSobolevVec 3 0,
      ContinuousOn (fun t => (⟪u t, w⟫_ℂ).re) (Ici 0) := fun w t ht => by
    let T : ℝ := t + 1
    have hT : 0 ≤ T := by dsimp only [T]; linarith [show (0 : ℝ) ≤ t from ht]
    have hc : ContinuousOn (fun s => (⟪u s, w⟫_ℂ).re) (Icc 0 T) :=
      (hweak_unif T hT w).continuousOn <| (eventually_atTop.mpr ⟨0, fun n _ =>
        Complex.continuous_re.comp_continuousOn
          (((huN_cont (φ n)).mono Icc_subset_Ici_self).inner continuousOn_const)⟩).frequently
    have hmem : Icc 0 T ∈ 𝓝[Ici (0 : ℝ)] t := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Iio T, Iio_mem_nhds (by linarith), fun s hs => ⟨hs.2, hs.1.le⟩⟩
    exact (hc t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hmem
  have hu_meas : ∀ T ≥ 0, AEStronglyMeasurable u (volume.restrict (Icc 0 T)) := fun T _ => by
    have hcont : ∀ R : ℕ, ContinuousOn (fun s => freqCutoffVec 0 0 R (u s)) (Icc 0 T) := fun R => by
      have heq : (fun s => freqCutoffVec 0 0 R (u s)) =
          fun s => ∑ i : Fin 3, ∑ k ∈ freqCube 3 R, ((u s i).coeff k) • modeVec 0 i k :=
        funext fun s => freqCutoffVec_eq_sum_modeVec R (u s)
      rw [heq]
      exact continuousOn_finsetSum _ fun i _ =>
        continuousOn_finsetSum _ fun k _ =>
          ((continuousOn_coeff_of_weak hu_weak_cont i k).mono Icc_subset_Ici_self).smul
            continuousOn_const
    exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun R => (hcont R).aestronglyMeasurable measurableSet_Icc)
      (ae_of_all _ fun s => tendsto_freqCutoffVec (u s))
  -- Finite-cube energy inequality, H¹ integrability, and global Leray–Hopf energy inequality.
  have hgM_unif : ∀ T ≥ 0, ∀ M : ℕ,
      TendstoUniformlyOn (fun n s => gM M (uN (φ n) s))
        (fun s => gM M (u s)) atTop (Icc 0 T) := fun T hT M => by
    have hcont_t : ∀ (i : Fin 3) (k : Fin 3 → ℤ),
        ContinuousOn (fun s => (u s i).coeff k) (Icc 0 T) :=
      fun i k => (continuousOn_coeff_of_weak hu_weak_cont i k).mono Icc_subset_Ici_self
    have hterm : ∀ k ∈ freqCube 3 M, ∀ i : Fin 3,
        TendstoUniformlyOn (fun n s => ‖(uN (φ n) s i).coeff k‖ ^ 2)
          (fun s => ‖(u s i).coeff k‖ ^ 2) atTop (Icc 0 T) := fun k _ i => by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hcu := Metric.tendstoUniformlyOn_iff.mp (hcoeff_unif T hT i k)
      have hB : ∀ n, ∀ s ∈ Icc 0 T, ‖(uN (φ n) s i).coeff k‖ ≤ ‖u₀‖ := fun n s hs => by
        have h := norm_coeff_le_sobolev (uN (φ n) s i) k
        simp only [neg_zero, sobolevWeight_zero, one_mul] at h
        exact h.trans ((PiLp.norm_apply_le _ i).trans (huN_bd (φ n) s hs.1))
      have hBu : ∀ s ∈ Icc 0 T, ‖(u s i).coeff k‖ ≤ ‖u₀‖ := fun s hs => by
        have h := norm_coeff_le_sobolev (u s i) k
        simp only [neg_zero, sobolevWeight_zero, one_mul] at h
        exact h.trans ((PiLp.norm_apply_le _ i).trans (hu_bd s hs.1))
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hcu (ε / (2 * (‖u₀‖ + 1))) (by positivity))
      refine eventually_atTop.mpr ⟨n₀, fun n hn s hs => ?_⟩
      rw [Real.dist_eq, hu_coeff hs.1]
      have hd : ‖(U s i).coeff k - (uN (φ n) s i).coeff k‖ < ε / (2 * (‖u₀‖ + 1)) := by
        simpa [dist_eq_norm] using hn₀ n hn s hs
      have hdiff_sq : |‖(U s i).coeff k‖ ^ 2 - ‖(uN (φ n) s i).coeff k‖ ^ 2| =
          |‖(U s i).coeff k‖ - ‖(uN (φ n) s i).coeff k‖| *
            (‖(U s i).coeff k‖ + ‖(uN (φ n) s i).coeff k‖) := by
        rw [show ‖(U s i).coeff k‖ ^ 2 - ‖(uN (φ n) s i).coeff k‖ ^ 2 =
            (‖(U s i).coeff k‖ - ‖(uN (φ n) s i).coeff k‖) *
              (‖(U s i).coeff k‖ + ‖(uN (φ n) s i).coeff k‖) by ring, abs_mul,
          abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      rw [hdiff_sq]
      have h1 : |‖(U s i).coeff k‖ - ‖(uN (φ n) s i).coeff k‖| ≤
          ‖(U s i).coeff k - (uN (φ n) s i).coeff k‖ := abs_norm_sub_norm_le _ _
      have h2 : ‖(U s i).coeff k‖ + ‖(uN (φ n) s i).coeff k‖ ≤ 2 * (‖u₀‖ + 1) := by
        have h3 := hBu s hs; rw [hu_coeff hs.1] at h3
        linarith [hB n s hs]
      calc |‖(U s i).coeff k‖ - ‖(uN (φ n) s i).coeff k‖| *
              (‖(U s i).coeff k‖ + ‖(uN (φ n) s i).coeff k‖)
          ≤ ‖(U s i).coeff k - (uN (φ n) s i).coeff k‖ * (2 * (‖u₀‖ + 1)) :=
            mul_le_mul h1 h2 (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
        _ < (ε / (2 * (‖u₀‖ + 1))) * (2 * (‖u₀‖ + 1)) :=
            mul_lt_mul_of_pos_right hd (by positivity)
        _ = ε := by field_simp
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let W : ℝ := 1 + ∑ k ∈ freqCube 3 M, ‖torusFreq k‖ ^ 2
    have hW : 0 < W := by
      have : 0 ≤ ∑ k ∈ freqCube 3 M, ‖torusFreq k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hN_each : ∀ k ∈ freqCube 3 M, ∀ i : Fin 3,
        ∃ nki : ℕ, ∀ n ≥ nki, ∀ s ∈ Icc 0 T,
          |‖(u s i).coeff k‖ ^ 2 - ‖(uN (φ n) s i).coeff k‖ ^ 2| < ε / (3 * W) := fun k hk i => by
      have := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp (hterm k hk i)
        (ε / (3 * W)) (by positivity))
      obtain ⟨nki, hnki⟩ := this
      exact ⟨nki, fun n hn s hs => by simpa [Real.dist_eq] using hnki n hn s hs⟩
    let pick : (Fin 3 → ℤ) → Fin 3 → ℕ := fun k i =>
      if hk : k ∈ freqCube 3 M then (hN_each k hk i).choose else 0
    let n₀ : ℕ := (freqCube 3 M).sup fun k => Finset.univ.sup fun i : Fin 3 => pick k i
    refine eventually_atTop.mpr ⟨n₀, fun n hn s hs => ?_⟩
    rw [Real.dist_eq]
    unfold gM
    rw [← Finset.sum_sub_distrib]
    calc |∑ k ∈ freqCube 3 M,
            (‖torusFreq k‖ ^ 2 * ∑ i : Fin 3, ‖(u s i).coeff k‖ ^ 2 -
              ‖torusFreq k‖ ^ 2 * ∑ i : Fin 3, ‖(uN (φ n) s i).coeff k‖ ^ 2)|
        ≤ ∑ k ∈ freqCube 3 M,
            ‖torusFreq k‖ ^ 2 *
              ∑ i : Fin 3, |‖(u s i).coeff k‖ ^ 2 - ‖(uN (φ n) s i).coeff k‖ ^ 2| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _), ← Finset.sum_sub_distrib]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg _)
      _ ≤ ∑ k ∈ freqCube 3 M, ‖torusFreq k‖ ^ 2 * ∑ _i : Fin 3, (ε / (3 * W)) := by
          refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ => ?_) (sq_nonneg _)
          have hge : pick k i ≤ n :=
            ((Finset.le_sup (f := fun i : Fin 3 => pick k i) (Finset.mem_univ i)).trans
              (Finset.le_sup (f := fun k => Finset.univ.sup fun i : Fin 3 => pick k i) hk)).trans hn
          have hspec := (hN_each k hk i).choose_spec
          simp only [pick, dite_eq_left hk] at hge
          exact (hspec n hge s hs).le
      _ = (∑ k ∈ freqCube 3 M, ‖torusFreq k‖ ^ 2) * (ε / W) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat, ← Finset.sum_mul]
          congr 1
          field_simp
      _ < W * (ε / W) := mul_lt_mul_of_pos_right (by dsimp only [W]; linarith) (div_pos hε hW)
      _ = ε := by field_simp
  have hgM_cont : ∀ T ≥ 0, ∀ M : ℕ, ContinuousOn (fun s => gM M (u s)) (Icc 0 T) := fun T _ M =>
    continuousOn_finsetSum _ fun k _ =>
      continuousOn_const.mul <| continuousOn_finsetSum _ fun i _ =>
        (continuous_norm.comp_continuousOn
          ((continuousOn_coeff_of_weak hu_weak_cont i k).mono Icc_subset_Ici_self)).pow 2
  have hfin_en : ∀ T ≥ 0, ∀ M : ℕ,
      (1 / 2 : ℝ) * pM M (u T) + ν * ∫ s in (0 : ℝ)..T, gM M (u s) ≤ (1 / 2 : ℝ) * ‖u₀‖ ^ 2 := by
    intro T hT M
    have hp_lim : Tendsto (fun n => pM M (uN (φ n) T)) atTop (nhds (pM M (u T))) := by
      unfold pM
      refine tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun i _ => ?_
      rw [hu_coeff hT]
      exact ((hcoeff_unif T hT i k).tendsto_at ⟨hT, le_rfl⟩).norm.pow 2
    have hg_lim : Tendsto (fun n => ∫ s in (0 : ℝ)..T, gM M (uN (φ n) s))
        atTop (nhds (∫ s in (0 : ℝ)..T, gM M (u s))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
        (hgM_unif T hT M) (ε / (T + 1)) (by positivity))
      refine ⟨n₀, fun n hn => ?_⟩
      have hcont_n : ContinuousOn (fun s => gM M (uN (φ n) s)) (Icc 0 T) :=
        continuousOn_finsetSum _ fun k _ =>
          continuousOn_const.mul <| continuousOn_finsetSum _ fun i _ =>
            (continuous_norm.comp_continuousOn (by
              have hc : Continuous fun v : PeriodicSobolevVec 3 0 => (v i).coeff k := by
                have heq' : (fun v : PeriodicSobolevVec 3 0 => (v i).coeff k) =
                    fun v => conj ⟪v, modeVec 0 i k⟫_ℂ := funext fun v => by
                  rw [inner_modeVec_right, Real.rpow_zero, Complex.ofReal_one, one_mul,
                    Complex.conj_conj]
                rw [heq']
                exact Complex.conjCLE.continuous.comp (continuous_id.inner continuous_const)
              exact hc.comp_continuousOn ((huN_cont (φ n)).mono Icc_subset_Ici_self))).pow 2
      have hsub : (∫ s in (0 : ℝ)..T, gM M (uN (φ n) s)) - (∫ s in (0 : ℝ)..T, gM M (u s)) =
          ∫ s in (0 : ℝ)..T, (gM M (uN (φ n) s) - gM M (u s)) :=
        (intervalIntegral.integral_sub (hcont_n.intervalIntegrable_of_Icc hT)
          ((hgM_cont T hT M).intervalIntegrable_of_Icc hT)).symm
      rw [Real.dist_eq, hsub]
      calc |∫ s in (0 : ℝ)..T, (gM M (uN (φ n) s) - gM M (u s))|
          ≤ ∫ s in (0 : ℝ)..T, |gM M (uN (φ n) s) - gM M (u s)| :=
            intervalIntegral.abs_integral_le_integral_abs hT
        _ ≤ ∫ _s in (0 : ℝ)..T, (ε / (T + 1)) :=
            intervalIntegral.integral_mono_on hT
              ((hcont_n.sub (hgM_cont T hT M)).abs.intervalIntegrable_of_Icc hT)
              intervalIntegrable_const fun s hs => by
                rw [abs_sub_comm]
                have hd := hn₀ n hn s hs
                rw [Real.dist_eq] at hd
                exact hd.le
        _ = T * (ε / (T + 1)) := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        _ < (T + 1) * (ε / (T + 1)) := mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
        _ = ε := by field_simp
    have hlhs_lim := (hp_lim.const_mul (1 / 2 : ℝ)).add (hg_lim.const_mul ν)
    refine le_of_tendsto hlhs_lim (eventually_atTop.mpr ⟨0, fun n _ => ?_⟩)
    have h1 : pM M (uN (φ n) T) ≤ ‖uN (φ n) T‖ ^ 2 := pM_le_norm_sq M _
    have h2 : ∫ s in (0 : ℝ)..T, gM M (uN (φ n) s) ≤
        ∫ s in (0 : ℝ)..T, gradNormSq (uN (φ n) s) := by
      have hcont_n : ContinuousOn (fun s => gM M (uN (φ n) s)) (Icc 0 T) :=
        continuousOn_finsetSum _ fun k _ =>
          continuousOn_const.mul <| continuousOn_finsetSum _ fun i _ =>
            (continuous_norm.comp_continuousOn (by
              have hc : Continuous fun v : PeriodicSobolevVec 3 0 => (v i).coeff k := by
                have heq' : (fun v : PeriodicSobolevVec 3 0 => (v i).coeff k) =
                    fun v => conj ⟪v, modeVec 0 i k⟫_ℂ := funext fun v => by
                  rw [inner_modeVec_right, Real.rpow_zero, Complex.ofReal_one, one_mul,
                    Complex.conj_conj]
                rw [heq']
                exact Complex.conjCLE.continuous.comp (continuous_id.inner continuous_const)
              exact hc.comp_continuousOn ((huN_cont (φ n)).mono Icc_subset_Ici_self))).pow 2
      exact intervalIntegral.integral_mono_on hT
        (hcont_n.intervalIntegrable_of_Icc hT)
        (((huN_grad_cont (φ n)).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT)
        fun s _ => gM_le_gradNormSq M (hasFiniteGradNorm_of_galerkin ((S (φ n)).traj s).2.1)
    have hen := galerkin_energy_eq (S (φ n)) hT
    have hproj : ‖galerkinProj (φ n) 0 u₀‖ ^ 2 ≤ ‖u₀‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_galerkinProj_le (φ n) 0 u₀) 2
    nlinarith
  have hgrad_props : ∀ T ≥ 0,
      (∀ᵐ s ∂(volume.restrict (Icc 0 T)), HasFiniteGradNorm (u s)) ∧
      Integrable (fun s => gradNormSq (u s)) (volume.restrict (Icc 0 T)) ∧
      (1 / 2 : ℝ) * ‖u T‖ ^ 2 + ν * ∫ s in (0 : ℝ)..T, gradNormSq (u s) ≤ (1 / 2 : ℝ) * ‖u₀‖ ^ 2 := by
    intro T hT
    let f : ℕ → ℝ → ℝ≥0∞ := fun M s => ENNReal.ofReal (gM M (u s))
    have hf_meas : ∀ M, AEMeasurable (f M) (volume.restrict (Icc 0 T)) := fun M =>
      ((hgM_cont T hT M).aestronglyMeasurable measurableSet_Icc).aemeasurable.ennreal_ofReal
    have hf_mono : Monotone f := fun M₁ M₂ hM s => ENNReal.ofReal_le_ofReal (gM_mono hM (u s))
    have hsup_eq : ∀ s, (⨆ M : ℕ, f M s) =
        ∑' k : Fin 3 → ℤ, ENNReal.ofReal (‖torusFreq k‖ ^ 2 * ∑ i : Fin 3, ‖(u s i).coeff k‖ ^ 2) := by
      intro s
      have hterm_nn : ∀ k, 0 ≤ ‖torusFreq k‖ ^ 2 * ∑ i : Fin 3, ‖(u s i).coeff k‖ ^ 2 :=
        fun _ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      apply le_antisymm
      · refine iSup_le fun M => ?_
        dsimp only [f, gM]
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hterm_nn k]
        exact ENNReal.sum_le_tsum (freqCube 3 M)
      · rw [ENNReal.tsum_eq_iSup_sum]
        refine iSup_le fun S => ?_
        obtain ⟨M, hsub⟩ := exists_subset_freqCube S
        calc ∑ k ∈ S, ENNReal.ofReal (‖torusFreq k‖ ^ 2 * ∑ i : Fin 3, ‖(u s i).coeff k‖ ^ 2)
            ≤ ∑ k ∈ freqCube 3 M, ENNReal.ofReal (‖torusFreq k‖ ^ 2 * ∑ i : Fin 3, ‖(u s i).coeff k‖ ^ 2) :=
              Finset.sum_le_sum_of_subset hsub
          _ = f M s := (ENNReal.ofReal_sum_of_nonneg fun k _ => hterm_nn k).symm
          _ ≤ ⨆ R : ℕ, f R s := le_iSup (fun R => f R s) M
    have hlint_le : ∫⁻ s in Icc 0 T, (⨆ M : ℕ, f M s) ∂volume ≤
        ENNReal.ofReal (‖u₀‖ ^ 2 / (2 * ν)) := by
      rw [lintegral_iSup' hf_meas (ae_of_all _ fun s M₁ M₂ hM => hf_mono hM s)]
      refine iSup_le fun M => ?_
      have hint_M : Integrable (fun s => gM M (u s)) (volume.restrict (Icc 0 T)) :=
        (hgM_cont T hT M).integrableOn_Icc
      rw [← ofReal_integral_eq_lintegral_ofReal hint_M (ae_of_all _ fun s => gM_nonneg M (u s))]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := hfin_en T hT M
      have heq_int : ∫ s in Icc 0 T, gM M (u s) = ∫ s in (0 : ℝ)..T, gM M (u s) := by
        rw [intervalIntegral.integral_of_le hT, integral_Icc_eq_integral_Ioc]
      rw [heq_int, le_div_iff₀ (by positivity)]
      nlinarith [pM_nonneg M (u T)]
    have hae_fin : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), HasFiniteGradNorm (u s) := by
      have hlt := ae_lt_top' (AEMeasurable.iSup hf_meas)
        (lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top).ne
      filter_upwards [hlt] with s hs
      rw [hsup_eq s] at hs
      have hnn : ∀ k, 0 ≤ ‖torusFreq k‖ ^ 2 * ∑ i : Fin 3, ‖(u s i).coeff k‖ ^ 2 :=
        fun _ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact summable_of_sum_le (c := (∑' k : Fin 3 → ℤ,
          ENNReal.ofReal (‖torusFreq k‖ ^ 2 * ∑ i : Fin 3, ‖(u s i).coeff k‖ ^ 2)).toReal)
        hnn fun S => by
          have h1 : ENNReal.ofReal (∑ k ∈ S, ‖torusFreq k‖ ^ 2 * ∑ i : Fin 3, ‖(u s i).coeff k‖ ^ 2) ≤
              ∑' k : Fin 3 → ℤ,
                ENNReal.ofReal (‖torusFreq k‖ ^ 2 * ∑ i : Fin 3, ‖(u s i).coeff k‖ ^ 2) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hnn k]
            exact ENNReal.sum_le_tsum S
          exact (ENNReal.ofReal_le_iff_le_toReal hs.ne).mp h1
    have hgrad_tend_ae : ∀ᵐ s ∂(volume.restrict (Icc 0 T)),
        Tendsto (fun M : ℕ => gM M (u s)) atTop (nhds (gradNormSq (u s))) := by
      filter_upwards [hae_fin] with s hs
      exact tendsto_sum_freqCube_of_summable hs
    have hgrad_meas : AEStronglyMeasurable (fun s => gradNormSq (u s)) (volume.restrict (Icc 0 T)) :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun M => (hgM_cont T hT M).aestronglyMeasurable measurableSet_Icc) hgrad_tend_ae
    have hgrad_int : Integrable (fun s => gradNormSq (u s)) (volume.restrict (Icc 0 T)) := by
      refine ⟨hgrad_meas, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun s => gradNormSq_nonneg (u s))]
      have heq_ae : (fun s => ENNReal.ofReal (gradNormSq (u s))) =ᵐ[volume.restrict (Icc 0 T)]
          fun s => ⨆ M : ℕ, f M s := by
        filter_upwards [hae_fin] with s hs
        rw [hsup_eq s]
        exact ENNReal.ofReal_tsum_of_nonneg
          (fun _ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hs
      rw [lintegral_congr_ae heq_ae]
      exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
    have hgM_int_lim : Tendsto (fun M => ∫ s in (0 : ℝ)..T, gM M (u s))
        atTop (nhds (∫ s in (0 : ℝ)..T, gradNormSq (u s))) := by
      have hset : Tendsto (fun M => ∫ s in Icc 0 T, gM M (u s))
          atTop (nhds (∫ s in Icc 0 T, gradNormSq (u s))) :=
        tendsto_integral_of_dominated_convergence (fun s => gradNormSq (u s))
          (fun M => (hgM_cont T hT M).aestronglyMeasurable measurableSet_Icc)
          hgrad_int
          (fun M => by
            filter_upwards [hae_fin] with s hs
            rw [Real.norm_of_nonneg (gM_nonneg M (u s))]
            exact gM_le_gradNormSq M hs)
          hgrad_tend_ae
      have heq1 : ∀ M, ∫ s in (0 : ℝ)..T, gM M (u s) = ∫ s in Icc 0 T, gM M (u s) := fun M => by
        rw [intervalIntegral.integral_of_le hT, integral_Icc_eq_integral_Ioc]
      have heq2 : ∫ s in (0 : ℝ)..T, gradNormSq (u s) = ∫ s in Icc 0 T, gradNormSq (u s) := by
        rw [intervalIntegral.integral_of_le hT, integral_Icc_eq_integral_Ioc]
      simpa only [heq1, heq2] using hset
    have hpM_lim : Tendsto (fun M => pM M (u T)) atTop (nhds (‖u T‖ ^ 2)) := by
      have hsum_t : Summable fun k : Fin 3 → ℤ => ∑ i : Fin 3, ‖(u T i).coeff k‖ ^ 2 :=
        summable_sum fun i _ => by
          simpa only [Real.rpow_zero, one_mul] using PeriodicSobolev.summable_norm_sq (u T i)
      have heq : ‖u T‖ ^ 2 = ∑' k : Fin 3 → ℤ, ∑ i : Fin 3, ‖(u T i).coeff k‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => PeriodicSobolev 3 0)]
        have hi : ∀ i : Fin 3, ‖u T i‖ ^ 2 = ∑' k : Fin 3 → ℤ, ‖(u T i).coeff k‖ ^ 2 := fun i => by
          rw [PeriodicSobolev.norm_sq_eq_tsum]; exact tsum_congr fun k => by simp
        simp_rw [hi]
        exact (Summable.tsum_finsetSum fun i _ => by
          simpa only [Real.rpow_zero, one_mul] using PeriodicSobolev.summable_norm_sq (u T i)).symm
      rw [heq]
      exact tendsto_sum_freqCube_of_summable hsum_t
    have henergy := le_of_tendsto ((hpM_lim.const_mul (1 / 2 : ℝ)).add (hgM_int_lim.const_mul ν))
      (eventually_atTop.mpr ⟨0, fun M _ => hfin_en T hT M⟩)
    exact ⟨hae_fin, hgrad_int, henergy⟩
  -- Strong L²([0, T]; L²(𝕋³)³) convergence via Friedrichs' inequality.
  have hstrong_L2 : ∀ T ≥ 0,
      Tendsto (fun n => ∫ s in (0 : ℝ)..T, ‖uN (φ n) s - u s‖ ^ 2) atTop (nhds 0) := by
    intro T hT
    obtain ⟨hae_fin, hgrad_int, henergy⟩ := hgrad_props T hT
    have hu_grad_bd : ∫ s in (0 : ℝ)..T, gradNormSq (u s) ≤ ‖u₀‖ ^ 2 / (2 * ν) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg ‖u T‖]
    rw [Metric.tendsto_atTop]
    intro ε hε
    let cπ : ℝ := 1 + 1 / (2 * Real.pi) ^ 2
    have hcπ_nn : 0 ≤ cπ := by dsimp only [cπ]; positivity
    let K : ℝ := 2 * cπ * ‖u₀‖ ^ 2 / ν + 1
    have hK : 0 < K := by positivity
    have hft := Metric.tendsto_atTop.mp (tendsto_freqTailBound_zero (by norm_num : (0 : ℝ) < 2))
      (ε / (2 * K)) (by positivity)
    obtain ⟨R, hR⟩ := hft
    have hR_lt : freqTailBound 2 R < ε / (2 * K) := by
      have h := hR R le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (freqTailBound_nonneg 2 R)] at h
    have htail_lt : freqTailBound 2 R * (2 * cπ * ‖u₀‖ ^ 2 / ν) < ε / 2 := by
      calc freqTailBound 2 R * (2 * cπ * ‖u₀‖ ^ 2 / ν)
          ≤ freqTailBound 2 R * K := mul_le_mul_of_nonneg_left (by dsimp only [K]; linarith) (freqTailBound_nonneg 2 R)
        _ < (ε / (2 * K)) * K := mul_lt_mul_of_pos_right hR_lt hK
        _ = ε / 2 := by field_simp
    have hlow_unif : ∀ k ∈ freqCube 3 R, ∀ i : Fin 3,
        ∃ nki : ℕ, ∀ n ≥ nki, ∀ s ∈ Icc 0 T,
          ‖(uN (φ n) s i).coeff k - (u s i).coeff k‖ ^ 2 <
            ε / (2 * (3 * ((freqCube 3 R).card + 1) * (T + 1))) := fun k _ i => by
      let δ : ℝ := Real.sqrt (ε / (2 * (3 * ((freqCube 3 R).card + 1) * (T + 1))))
      have hden_pos : (0 : ℝ) < 2 * (3 * ((freqCube 3 R).card + 1) * (T + 1)) := by
        have h1 : (0 : ℝ) < (freqCube 3 R).card + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (freqCube 3 R).card]
        have h2 : (0 : ℝ) < T + 1 := by linarith
        linarith [mul_pos h1 h2]
      have hδ : 0 < δ := Real.sqrt_pos.mpr (div_pos hε hden_pos)
      obtain ⟨nki, hnki⟩ := eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp (hcoeff_unif T hT i k) δ hδ)
      refine ⟨nki, fun n hn s hs => ?_⟩
      have hd : ‖(uN (φ n) s i).coeff k - (u s i).coeff k‖ < δ := by
        rw [hu_coeff hs.1, ← norm_neg, neg_sub]
        have hlt := hnki n hn s hs
        rwa [dist_eq_norm] at hlt
      have hden_pos : (0 : ℝ) < 2 * (3 * ((freqCube 3 R).card + 1) * (T + 1)) := by
        have h1 : (0 : ℝ) < (freqCube 3 R).card + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (freqCube 3 R).card]
        have h2 : (0 : ℝ) < T + 1 := by linarith
        linarith [mul_pos h1 h2]
      calc ‖(uN (φ n) s i).coeff k - (u s i).coeff k‖ ^ 2
          < δ ^ 2 := by nlinarith [norm_nonneg ((uN (φ n) s i).coeff k - (u s i).coeff k)]
        _ = ε / (2 * (3 * ((freqCube 3 R).card + 1) * (T + 1))) :=
            Real.sq_sqrt (div_nonneg hε.le hden_pos.le)
    let pick : (Fin 3 → ℤ) → Fin 3 → ℕ := fun k i =>
      if hk : k ∈ freqCube 3 R then (hlow_unif k hk i).choose else 0
    let n₀ : ℕ := (freqCube 3 R).sup fun k => Finset.univ.sup fun i : Fin 3 => pick k i
    refine ⟨n₀, fun n hn => ?_⟩
    have hdiff_nn : 0 ≤ ∫ s in (0 : ℝ)..T, ‖uN (φ n) s - u s‖ ^ 2 :=
      intervalIntegral.integral_nonneg hT fun _ _ => sq_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiff_nn]
    have hdiff_int : Integrable (fun s => ‖uN (φ n) s - u s‖ ^ 2) (volume.restrict (Icc 0 T)) := by
      have hm : AEStronglyMeasurable (fun s => ‖uN (φ n) s - u s‖ ^ 2) (volume.restrict (Icc 0 T)) :=
        ((((huN_cont (φ n)).mono Icc_subset_Ici_self).aestronglyMeasurable measurableSet_Icc).sub
          (hu_meas T hT)).norm.pow 2
      refine (integrable_const ((2 * ‖u₀‖) ^ 2)).mono' hm ?_
      refine (ae_restrict_mem measurableSet_Icc).mono fun s hs => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hbd : ‖uN (φ n) s - u s‖ ≤ 2 * ‖u₀‖ :=
        (norm_sub_le _ _).trans (by linarith [huN_bd (φ n) s hs.1, hu_bd s hs.1])
      exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
    have hpR_int : Integrable (fun s => pM R (uN (φ n) s - u s)) (volume.restrict (Icc 0 T)) := by
      have hm : AEStronglyMeasurable (fun s => pM R (uN (φ n) s - u s))
          (volume.restrict (Icc 0 T)) := by
        unfold pM
        refine Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
          Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
        have hc : Continuous fun v : PeriodicSobolevVec 3 0 => (v i).coeff k := by
          have heq' : (fun v : PeriodicSobolevVec 3 0 => (v i).coeff k) =
              fun v => conj ⟪v, modeVec 0 i k⟫_ℂ := funext fun v => by
            rw [inner_modeVec_right, Real.rpow_zero, Complex.ofReal_one, one_mul, Complex.conj_conj]
          rw [heq']
          exact Complex.conjCLE.continuous.comp (continuous_id.inner continuous_const)
        exact (hc.comp_aestronglyMeasurable
          ((((huN_cont (φ n)).mono Icc_subset_Ici_self).aestronglyMeasurable measurableSet_Icc).sub
            (hu_meas T hT))).norm.pow 2
      refine (integrable_const ((2 * ‖u₀‖) ^ 2)).mono' hm ?_
      refine (ae_restrict_mem measurableSet_Icc).mono fun s hs => ?_
      rw [Real.norm_of_nonneg (pM_nonneg R _)]
      have hbd : ‖uN (φ n) s - u s‖ ≤ 2 * ‖u₀‖ :=
        (norm_sub_le _ _).trans (by linarith [huN_bd (φ n) s hs.1, hu_bd s hs.1])
      exact (pM_le_norm_sq R _).trans (pow_le_pow_left₀ (norm_nonneg _) hbd 2)
    have hgn_int : Integrable (fun s => gradNormSq (uN (φ n) s)) (volume.restrict (Icc 0 T)) :=
      ((huN_grad_cont (φ n)).mono Icc_subset_Ici_self).integrableOn_Icc
    have hrhs_int : Integrable (fun s => pM R (uN (φ n) s - u s) +
        (2 * cπ * freqTailBound 2 R) * (gradNormSq (uN (φ n) s) + gradNormSq (u s)))
        (volume.restrict (Icc 0 T)) :=
      hpR_int.add ((hgn_int.add hgrad_int).const_mul _)
    have hpw : ∀ᵐ s ∂(volume.restrict (Icc 0 T)),
        ‖uN (φ n) s - u s‖ ^ 2 ≤ pM R (uN (φ n) s - u s) +
          (2 * cπ * freqTailBound 2 R) * (gradNormSq (uN (φ n) s) + gradNormSq (u s)) := by
      filter_upwards [hae_fin] with s hs
      have hfn : HasFiniteGradNorm (uN (φ n) s) :=
        hasFiniteGradNorm_of_galerkin ((S (φ n)).traj s).2.1
      have hsub_fin : HasFiniteGradNorm (uN (φ n) s - u s) :=
        Summable.of_nonneg_of_le
          (fun _ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          (fun k => by
            have hsum : ∑ i : Fin 3, ‖((uN (φ n) s - u s) i).coeff k‖ ^ 2 ≤
                2 * ∑ i : Fin 3, ‖(uN (φ n) s i).coeff k‖ ^ 2 +
                  2 * ∑ i : Fin 3, ‖(u s i).coeff k‖ ^ 2 := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun i _ => ?_
              change ‖(uN (φ n) s i - u s i).coeff k‖ ^ 2 ≤ _
              rw [PeriodicSobolev.coeff_sub]
              have h1 := norm_sub_le ((uN (φ n) s i).coeff k) ((u s i).coeff k)
              nlinarith [norm_nonneg ((uN (φ n) s i).coeff k), norm_nonneg ((u s i).coeff k),
                norm_nonneg ((uN (φ n) s i).coeff k - (u s i).coeff k),
                sq_nonneg (‖(uN (φ n) s i).coeff k‖ - ‖(u s i).coeff k‖)]
            calc ‖torusFreq k‖ ^ 2 * ∑ i : Fin 3, ‖((uN (φ n) s - u s) i).coeff k‖ ^ 2
                ≤ ‖torusFreq k‖ ^ 2 *
                    (2 * ∑ i : Fin 3, ‖(uN (φ n) s i).coeff k‖ ^ 2 +
                      2 * ∑ i : Fin 3, ‖(u s i).coeff k‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
              _ = _ := by ring)
          ((hfn.mul_left 2).add (hs.mul_left 2))
      have h1 := norm_sq_le_friedrichs R hsub_fin
      have h2 := gradNormSq_sub_le hfn hs
      have hcf : 0 ≤ cπ * freqTailBound 2 R := mul_nonneg hcπ_nn (freqTailBound_nonneg 2 R)
      nlinarith
    have hint_le : ∫ s in (0 : ℝ)..T, ‖uN (φ n) s - u s‖ ^ 2 ≤
        (∫ s in Icc 0 T, pM R (uN (φ n) s - u s)) +
          (2 * cπ * freqTailBound 2 R) *
            ((∫ s in (0 : ℝ)..T, gradNormSq (uN (φ n) s)) +
              (∫ s in (0 : ℝ)..T, gradNormSq (u s))) := by
      have h1 : ∫ s in Icc 0 T, ‖uN (φ n) s - u s‖ ^ 2 ≤
          ∫ s in Icc 0 T, (pM R (uN (φ n) s - u s) +
            (2 * cπ * freqTailBound 2 R) * (gradNormSq (uN (φ n) s) + gradNormSq (u s))) :=
        integral_mono_ae hdiff_int hrhs_int hpw
      rw [integral_add (f := fun s => pM R (uN (φ n) s - u s))
          (g := fun s => (2 * cπ * freqTailBound 2 R) * (gradNormSq (uN (φ n) s) + gradNormSq (u s)))
          hpR_int ((hgn_int.add hgrad_int).const_mul _),
        integral_const_mul,
        integral_add (f := fun s => gradNormSq (uN (φ n) s)) (g := fun s => gradNormSq (u s))
          hgn_int hgrad_int] at h1
      simpa only [intervalIntegral.integral_of_le hT, integral_Icc_eq_integral_Ioc] using h1
    have hpR_lt : ∫ s in Icc 0 T, pM R (uN (φ n) s - u s) < ε / 2 := by
      have hc : ∀ s ∈ Icc 0 T, pM R (uN (φ n) s - u s) ≤
          ε / (2 * (T + 1)) := fun s hs => by
        unfold pM
        calc ∑ k ∈ freqCube 3 R, ∑ i : Fin 3, ‖((uN (φ n) s - u s) i).coeff k‖ ^ 2
            ≤ ∑ _k ∈ freqCube 3 R, ∑ _i : Fin 3,
                (ε / (2 * (3 * ((freqCube 3 R).card + 1) * (T + 1)))) := by
              refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun i _ => ?_
              change ‖(uN (φ n) s i - u s i).coeff k‖ ^ 2 ≤ _
              rw [PeriodicSobolev.coeff_sub]
              have hge : pick k i ≤ n :=
                ((Finset.le_sup (f := fun i : Fin 3 => pick k i) (Finset.mem_univ i)).trans
                  (Finset.le_sup (f := fun k => Finset.univ.sup fun i : Fin 3 => pick k i) hk)).trans hn
              have hspec := (hlow_unif k hk i).choose_spec
              simp only [pick, dite_eq_left hk] at hge
              exact (hspec n hge s hs).le
          _ = ((freqCube 3 R).card : ℝ) * 3 *
                (ε / (2 * (3 * ((freqCube 3 R).card + 1) * (T + 1)))) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_ofNat]
              ring
          _ ≤ (((freqCube 3 R).card : ℝ) + 1) * 3 *
                (ε / (2 * (3 * ((freqCube 3 R).card + 1) * (T + 1)))) := by
              have hc1 : ((freqCube 3 R).card : ℝ) * 3 ≤ (((freqCube 3 R).card : ℝ) + 1) * 3 := by linarith
              have hc2 : 0 ≤ ε / (2 * (3 * ((freqCube 3 R).card + 1) * (T + 1))) :=
                div_nonneg hε.le (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (freqCube 3 R).card])) (by linarith)))
              exact mul_le_mul_of_nonneg_right hc1 hc2
          _ = ε / (2 * (T + 1)) := by
              have hcard_ne : (((freqCube 3 R).card : ℝ) + 1) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) (freqCube 3 R).card]
              have hT_ne : T + 1 ≠ 0 := by linarith
              field_simp [hcard_ne, hT_ne]
      have h1 : ∫ s in Icc 0 T, pM R (uN (φ n) s - u s) ≤
          ∫ _s in Icc 0 T, (ε / (2 * (T + 1))) :=
        integral_mono_ae hpR_int (integrable_const _)
          ((ae_restrict_mem measurableSet_Icc).mono hc)
      calc ∫ s in Icc 0 T, pM R (uN (φ n) s - u s)
          ≤ T * (ε / (2 * (T + 1))) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith : 0 ≤ T - 0), sub_zero] at h1
            exact h1
        _ < (T + 1) * (ε / (2 * (T + 1))) :=
            mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε / 2 := by field_simp
    have hsum_grad : (∫ s in (0 : ℝ)..T, gradNormSq (uN (φ n) s)) +
        (∫ s in (0 : ℝ)..T, gradNormSq (u s)) ≤ ‖u₀‖ ^ 2 / ν := by
      have h1 := huN_grad_bd (φ n) T hT
      have heq : ‖u₀‖ ^ 2 / ν = ‖u₀‖ ^ 2 / (2 * ν) + ‖u₀‖ ^ 2 / (2 * ν) := by ring
      linarith [hu_grad_bd, heq]
    have htail_bd : (2 * cπ * freqTailBound 2 R) *
        ((∫ s in (0 : ℝ)..T, gradNormSq (uN (φ n) s)) +
          (∫ s in (0 : ℝ)..T, gradNormSq (u s))) < ε / 2 := by
      calc (2 * cπ * freqTailBound 2 R) *
              ((∫ s in (0 : ℝ)..T, gradNormSq (uN (φ n) s)) +
                (∫ s in (0 : ℝ)..T, gradNormSq (u s)))
          ≤ (2 * cπ * freqTailBound 2 R) * (‖u₀‖ ^ 2 / ν) :=
            mul_le_mul_of_nonneg_left hsum_grad (mul_nonneg (by positivity) (freqTailBound_nonneg 2 R))
        _ = freqTailBound 2 R * (2 * cπ * ‖u₀‖ ^ 2 / ν) := by ring
        _ < ε / 2 := htail_lt
    linarith
  have hstrong_L1 : ∀ T ≥ 0,
      Tendsto (fun n => ∫ s in (0 : ℝ)..T, ‖uN (φ n) s - u s‖) atTop (nhds 0) :=
    fun T hT => strong_L1_of_strong_L2 (f := fun n => uN (φ n))
      (fun n => huN_cont (φ n)) (fun n => huN_bd (φ n)) hu_bd hu_meas hstrong_L2 hT
  have hweak_eq_bd : ∀ {T : ℝ}, 0 ≤ T →
      ∀ {ψ ψ' : ℝ → PeriodicSobolevVec 3 3},
        (∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (ψ' t) (Icc 0 T) t) →
        ContinuousOn ψ' (Icc 0 T) →
        (∀ t ∈ Icc 0 T, IsRealVec (ψ t) ∧ IsDivFree (ψ t)) →
        (⟪u T, inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (ψ T)⟫_ℂ).re -
            (⟪u₀, inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (ψ 0)⟫_ℂ).re -
            (∫ t in (0 : ℝ)..T,
              (⟪u t, inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (ψ' t)⟫_ℂ).re) +
            ν * (∫ t in (0 : ℝ)..T,
              (⟪u t, inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (negLaplacianH3 (ψ t))⟫_ℂ).re) +
            (∫ t in (0 : ℝ)..T, convectiveTrilinDiv (u t) (u t) (ψ t)) = 0 :=
    fun {T} hT {ψ ψ'} hψ_deriv hψ'_cont hψ_adm =>
      lerayHopf_pass_weak_limit hu₀_div S φ hφ_mono hu_bd huN_bd huN_cont hu_meas hweak_unif
        hstrong_L1 hT hψ_deriv hψ'_cont hψ_adm
  -- Extract a further subsequence converging pointwise a.e. on [0, ∞) to prove the strong energy inequality.
  obtain ⟨ψ, hψ_mono, hae_pt⟩ :=
    exists_ae_subseq_of_tendsto_L2 (f := fun n => uN (φ n))
      (fun n => huN_cont (φ n)) (fun n => huN_bd (φ n)) hu_bd hu_meas hstrong_L2
  have hae_energy : ∀ᵐ s ∂(volume.restrict (Ici 0)), ∀ t ≥ s,
      (1 / 2 : ℝ) * ‖u t‖ ^ 2 + ν * ∫ τ in s..t, gradNormSq (u τ) ≤ (1 / 2 : ℝ) * ‖u s‖ ^ 2 := by
    have hcoeff_χ : ∀ t ≥ 0, ∀ (i : Fin 3) (k : Fin 3 → ℤ),
        Tendsto (fun n => (((S (φ (ψ n))).traj t).1 i).coeff k) atTop (nhds ((u t i).coeff k)) :=
      fun t ht i k => by
        rw [hu_coeff ht]
        exact ((hcoeff_unif t ht i k).tendsto_at ⟨ht, le_rfl⟩).comp hψ_mono.tendsto_atTop
    have hgM_unif_χ : ∀ T ≥ 0, ∀ M : ℕ,
        TendstoUniformlyOn (fun n τ => gM M ((S (φ (ψ n))).traj τ).1)
          (fun τ => gM M (u τ)) atTop (Icc 0 T) := fun T hT M => by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
        (hgM_unif T hT M) ε hε)
      exact eventually_atTop.mpr ⟨n₀, fun n hn τ hτ => hn₀ (ψ n) (hn.trans (hψ_mono.id_le n)) τ hτ⟩
    filter_upwards [ae_restrict_mem measurableSet_Ici, hae_pt] with s hs hpt
    intro t hst
    exact lerayHopf_strong_energy_at hν S (φ ∘ ψ) huN_cont huN_grad_cont
      hcoeff_χ hgM_unif_χ hgM_cont
      (fun T hT => ⟨(hgrad_props T hT).1, (hgrad_props T hT).2.1⟩) hs hst hpt
  refine ⟨u, φ ∘ ψ, S, hφ_mono.comp hψ_mono,
    ⟨hu_real, hu_div, hu_init, hu_weak_cont,
      fun t ht => (hgrad_props t ht).2.1,
      fun t ht => (hgrad_props t ht).1,
      fun t ht => (hgrad_props t ht).2.2,
      hae_energy,
      hweak_eq_bd⟩,
    fun T hT ε hε => by
      obtain ⟨n₀, hn₀⟩ := hU_unif_u T hT ε hε
      exact ⟨n₀, fun n hn t ht => hn₀ (ψ n) (hn.trans (hψ_mono.id_le n)) t ht⟩,
    fun T hT => (hstrong_L2 T hT).comp hψ_mono.tendsto_atTop,
    fun t ht w => ((hweak_unif t ht w).tendsto_at ⟨ht, le_rfl⟩).comp hψ_mono.tendsto_atTop⟩

/-- **Global Existence of Leray–Hopf Weak Solutions** (Temam Ch. III §3, Theorem 3.1;
Robinson–Rodrigo–Sadowski Ch. 4, Theorems 4.4 and 4.6): for every viscosity `ν > 0` and real-valued
divergence-free initial datum `u₀ ∈ L²_σ(𝕋³)`, there exists a global Leray–Hopf weak solution
on `[0, ∞)` satisfying the strong energy inequality for `s = 0` and `volume`-a.e. `s ∈ [0, ∞)`
(equivalently a.e. `s > 0`), for all `t ≥ s`. -/
theorem exists_lerayHopf_weak_solution {ν : ℝ} (hν : 0 < ν)
    {u₀ : PeriodicSobolevVec 3 0} (hu₀_real : IsRealVec u₀) (hu₀_div : IsDivFree u₀) :
    ∃ u : ℝ → PeriodicSobolevVec 3 0, IsLerayHopfWeakSolution ν u₀ u := by
  obtain ⟨u, _, _, _, hu, _, _, _⟩ :=
    exists_lerayHopf_weak_solution_with_approximation hν hu₀_real hu₀_div
  exact ⟨u, hu⟩

/-- Measurable `H¹(𝕋³)³` lift of a Leray–Hopf weak solution with `L²_loc([0, ∞); H¹(𝕋³)³)`
integrability and the energy inequality written in terms of `partialDerivH1`. -/
theorem exists_h1_lift_of_lerayHopf {ν : ℝ} (hν : 0 < ν) {u₀ : PeriodicSobolevVec 3 0}
    {u : ℝ → PeriodicSobolevVec 3 0} (hu : IsLerayHopfWeakSolution ν u₀ u) :
    ∃ v : ℝ → PeriodicSobolevVec 3 1,
      (∀ t ≥ 0, ∀ᵐ s ∂(volume.restrict (Icc 0 t)),
        inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (v s) = u s) ∧
      (∀ t ≥ 0, AEStronglyMeasurable v (volume.restrict (Icc 0 t))) ∧
      (∀ t ≥ 0, Integrable (fun s => ‖v s‖ ^ 2) (volume.restrict (Icc 0 t))) ∧
      (∀ t ≥ 0,
        (1 / 2 : ℝ) * ‖u t‖ ^ 2 +
            ν * ∫ s in (0 : ℝ)..t, ∑ i : Fin 3, ∑ j : Fin 3, ‖partialDerivH1 j (v s i)‖ ^ 2 ≤
          (1 / 2 : ℝ) * ‖u₀‖ ^ 2) := by
  classical
  let v : ℝ → PeriodicSobolevVec 3 1 := fun s =>
    if hs : HasFiniteGradNorm (u s) then h1Lift (u s) hs else 0
  have hv_inc : ∀ t ≥ 0, ∀ᵐ s ∂(volume.restrict (Icc 0 t)),
      inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (v s) = u s := fun t ht => by
    filter_upwards [hu.ae_hasFiniteGradNorm t ht] with s hs
    simp only [v, dite_eq_left hs, inclusionVec_h1Lift]
  have hv_meas : ∀ t ≥ 0, AEStronglyMeasurable v (volume.restrict (Icc 0 t)) := fun t ht => by
    have hlim : ∀ᵐ s ∂(volume.restrict (Icc 0 t)),
        Tendsto (fun R : ℕ => freqCutoffVec 0 1 R (u s)) atTop (nhds (v s)) := by
      filter_upwards [hu.ae_hasFiniteGradNorm t ht] with s hs
      have heq : (fun R : ℕ => freqCutoffVec 0 1 R (u s)) =
          fun R => freqCutoffVec 1 1 R (v s) := funext fun R =>
        PiLp.ext fun i => PeriodicSobolev.ext_coeff fun k => by
          simp only [coeff_freqCutoffVec, v, dite_eq_left hs]
          by_cases hk : k ∈ freqCube 3 R
          · simp [hk, h1Lift]
          · simp [hk]
      rw [heq]
      exact tendsto_freqCutoffVec (v s)
    exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun R => (freqCutoffVec 0 1 R).continuous.comp_aestronglyMeasurable
        (hu.aestronglyMeasurable ht)) hlim
  have hv_int : ∀ t ≥ 0, Integrable (fun s => ‖v s‖ ^ 2) (volume.restrict (Icc 0 t)) := by
    intro t ht
    have hbd_u : ∀ s ≥ 0, ‖u s‖ ^ 2 ≤ ‖u₀‖ ^ 2 := fun s hs => by
      have hen := hu.energy_ineq s hs
      have hgnn : 0 ≤ ∫ τ in (0 : ℝ)..s, gradNormSq (u τ) :=
        intervalIntegral.integral_nonneg hs fun _ _ => gradNormSq_nonneg _
      nlinarith
    have heq_ae : (fun s => ‖v s‖ ^ 2) =ᵐ[volume.restrict (Icc 0 t)]
        fun s => ‖u s‖ ^ 2 + gradNormSq (u s) := by
      filter_upwards [hu.ae_hasFiniteGradNorm t ht] with s hs
      simp only [v, dite_eq_left hs]
      rw [norm_sq_h1_eq, inclusionVec_h1Lift]
    have hu_sq_int : Integrable (fun s => ‖u s‖ ^ 2) (volume.restrict (Icc 0 t)) :=
      (integrable_const (‖u₀‖ ^ 2)).mono'
        ((hu.aestronglyMeasurable ht).norm.pow 2)
        ((ae_restrict_mem measurableSet_Icc).mono fun s hs => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hbd_u s hs.1)
    exact (hu_sq_int.add (hu.integrable_gradNormSq t ht)).congr heq_ae.symm
  have hv_en : ∀ t ≥ 0,
      (1 / 2 : ℝ) * ‖u t‖ ^ 2 +
          ν * ∫ s in (0 : ℝ)..t, ∑ i : Fin 3, ∑ j : Fin 3, ‖partialDerivH1 j (v s i)‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖u₀‖ ^ 2 := fun t ht => by
    have hcongr : ∫ s in (0 : ℝ)..t, ∑ i : Fin 3, ∑ j : Fin 3, ‖partialDerivH1 j (v s i)‖ ^ 2 =
        ∫ s in (0 : ℝ)..t, gradNormSq (u s) := by
      rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
        ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [hu.ae_hasFiniteGradNorm t ht] with s hs
      simp only [v, dite_eq_left hs]
      rw [← gradNormSq_eq_sum_partialDeriv, inclusionVec_h1Lift]
    rw [hcongr]
    exact hu.energy_ineq t ht
  exact ⟨v, hv_inc, hv_meas, hv_int, hv_en⟩

/-! ## Non-Vacuous Witnesses -/

private def k1Mode : Fin 3 → ℤ := ![1, 0, 0]
private def k2Mode : Fin 3 → ℤ := ![0, 1, 0]

private theorem norm_torusFreq_k1Mode_sq : ‖torusFreq k1Mode‖ ^ 2 = (2 * Real.pi) ^ 2 := by
  rw [norm_torusFreq_sq]
  simp [k1Mode, Fin.sum_univ_three]

private theorem k1Mode_ne_neg : k1Mode ≠ -k1Mode := by
  intro h; have := congrFun h 0; simp [k1Mode] at this

private theorem k2Mode_ne_neg : k2Mode ≠ -k2Mode := by
  intro h; have := congrFun h 1; simp [k2Mode] at this

/-- Explicit divergence-free real shear-mode initial datum `2 cos(2π x₁) e₂` in `L²_σ(𝕋³)`. -/
noncomputable def singleModeInit : PeriodicSobolevVec 3 0 :=
  modeVec 0 1 ![1, 0, 0] + modeVec 0 1 (-(![1, 0, 0] : Fin 3 → ℤ))

private theorem coeff_singleModeInit (i : Fin 3) (k : Fin 3 → ℤ) :
    (singleModeInit i).coeff k =
      if i = 1 ∧ (k = k1Mode ∨ k = -k1Mode) then 1 else 0 := by
  unfold singleModeInit
  change ((modeVec 0 1 k1Mode i : PeriodicSobolev 3 0) + modeVec 0 1 (-k1Mode) i).coeff k = _
  rw [PeriodicSobolev.coeff_add, coeff_modeVec, coeff_modeVec]
  by_cases hi : i = 1
  · subst hi
    by_cases h1 : k = k1Mode
    · subst h1; simp [k1Mode_ne_neg]
    · by_cases h2 : k = -k1Mode
      · subst h2; simp [h1]
      · simp [h1, h2]
  · simp [hi]

theorem isRealVec_singleModeInit : IsRealVec singleModeInit := fun i k => by
  rw [coeff_singleModeInit, coeff_singleModeInit]
  have hiff : (-k = k1Mode ∨ -k = -k1Mode) ↔ (k = k1Mode ∨ k = -k1Mode) := by
    constructor <;> rintro (h | h)
    · right; exact neg_eq_iff_eq_neg.mp h
    · left; exact neg_injective h
    · right; rw [h]
    · left; rw [h, neg_neg]
  simp only [hiff]
  split_ifs <;> simp

theorem isDivFree_singleModeInit : IsDivFree singleModeInit := fun k => by
  rw [Fin.sum_univ_three]
  simp only [coeff_singleModeInit]
  by_cases hk : k = k1Mode ∨ k = -k1Mode
  · rcases hk with rfl | rfl <;> simp [torusFreq_apply, k1Mode]
  · simp [hk]

theorem norm_sq_singleModeInit : ‖singleModeInit‖ ^ 2 = 2 := by
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => PeriodicSobolev 3 0), Fin.sum_univ_three]
  have h0 : ‖singleModeInit 0‖ ^ 2 = 0 := by
    rw [PeriodicSobolev.norm_sq_eq_tsum]; simp [coeff_singleModeInit]
  have h2 : ‖singleModeInit 2‖ ^ 2 = 0 := by
    rw [PeriodicSobolev.norm_sq_eq_tsum]; simp [coeff_singleModeInit]
  have h1 : ‖singleModeInit 1‖ ^ 2 = 2 := by
    rw [PeriodicSobolev.norm_sq_eq_tsum]
    have hsum : (∑' k : Fin 3 → ℤ,
        (1 + ‖torusFreq k‖ ^ 2) ^ (0 : ℝ) * ‖(singleModeInit 1).coeff k‖ ^ 2) =
        ∑ k ∈ ({k1Mode, -k1Mode} : Finset (Fin 3 → ℤ)), (1 : ℝ) := by
      rw [tsum_eq_sum (s := ({k1Mode, -k1Mode} : Finset (Fin 3 → ℤ)))]
      · refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        simp [coeff_singleModeInit, hk]
      · intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [coeff_singleModeInit, hk.1, hk.2]
    rw [hsum, Finset.sum_pair k1Mode_ne_neg]
    norm_num
  rw [h0, h1, h2]; norm_num

theorem gradNormSq_singleModeInit : gradNormSq singleModeInit = 2 * (2 * Real.pi) ^ 2 := by
  unfold gradNormSq
  rw [tsum_eq_sum (s := ({k1Mode, -k1Mode} : Finset (Fin 3 → ℤ)))]
  · rw [Finset.sum_pair k1Mode_ne_neg]
    have ht1 : ‖torusFreq k1Mode‖ ^ 2 = (2 * Real.pi) ^ 2 := norm_torusFreq_k1Mode_sq
    have ht2 : ‖torusFreq (-k1Mode)‖ ^ 2 = (2 * Real.pi) ^ 2 := by
      rw [torusFreq_neg, norm_neg, norm_torusFreq_k1Mode_sq]
    rw [ht1, ht2]
    simp [Fin.sum_univ_three, coeff_singleModeInit]
    ring
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [coeff_singleModeInit, hk.1, hk.2]

/-- Explicit exact decaying Leray–Hopf weak solution `e^{-ν (2π)² t} singleModeInit`. -/
noncomputable def singleModeSolution (ν : ℝ) (t : ℝ) : PeriodicSobolevVec 3 0 :=
  Real.exp (-ν * (2 * Real.pi) ^ 2 * t) • singleModeInit

private theorem norm_sq_singleModeSolution (ν t : ℝ) :
    ‖singleModeSolution ν t‖ ^ 2 = 2 * Real.exp (-2 * ν * (2 * Real.pi) ^ 2 * t) := by
  unfold singleModeSolution
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, norm_sq_singleModeInit,
    ← Real.exp_nat_mul]
  ring_nf

private theorem gradNormSq_singleModeSolution (ν t : ℝ) :
    gradNormSq (singleModeSolution ν t) =
      2 * (2 * Real.pi) ^ 2 * Real.exp (-2 * ν * (2 * Real.pi) ^ 2 * t) := by
  have heq : gradNormSq (singleModeSolution ν t) =
      (Real.exp (-ν * (2 * Real.pi) ^ 2 * t)) ^ 2 * gradNormSq singleModeInit := by
    unfold gradNormSq singleModeSolution
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have hcoeff : ∀ i : Fin 3,
        ‖((Real.exp (-ν * (2 * Real.pi) ^ 2 * t) • singleModeInit) i).coeff k‖ ^ 2 =
          (Real.exp (-ν * (2 * Real.pi) ^ 2 * t)) ^ 2 * ‖(singleModeInit i).coeff k‖ ^ 2 :=
      fun i => by
        rw [show (Real.exp (-ν * (2 * Real.pi) ^ 2 * t) • singleModeInit) i =
            Real.exp (-ν * (2 * Real.pi) ^ 2 * t) • (singleModeInit i) from rfl,
          coeff_smul_real, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
    simp_rw [hcoeff, ← Finset.mul_sum]; ring
  rw [heq, gradNormSq_singleModeInit, ← Real.exp_nat_mul]
  ring_nf

private theorem singleModeSolution_energy_eq_on {ν : ℝ} (_hν : 0 < ν) {s t : ℝ} :
    (1 / 2 : ℝ) * ‖singleModeSolution ν t‖ ^ 2 +
        ν * ∫ τ in s..t, gradNormSq (singleModeSolution ν τ) =
      (1 / 2 : ℝ) * ‖singleModeSolution ν s‖ ^ 2 := by
  let α : ℝ := 2 * ν * (2 * Real.pi) ^ 2
  have hderiv : ∀ τ ∈ uIcc s t,
      HasDerivAt (fun ρ => -Real.exp (-α * ρ)) (α * Real.exp (-α * τ)) τ := fun τ _ => by
    have h1 : HasDerivAt (fun ρ => -Real.exp (-α * ρ)) (-(Real.exp (-α * τ) * (-α * 1))) τ :=
      ((hasDerivAt_id τ).const_mul (-α)).exp.neg
    exact h1.congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable s t)
  have hint : ν * ∫ τ in s..t, gradNormSq (singleModeSolution ν τ) =
      Real.exp (-α * s) - Real.exp (-α * t) := by
    have hrew : (fun τ => ν * gradNormSq (singleModeSolution ν τ)) =
        fun τ => α * Real.exp (-α * τ) := funext fun τ => by
      rw [gradNormSq_singleModeSolution]; dsimp only [α]; ring_nf
    rw [← intervalIntegral.integral_const_mul, hrew, hftc]
    ring
  rw [hint, norm_sq_singleModeSolution, norm_sq_singleModeSolution]
  dsimp only [α]
  ring_nf

/-- Exact energy equality for `singleModeSolution` for all `ν > 0` and `t ≥ 0`. -/
theorem singleModeSolution_energy_eq {ν : ℝ} (hν : 0 < ν) {t : ℝ} (_ht : 0 ≤ t) :
    (1 / 2 : ℝ) * ‖singleModeSolution ν t‖ ^ 2 +
        ν * ∫ s in (0 : ℝ)..t, gradNormSq (singleModeSolution ν s) =
      (1 / 2 : ℝ) * ‖singleModeInit‖ ^ 2 := by
  simpa [singleModeSolution] using singleModeSolution_energy_eq_on hν (s := 0) (t := t)

/-- Strict energy decay for `singleModeSolution` when `ν > 0` and `t > 0`. -/
theorem singleModeSolution_strict_decay {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    ‖singleModeSolution ν t‖ ^ 2 < ‖singleModeInit‖ ^ 2 := by
  rw [norm_sq_singleModeSolution, norm_sq_singleModeInit]
  have hlt : -2 * ν * (2 * Real.pi) ^ 2 * t < 0 := by
    have hp : 0 < 2 * ν * (2 * Real.pi) ^ 2 * t := by positivity
    linarith
  have hexp : Real.exp (-2 * ν * (2 * Real.pi) ^ 2 * t) < 1 := Real.exp_lt_one_iff.mpr hlt
  linarith


/-- `singleModeSolution ν` is a genuine global Leray–Hopf weak solution for every `ν > 0`. -/
theorem isLerayHopfWeakSolution_singleMode {ν : ℝ} (hν : 0 < ν) :
    IsLerayHopfWeakSolution ν singleModeInit (singleModeSolution ν) := by
  let lam : ℝ := ν * (2 * Real.pi) ^ 2
  have hsingle_cont : Continuous (singleModeSolution ν) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul continuous_const
  refine
    { isReal := fun t _ => isRealVec_smul_real _ isRealVec_singleModeInit
      isDivFree := fun t _ => isDivFree_smul_real _ isDivFree_singleModeInit
      init_eq := by simp [singleModeSolution]
      weak_continuousOn := fun w =>
        (Complex.continuous_re.comp (hsingle_cont.inner continuous_const)).continuousOn
      integrable_gradNormSq := fun t _ =>
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).continuousOn.integrableOn_Icc.congr_fun
          (fun s _ => (gradNormSq_singleModeSolution ν s).symm) measurableSet_Icc
      ae_hasFiniteGradNorm := fun t _ => ae_of_all _ fun s =>
        summable_of_ne_finset_zero (s := ({k1Mode, -k1Mode} : Finset (Fin 3 → ℤ))) fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [singleModeSolution, coeff_smul_real, coeff_singleModeInit,
            hk.1, hk.2]
      energy_ineq := fun t ht => (singleModeSolution_energy_eq hν ht).le
      ae_energy_ineq := ae_of_all _ fun s t _hst => (singleModeSolution_energy_eq_on hν).le
      weak_eq_boundary := fun {T} hT {φ φ'} hφ_deriv hφ'_cont hφ_adm => ?_ }
  let inc3 : PeriodicSobolevVec 3 3 →L[ℝ] PeriodicSobolevVec 3 0 :=
    (inclusionVec (by norm_num : (0 : ℝ) ≤ 3)).restrictScalars ℝ
  let ψ : ℝ → ℝ := fun t => (⟪singleModeSolution ν t, inc3 (φ t)⟫_ℂ).re
  let f1 : ℝ → ℝ := fun t => (⟪singleModeSolution ν t, inc3 (φ' t)⟫_ℂ).re
  let f2 : ℝ → ℝ := fun t =>
    (⟪singleModeSolution ν t, inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (negLaplacianH3 (φ t))⟫_ℂ).re
  have hconv0 : ∀ t ∈ Icc 0 T,
      convectiveTrilinDiv (singleModeSolution ν t) (singleModeSolution ν t) (φ t) = 0 := by
    intro t ht
    rw [convectiveTrilinDiv_eq_pairing (singleModeSolution ν t) (singleModeSolution ν t) (hφ_adm t ht).2]
    have hleray0 : lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3)
        (singleModeSolution ν t) (singleModeSolution ν t) = 0 :=
      PiLp.ext fun i => PeriodicSobolev.ext_coeff fun k => by
        rw [coeff_lerayConvCLM]
        have hz : ∀ l, divConvectiveCoeff (singleModeSolution ν t) (singleModeSolution ν t) l k = 0 :=
          fun l => by
            unfold divConvectiveCoeff
            refine Finset.sum_eq_zero fun j _ => ?_
            by_cases hj : j = 1
            · subst hj
              by_cases hkj : k 1 = 0
              · simp [torusFreq_apply, hkj]
              · have hzero_m : ∀ m : Fin 3 → ℤ,
                    (singleModeSolution ν t 1).coeff m * (singleModeSolution ν t l).coeff (k - m) = 0 :=
                  fun m => by
                    rw [show (singleModeSolution ν t 1) = Real.exp (-ν * (2 * Real.pi) ^ 2 * t) • singleModeInit 1 from rfl,
                        show (singleModeSolution ν t l) = Real.exp (-ν * (2 * Real.pi) ^ 2 * t) • singleModeInit l from rfl,
                        coeff_smul_real, coeff_smul_real, coeff_singleModeInit, coeff_singleModeInit]
                    by_cases hm : m = k1Mode ∨ m = -k1Mode
                    · by_cases hkm : k - m = k1Mode ∨ k - m = -k1Mode
                      · exfalso
                        have hm1 : m 1 = 0 := by rcases hm with rfl | rfl <;> simp [k1Mode]
                        have hkm1 : (k - m) 1 = 0 := by rcases hkm with h | h <;> rw [h] <;> simp [k1Mode]
                        simp [Pi.sub_apply, hm1] at hkm1
                        exact hkj hkm1
                      · simp [hkm]
                    · simp [hm]
                simp [hzero_m]
            · have hzero_m : ∀ m : Fin 3 → ℤ,
                  (singleModeSolution ν t j).coeff m * (singleModeSolution ν t l).coeff (k - m) = 0 :=
                fun m => by
                  rw [show (singleModeSolution ν t j) = Real.exp (-ν * (2 * Real.pi) ^ 2 * t) • singleModeInit j from rfl,
                      coeff_smul_real, coeff_singleModeInit]
                  simp [hj]
              simp [hzero_m]
        have hvec : (fun l => divConvectiveCoeff (singleModeSolution ν t) (singleModeSolution ν t) l k) = 0 :=
          funext hz
        rw [hvec]
        change leraySymbol k 0 i = (0 : PeriodicSobolev 3 (-3)).coeff k
        rw [PeriodicSobolev.coeff_zero]
        unfold leraySymbol
        split_ifs <;> simp
    rw [hleray0]; simp [sobolevPairing]
  have hlap : ∀ t : ℝ, f2 t = (2 * Real.pi) ^ 2 * ψ t := fun t => by
    dsimp only [f2, ψ, inc3]
    rw [ContinuousLinearMap.coe_restrictScalars']
    have heq : ⟪singleModeSolution ν t, inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (negLaplacianH3 (φ t))⟫_ℂ =
        (((2 * Real.pi) ^ 2 : ℝ) : ℂ) *
          ⟪singleModeSolution ν t, inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (φ t)⟫_ℂ := by
      rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [PeriodicSobolev.inner_eq_tsum, PeriodicSobolev.inner_eq_tsum, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      simp only [Real.rpow_zero, Complex.ofReal_one, one_mul, coeff_inclusionVec,
        coeff_negLaplacianH3]
      have hsc : (singleModeSolution ν t i).coeff k =
          (Real.exp (-ν * (2 * Real.pi) ^ 2 * t) : ℂ) * (singleModeInit i).coeff k := by
        change (Real.exp (-ν * (2 * Real.pi) ^ 2 * t) • singleModeInit i).coeff k = _
        exact coeff_smul_real _ _ _
      rw [hsc, coeff_singleModeInit]
      by_cases h : i = 1 ∧ (k = k1Mode ∨ k = -k1Mode)
      · have htk : ‖torusFreq k‖ ^ 2 = (2 * Real.pi) ^ 2 := by
          rcases h.2 with rfl | rfl
          · exact norm_torusFreq_k1Mode_sq
          · rw [torusFreq_neg, norm_neg, norm_torusFreq_k1Mode_sq]
        rw [ite_eq_left h, htk]; ring
      · rw [ite_eq_right h]; simp
    rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hderiv : ∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (f1 t - ν * f2 t) (Icc 0 T) t := fun t ht => by
    let _inst : InnerProductSpace ℝ (PeriodicSobolevVec 3 0) :=
      InnerProductSpace.rclikeToReal ℂ (PeriodicSobolevVec 3 0)
    have hu_d : HasDerivWithinAt (singleModeSolution ν) (-lam • singleModeSolution ν t) (Icc 0 T) t := by
      have h1 : HasDerivAt (fun τ => Real.exp (-lam * τ) • singleModeInit)
          ((Real.exp (-lam * t) * (-lam * 1)) • singleModeInit) t :=
        ((hasDerivAt_id t).const_mul (-lam)).exp.smul_const singleModeInit
      have hfn : (fun τ => Real.exp (-lam * τ) • singleModeInit) = singleModeSolution ν :=
        funext fun τ => by unfold singleModeSolution; congr 2; dsimp only [lam]; ring
      have h2 : HasDerivAt (singleModeSolution ν) (-lam • singleModeSolution ν t) t := by
        rw [← hfn]
        exact h1.congr_deriv (by dsimp only [singleModeSolution, lam]; rw [smul_smul]; congr 1; ring)
      exact h2.hasDerivWithinAt
    have hφ_d : HasDerivWithinAt (fun s => inc3 (φ s)) (inc3 (φ' t)) (Icc 0 T) t :=
      inc3.hasFDerivAt.comp_hasDerivWithinAt t (hφ_deriv t ht)
    have hraw := HasDerivWithinAt.inner (𝕜 := ℝ) hu_d hφ_d
    have hval : ⟪-lam • singleModeSolution ν t, inc3 (φ t)⟫_ℝ +
        ⟪singleModeSolution ν t, inc3 (φ' t)⟫_ℝ = f1 t - ν * f2 t := by
      rw [hlap t]
      change (⟪-lam • singleModeSolution ν t, inc3 (φ t)⟫_ℂ).re +
          (⟪singleModeSolution ν t, inc3 (φ' t)⟫_ℂ).re = f1 t - ν * ((2 * Real.pi) ^ 2 * ψ t)
      have hs : (⟪-lam • singleModeSolution ν t, inc3 (φ t)⟫_ℂ).re = -lam * ψ t := by
        change ⟪-lam • singleModeSolution ν t, inc3 (φ t)⟫_ℝ = -lam * ⟪singleModeSolution ν t, inc3 (φ t)⟫_ℝ
        exact real_inner_smul_left _ _ _
      rw [hs]; dsimp only [f1, ψ, lam]; ring
    have hraw' : HasDerivWithinAt ψ
        (⟪singleModeSolution ν t, inc3 (φ' t)⟫_ℝ + ⟪-lam • singleModeSolution ν t, inc3 (φ t)⟫_ℝ)
        (Icc 0 T) t := hraw
    exact hraw'.congr_deriv (by rw [add_comm]; exact hval)
  have hφ_cont : ContinuousOn φ (Icc 0 T) := fun t ht => (hφ_deriv t ht).continuousWithinAt
  have hf1_cont : ContinuousOn f1 (Icc 0 T) :=
    Complex.continuous_re.comp_continuousOn
      (hsingle_cont.continuousOn.inner (inc3.continuous.comp_continuousOn hφ'_cont))
  have hf2_cont : ContinuousOn f2 (Icc 0 T) :=
    Complex.continuous_re.comp_continuousOn
      (hsingle_cont.continuousOn.inner
        (((inclusionVec (by norm_num : (0 : ℝ) ≤ 1)).comp negLaplacianH3).continuous.comp_continuousOn hφ_cont))
  have hi1 : IntervalIntegrable f1 volume 0 T := hf1_cont.intervalIntegrable_of_Icc hT
  have hi2 : IntervalIntegrable f2 volume 0 T := hf2_cont.intervalIntegrable_of_Icc hT
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (fun t ht => (hderiv t ht).continuousWithinAt)
    (fun t ht => (hderiv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (hi1.sub (hi2.const_mul ν))
  rw [intervalIntegral.integral_sub hi1 (hi2.const_mul ν), intervalIntegral.integral_const_mul] at hftc
  have hcint : (∫ t in (0 : ℝ)..T,
      convectiveTrilinDiv (singleModeSolution ν t) (singleModeSolution ν t) (φ t)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => by
      rw [uIcc_of_le hT] at ht; exact hconv0 t ht]
    exact intervalIntegral.integral_zero
  rw [hcint]
  have hψ0 : ψ 0 = (⟪singleModeInit, inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (φ 0)⟫_ℂ).re := by
    dsimp only [ψ, singleModeSolution, inc3]
    rw [ContinuousLinearMap.coe_restrictScalars']
    simp
  rw [hψ0] at hftc
  change ψ T - (⟪singleModeInit, inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (φ 0)⟫_ℂ).re -
      (∫ t in (0 : ℝ)..T, f1 t) + ν * (∫ t in (0 : ℝ)..T, f2 t) + 0 = 0
  linarith [hftc]

/-- Two-mode divergence-free real initial datum `2 cos(2π x₁) e₂ + 2 cos(2π x₂) e₃` with
nontrivial nonlinear Leray–convective term `B(u, u) ≠ 0`. -/
noncomputable def crossModeInit : PeriodicSobolevVec 3 0 :=
  singleModeInit + (modeVec 0 2 ![0, 1, 0] + modeVec 0 2 (-(![0, 1, 0] : Fin 3 → ℤ)))

private theorem coeff_crossModeInit (i : Fin 3) (k : Fin 3 → ℤ) :
    (crossModeInit i).coeff k =
      if (i = 1 ∧ (k = k1Mode ∨ k = -k1Mode)) ∨ (i = 2 ∧ (k = k2Mode ∨ k = -k2Mode))
      then 1 else 0 := by
  unfold crossModeInit
  change (singleModeInit i + (modeVec 0 2 k2Mode i + modeVec 0 2 (-k2Mode) i)).coeff k = _
  rw [PeriodicSobolev.coeff_add, PeriodicSobolev.coeff_add, coeff_singleModeInit,
    coeff_modeVec, coeff_modeVec]
  fin_cases i
  · simp
  · by_cases hk : k = k1Mode ∨ k = -k1Mode <;> simp [hk]
  · by_cases h1 : k = k2Mode
    · subst h1; simp [k2Mode_ne_neg]
    · by_cases h2 : k = -k2Mode
      · subst h2; simp [h1]
      · simp [h1, h2]

theorem isRealVec_crossModeInit : IsRealVec crossModeInit := fun i k => by
  rw [coeff_crossModeInit, coeff_crossModeInit]
  have h1 : (-k = k1Mode ∨ -k = -k1Mode) ↔ (k = k1Mode ∨ k = -k1Mode) := by
    constructor <;> rintro (h | h)
    · right; exact neg_eq_iff_eq_neg.mp h
    · left; exact neg_injective h
    · right; rw [h]
    · left; rw [h, neg_neg]
  have h2 : (-k = k2Mode ∨ -k = -k2Mode) ↔ (k = k2Mode ∨ k = -k2Mode) := by
    constructor <;> rintro (h | h)
    · right; exact neg_eq_iff_eq_neg.mp h
    · left; exact neg_injective h
    · right; rw [h]
    · left; rw [h, neg_neg]
  simp only [h1, h2]; split_ifs <;> simp

theorem isDivFree_crossModeInit : IsDivFree crossModeInit := fun k => by
  rw [Fin.sum_univ_three]
  simp only [coeff_crossModeInit]
  by_cases h1 : k = k1Mode ∨ k = -k1Mode
  · have h2 : ¬(k = k2Mode ∨ k = -k2Mode) := by
      rcases h1 with rfl | rfl <;> rintro (h | h) <;>
        (have := congrFun h 0; simp [k1Mode, k2Mode] at this)
    rcases h1 with rfl | rfl <;> simp [torusFreq_apply, k1Mode]
  · by_cases h2 : k = k2Mode ∨ k = -k2Mode
    · have hn1 : k2Mode ≠ k1Mode ∧ k2Mode ≠ -k1Mode :=
        ⟨fun h => by have := congrFun h 0; simp [k1Mode, k2Mode] at this,
         fun h => by have := congrFun h 0; simp [k1Mode, k2Mode] at this⟩
      have hn2 : -k2Mode ≠ k1Mode ∧ -k2Mode ≠ -k1Mode :=
        ⟨fun h => by have := congrFun h 0; simp [k1Mode, k2Mode] at this,
         fun h => by have := congrFun h 0; simp [k1Mode, k2Mode] at this⟩
      rcases h2 with hk | hk
      · rw [hk]
        simp only [Fin.isValue, Fin.reduceEq, false_and, true_and, false_or,
          hn1.1, hn1.2, or_self, ↓reduceIte, mul_zero, zero_add]
        simp [torusFreq_apply, k2Mode]
      · rw [hk]
        simp only [Fin.isValue, Fin.reduceEq, false_and, true_and, false_or,
          hn2.1, hn2.2, or_self, ↓reduceIte, mul_zero, zero_add]
        simp [torusFreq_apply, k2Mode]
    · simp [h1, h2]

/-- The Leray–convective nonlinearity is genuinely nonzero on `crossModeInit`:
at mode `k = (1, 1, 0)`, component `2` equals `2π i ≠ 0`. -/
theorem lerayConvCLM_crossModeInit_ne_zero :
    lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3) crossModeInit crossModeInit ≠ 0 := by
  intro hzero
  let ksum : Fin 3 → ℤ := ![1, 1, 0]
  have hcoeff := congrArg (fun u : PeriodicSobolevVec 3 (-3) => (u 2).coeff ksum) hzero
  rw [coeff_lerayConvCLM] at hcoeff
  have hz0 : ((0 : PeriodicSobolevVec 3 (-3)) 2).coeff ksum = 0 := PeriodicSobolev.coeff_zero ksum
  rw [hz0] at hcoeff
  have hdiv2 : divConvectiveCoeff crossModeInit crossModeInit 2 ksum =
      ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
    unfold divConvectiveCoeff
    rw [Fin.sum_univ_three]
    have ht0 : (∑' m : Fin 3 → ℤ, (crossModeInit 0).coeff m * (crossModeInit 2).coeff (ksum - m)) = 0 := by
      simp [coeff_crossModeInit]
    have ht2 : (∑' m : Fin 3 → ℤ, (crossModeInit 2).coeff m * (crossModeInit 2).coeff (ksum - m)) = 0 := by
      have hz : ∀ m : Fin 3 → ℤ, (crossModeInit 2).coeff m * (crossModeInit 2).coeff (ksum - m) = 0 := fun m => by
        rw [coeff_crossModeInit, coeff_crossModeInit]
        by_cases hm : m = k2Mode ∨ m = -k2Mode
        · have hm0 : m 0 = 0 := by rcases hm with rfl | rfl <;> simp [k2Mode]
          have hne : ¬(ksum - m = k2Mode ∨ ksum - m = -k2Mode) := by
            rintro (h | h) <;> (have := congrFun h 0; simp [ksum, k2Mode, hm0] at this)
          simp [hm, hne]
        · simp [hm]
      simp [hz]
    have ht1 : (∑' m : Fin 3 → ℤ, (crossModeInit 1).coeff m * (crossModeInit 2).coeff (ksum - m)) = 1 := by
      rw [tsum_eq_single k1Mode]
      · have hsub : ksum - k1Mode = k2Mode := by
          funext i; fin_cases i <;> simp [ksum, k1Mode, k2Mode]
        rw [hsub]; simp [coeff_crossModeInit]
      · intro m hm
        rw [coeff_crossModeInit, coeff_crossModeInit]
        by_cases hmk : m = -k1Mode
        · rw [hmk]
          have hne1 : ksum - (-k1Mode) ≠ k2Mode := fun h => by
            have := congrFun h 0; simp [ksum, k1Mode, k2Mode] at this
          have hne2 : ksum - (-k1Mode) ≠ -k2Mode := fun h => by
            have := congrFun h 0; simp [ksum, k1Mode, k2Mode] at this
          simp only [Fin.isValue, Fin.reduceEq, false_and, true_and,
            hne1, hne2, or_self, ↓reduceIte, mul_zero]
        · simp [hm, hmk]
    rw [ht0, ht1, ht2]
    simp [torusFreq_apply, ksum]; ring
  have hleray : leraySymbol ksum (fun l => divConvectiveCoeff crossModeInit crossModeInit l ksum) 2 =
      divConvectiveCoeff crossModeInit crossModeInit 2 ksum := by
    unfold leraySymbol
    have hk : ksum ≠ 0 := by intro h; have := congrFun h 0; simp [ksum] at this
    simp [hk, torusFreq_apply, ksum]
  rw [hleray, hdiv2] at hcoeff
  have hne : ((2 * Real.pi : ℝ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
  exact hne hcoeff

/-- Every Leray–Hopf weak solution with initial datum `crossModeInit` exhibits strictly positive
viscous dissipation on every positive time interval `[0, t]`. -/
theorem crossModeInit_pos_dissipation {ν t : ℝ} (ht : 0 < t)
    {u : ℝ → PeriodicSobolevVec 3 0} (hu : IsLerayHopfWeakSolution ν crossModeInit u) :
    0 < ∫ s in (0 : ℝ)..t, gradNormSq (u s) := by
  by_contra hle
  push Not at hle
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, gradNormSq (u s) :=
    intervalIntegral.integral_nonneg ht.le fun _ _ => gradNormSq_nonneg _
  have heq0 : ∫ s in Icc 0 t, gradNormSq (u s) = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.le]
    exact le_antisymm hle hnn
  have hae0 : ∀ᵐ s ∂(volume.restrict (Icc 0 t)), gradNormSq (u s) = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun s => gradNormSq_nonneg (u s))
      (hu.integrable_gradNormSq t ht.le)).mp heq0
  have hinner0 : ∀ᵐ s ∂(volume.restrict (Icc 0 t)), (⟪u s, crossModeInit⟫_ℂ).re = 0 := by
    filter_upwards [hae0, hu.ae_hasFiniteGradNorm t ht.le] with s hs hfin
    have hcoeff0 : ∀ k ≠ 0, ∀ i : Fin 3, (u s i).coeff k = 0 := fun k hk i => by
      have hterm0 : ‖torusFreq k‖ ^ 2 * ∑ j : Fin 3, ‖(u s j).coeff k‖ ^ 2 = 0 :=
        le_antisymm
          ((hfin.le_tsum k fun _ _ =>
              mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq hs)
          (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have hsum0 : ∑ j : Fin 3, ‖(u s j).coeff k‖ ^ 2 = 0 :=
        (mul_eq_zero.mp hterm0).resolve_left (norm_torusFreq_sq_pos hk).ne'
      have hsq0 : ‖(u s i).coeff k‖ ^ 2 = 0 :=
        le_antisymm
          ((Finset.single_le_sum (f := fun j : Fin 3 => ‖(u s j).coeff k‖ ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq hsum0)
          (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hc : ⟪u s, crossModeInit⟫_ℂ = 0 := by
      rw [PiLp.inner_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [PeriodicSobolev.inner_eq_tsum]
      have hz : ∀ k : Fin 3 → ℤ,
          (((1 + ‖torusFreq k‖ ^ 2) ^ (0 : ℝ) : ℝ) : ℂ) * conj ((u s i).coeff k) * (crossModeInit i).coeff k = 0 := fun k => by
        by_cases hk : k = 0
        · subst hk
          have h1 : (0 : Fin 3 → ℤ) ≠ k1Mode := by intro h; have := congrFun h 0; simp [k1Mode] at this
          have h2 : (0 : Fin 3 → ℤ) ≠ -k1Mode := by intro h; have := congrFun h 0; simp [k1Mode] at this
          have h3 : (0 : Fin 3 → ℤ) ≠ k2Mode := by intro h; have := congrFun h 1; simp [k2Mode] at this
          have h4 : (0 : Fin 3 → ℤ) ≠ -k2Mode := by intro h; have := congrFun h 1; simp [k2Mode] at this
          simp [coeff_crossModeInit, h1, h2, h3, h4]
        · simp [hcoeff0 k hk i]
      rw [tsum_congr hz, tsum_zero]
    rw [hc, Complex.zero_re]
  have hpos0 : 0 < (⟪u 0, crossModeInit⟫_ℂ).re := by
    rw [hu.init_eq, inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
    have hne : crossModeInit ≠ 0 := by
      intro hz
      have := congrArg (fun v : PeriodicSobolevVec 3 0 => (v 1).coeff k1Mode) hz
      rw [coeff_crossModeInit, show ((0 : PeriodicSobolevVec 3 0) 1).coeff k1Mode = 0 from PeriodicSobolev.coeff_zero k1Mode] at this
      simp at this
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hcont0 := (hu.weak_continuousOn crossModeInit).continuousWithinAt (show (0 : ℝ) ∈ Ici 0 from le_rfl)
  have hmem := hcont0.eventually (Ioi_mem_nhds hpos0)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hmem
  obtain ⟨δ, hδ, hδ_pos⟩ := hmem
  let η : ℝ := min t (δ / 2)
  have hη : 0 < η := lt_min ht (by linarith)
  have hsub : Icc 0 η ⊆ Icc 0 t := Icc_subset_Icc_right (min_le_left _ _)
  have hae_η : ∀ᵐ s ∂(volume.restrict (Icc 0 η)), (⟪u s, crossModeInit⟫_ℂ).re = 0 :=
    ae_restrict_of_ae_restrict_of_subset hsub hinner0
  have hae_p : ∀ᵐ s ∂(volume.restrict (Icc 0 η)), 0 < (⟪u s, crossModeInit⟫_ℂ).re :=
    (ae_restrict_mem measurableSet_Icc).mono fun s hs => by
      refine hδ_pos ⟨?_, show s ∈ Ici 0 from hs.1⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt (by linarith [min_le_right t (δ / 2)])
  have hfalse : ∀ᵐ _s ∂(volume.restrict (Icc 0 η)), False := by
    filter_upwards [hae_η, hae_p] with s h0 hp
    linarith
  have hvol : (volume.restrict (Icc 0 η)) univ ≠ 0 := by
    simp [Real.volume_Icc, hη]
  have h0 := ae_iff.mp hfalse
  simp only [not_false_eq_true, Set.ofPred_true] at h0
  exact hvol h0

end TruthMines.Core.Analysis.FluidKinetic.NavierStokes
