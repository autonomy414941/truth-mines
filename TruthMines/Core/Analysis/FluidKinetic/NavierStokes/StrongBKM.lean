module

public import TruthMines.Core.Analysis.FluidKinetic.NavierStokes.Commutator
public import TruthMines.Core.Analysis.FluidKinetic.NavierStokes.LerayHopf

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 3D Periodic Navier–Stokes: Local Strong Well-Posedness, Continuation, and the BKM Criterion

This module proves unconditional local strong well-posedness, weak–strong uniqueness,
exact energy equality, maximal-interval continuation / blow-up characterization, and the
**Beale–Kato–Majda (BKM) blow-up / continuation criterion** for the 3D unforced incompressible
Navier–Stokes equations on `𝕋³ = (ℝ/ℤ)³` in `H^m(𝕋³)³` for every integer `m ≥ 3` and
every viscosity `ν > 0`.

Main results:
* `heatSemigroup` and `heatSemigroupSmoothHm`: the periodic Stokes/heat semigroup
  `e^{ν t Δ}` with sharp parabolic smoothing `‖e^{ν t Δ} w‖_{H^m} ≤ (1 + (ν t)^{-1/2}) ‖w‖_{H^{m-1}}`.
* `IsStrongSolution`, `IsStrongSolutionOnIco`, `IsGlobalStrongSolution`: mild (Duhamel) strong
  solutions in `C([0, T]; H^m(𝕋³)³)` (real-valued, divergence-free).
* `IsStrongSolution.energy_eq` and `IsGlobalStrongSolution.isLerayHopfWeakSolution`: exact `L²`
  energy equality and direct bridge to `IsLerayHopfWeakSolution`.
* `weak_strong_uniqueness` and `IsStrongSolution.unique`: weak–strong uniqueness against any
  Leray–Hopf weak solution with the same initial datum, and uniqueness of strong solutions.
* `exists_strong_solution_with_gronwall` and `exists_strong_solution`: unconditional local
  existence on `[0, strongLifespan m ‖u₀‖]` (lifespan independent of `ν > 0`) with the
  higher-order `H^m` Grönwall bound controlled by `∫₀ᵗ ‖∇ u(s)‖_{L^∞} ds`.
* `IsStrongSolution.hm_gronwall`: the `H^m` Grönwall inequality for *every* strong solution.
* `exists_extension_of_bounded`, `maximalStrongTime`, and `exists_maximal_strong_solution`:
  continuation from bounded `‖u(t)‖_{H^m}` and maximal interval `[0, T*)` with
  `Tendsto (fun t => ‖u t‖) (𝓝[<] T*.toReal) atTop` whenever `T* < ⊤`.
* `bkm_bound_of_integrable_vorticity`, `bkm_continuation`, and `bkm_blowup`:
  the **Beale–Kato–Majda criterion** (1984): if `∫₀^{T*} ‖curl u(t)‖_{L^∞} dt < ∞`, then
  `sup_{t ∈ [0, T*)} ‖u(t)‖_{H^m} < ∞` and `u` extends strongly beyond `T*`; contrapositively,
  finite-time blow-up at `T* < ⊤` implies `¬ IntegrableOn` and `∫⁻ = ⊤`.
* `isGlobalStrongSolution_singleMode` and `exists_strong_solution_crossMode`: non-vacuous
  concrete instantiations lifting `singleModeInit` and `crossModeInit` to `H^m(𝕋³)³`.

References:
* J. T. Beale, T. Kato, and A. Majda, *Remarks on the breakdown of smooth solutions for the 3-D
  Euler equations*, Comm. Math. Phys. 94 (1984), 61–66.
* R. Temam, *Navier–Stokes Equations: Theory and Numerical Analysis*, Ch. III §3.
* J. C. Robinson, J. L. Rodrigo, and W. Sadowski, *The Three-Dimensional Navier–Stokes Equations:
  Classical Theory*, Ch. 6 & Ch. 13.
-/

@[expose] public section

namespace TruthMines.Core.Analysis.FluidKinetic.NavierStokes

noncomputable section

open Filter Topology Set MeasureTheory intervalIntegral
open scoped ComplexConjugate InnerProductSpace ENNReal TruthMines.Core.Geometry.EuclideanPeriodization

/-! ## Periodic Heat Semigroup and Parabolic Smoothing -/

/-- Spectral heat kernel multiplier `exp(-ν ‖torusFreq k‖² t)`. -/
def heatKernel (ν t : ℝ) (k : Fin 3 → ℤ) : ℝ :=
  Real.exp (-ν * ‖torusFreq k‖ ^ 2 * t)

theorem heatKernel_pos (ν t : ℝ) (k : Fin 3 → ℤ) : 0 < heatKernel ν t k :=
  Real.exp_pos _

theorem heatKernel_le_one {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (k : Fin 3 → ℤ) :
    heatKernel ν t k ≤ 1 := by
  unfold heatKernel
  have h0 : 0 ≤ ν * ‖torusFreq k‖ ^ 2 * t := by positivity
  exact Real.exp_le_one_iff.mpr (by linarith)

theorem heatKernel_zero (ν : ℝ) (k : Fin 3 → ℤ) : heatKernel ν 0 k = 1 := by
  simp [heatKernel]

theorem heatKernel_add (ν t₁ t₂ : ℝ) (k : Fin 3 → ℤ) :
    heatKernel ν (t₁ + t₂) k = heatKernel ν t₁ k * heatKernel ν t₂ k := by
  unfold heatKernel; rw [← Real.exp_add]; congr 1; ring

theorem heatKernel_neg_mode (ν t : ℝ) (k : Fin 3 → ℤ) :
    heatKernel ν t (-k) = heatKernel ν t k := by
  simp [heatKernel, torusFreq_neg, norm_neg]

/-- Heat semigroup `e^{ν t Δ} : H^s(𝕋³)³ →L[ℂ] H^s(𝕋³)³` for `ν, t ≥ 0` (identity outside). -/
def heatSemigroup (ν t s : ℝ) :
    PeriodicSobolevVec 3 s →L[ℂ] PeriodicSobolevVec 3 s :=
  if h : 0 ≤ ν ∧ 0 ≤ t then
    LinearMap.mkContinuous
      { toFun := fun u => WithLp.toLp 2 fun i : Fin 3 =>
          PeriodicSobolev.ofCoeff s (fun k => (heatKernel ν t k : ℂ) * (u i).coeff k)
            ((PeriodicSobolev.memℓp_weighted_iff s _).mpr <|
              Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (heatKernel_pos ν t k).le, mul_pow]
                have hk1 : heatKernel ν t k ^ 2 ≤ 1 := by
                  nlinarith [heatKernel_pos ν t k, heatKernel_le_one h.1 h.2 k]
                exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hk1) (Real.rpow_nonneg (one_add_norm_torusFreq_sq_pos k).le s))
              (u i).summable_norm_sq)
        map_add' := fun u v => PiLp.ext fun i => PeriodicSobolev.ext_coeff fun k => by
          simp [PeriodicSobolev.coeff_ofCoeff, PeriodicSobolev.coeff_add, mul_add]
        map_smul' := fun c u => PiLp.ext fun i => PeriodicSobolev.ext_coeff fun k => by
          simp [PeriodicSobolev.coeff_ofCoeff, PeriodicSobolev.coeff_smul]; ring }
      1
      (fun u => by
        rw [one_mul]
        have hsq : ‖WithLp.toLp 2 (fun i : Fin 3 =>
            PeriodicSobolev.ofCoeff s (fun k => (heatKernel ν t k : ℂ) * (u i).coeff k)
              ((PeriodicSobolev.memℓp_weighted_iff s _).mpr <|
                Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => by
                  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (heatKernel_pos ν t k).le, mul_pow]
                  have hk1 : heatKernel ν t k ^ 2 ≤ 1 := by
                    nlinarith [heatKernel_pos ν t k, heatKernel_le_one h.1 h.2 k]
                  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hk1) (Real.rpow_nonneg (one_add_norm_torusFreq_sq_pos k).le s))
                (u i).summable_norm_sq))‖ ^ 2 ≤ ‖u‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [PeriodicSobolev.norm_sq_eq_tsum, PeriodicSobolev.norm_sq_eq_tsum]
          refine Summable.tsum_le_tsum (fun k => ?_) ?_ (u i).summable_norm_sq
          · simp only [PeriodicSobolev.coeff_ofCoeff, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (heatKernel_pos ν t k).le, mul_pow]
            have hk1 : heatKernel ν t k ^ 2 ≤ 1 := by
              nlinarith [heatKernel_pos ν t k, heatKernel_le_one h.1 h.2 k]
            exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hk1) (Real.rpow_nonneg (one_add_norm_torusFreq_sq_pos k).le s)
          · exact Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => by
              simp only [PeriodicSobolev.coeff_ofCoeff, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (heatKernel_pos ν t k).le, mul_pow]
              have hk1 : heatKernel ν t k ^ 2 ≤ 1 := by
                nlinarith [heatKernel_pos ν t k, heatKernel_le_one h.1 h.2 k]
              exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hk1) (Real.rpow_nonneg (one_add_norm_torusFreq_sq_pos k).le s))
              (u i).summable_norm_sq
        exact le_of_sq_le_sq hsq (norm_nonneg u))
  else ContinuousLinearMap.id ℂ _

theorem coeff_heatSemigroup {ν t s : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t)
    (u : PeriodicSobolevVec 3 s) (i : Fin 3) (k : Fin 3 → ℤ) :
    (heatSemigroup ν t s u i).coeff k = (heatKernel ν t k : ℂ) * (u i).coeff k := by
  unfold heatSemigroup
  rw [dite_eq_left ⟨hν, ht⟩]
  simp [PeriodicSobolev.coeff_ofCoeff]

theorem norm_heatSemigroup_le {ν t s : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t)
    (u : PeriodicSobolevVec 3 s) :
    ‖heatSemigroup ν t s u‖ ≤ ‖u‖ := by
  have hsq : ‖heatSemigroup ν t s u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [PeriodicSobolev.norm_sq_eq_tsum, PeriodicSobolev.norm_sq_eq_tsum]
    refine Summable.tsum_le_tsum (fun k => ?_) (heatSemigroup ν t s u i).summable_norm_sq
      (u i).summable_norm_sq
    rw [coeff_heatSemigroup hν ht, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (heatKernel_pos ν t k).le, mul_pow]
    have hk1 : heatKernel ν t k ^ 2 ≤ 1 := by
      nlinarith [heatKernel_pos ν t k, heatKernel_le_one hν ht k]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hk1) (Real.rpow_nonneg (one_add_norm_torusFreq_sq_pos k).le s)
  exact le_of_sq_le_sq hsq (norm_nonneg u)

theorem heatSemigroup_zero {ν s : ℝ} (hν : 0 ≤ ν) (u : PeriodicSobolevVec 3 s) :
    heatSemigroup ν 0 s u = u :=
  PiLp.ext fun i => PeriodicSobolev.ext_coeff fun k => by
    rw [coeff_heatSemigroup hν le_rfl, heatKernel_zero, Complex.ofReal_one, one_mul]

theorem heatSemigroup_add {ν t₁ t₂ s : ℝ} (hν : 0 ≤ ν) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (u : PeriodicSobolevVec 3 s) :
    heatSemigroup ν (t₁ + t₂) s u = heatSemigroup ν t₁ s (heatSemigroup ν t₂ s u) :=
  PiLp.ext fun i => PeriodicSobolev.ext_coeff fun k => by
    rw [coeff_heatSemigroup hν (add_nonneg ht₁ ht₂), coeff_heatSemigroup hν ht₁,
        coeff_heatSemigroup hν ht₂, heatKernel_add, Complex.ofReal_mul, mul_assoc]

theorem isRealVec_heatSemigroup {ν t s : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t)
    {u : PeriodicSobolevVec 3 s} (hu : IsRealVec u) :
    IsRealVec (heatSemigroup ν t s u) := fun i k => by
  rw [coeff_heatSemigroup hν ht, coeff_heatSemigroup hν ht, map_mul, Complex.conj_ofReal,
      heatKernel_neg_mode, hu i k]

theorem isDivFree_heatSemigroup {ν t s : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t)
    {u : PeriodicSobolevVec 3 s} (hu : IsDivFree u) :
    IsDivFree (heatSemigroup ν t s u) := fun k => by
  have heq : ∑ i : Fin 3, (torusFreq k i : ℂ) * (heatSemigroup ν t s u i).coeff k =
      (heatKernel ν t k : ℂ) * ∑ i : Fin 3, (torusFreq k i : ℂ) * (u i).coeff k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_heatSemigroup hν ht]; ring
  rw [heq, hu k, mul_zero]

theorem inclusionVec_heatSemigroup {ν t s r : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (hrs : r ≤ s)
    (u : PeriodicSobolevVec 3 s) :
    inclusionVec hrs (heatSemigroup ν t s u) = heatSemigroup ν t r (inclusionVec hrs u) :=
  PiLp.ext fun i => PeriodicSobolev.ext_coeff fun k => by
    simp [coeff_heatSemigroup hν ht]

/-- Elementary parabolic smoothing bound:
`(1 + ‖ξ‖²) * exp(-2 ν ‖ξ‖² t) ≤ (1 + (ν t)^{-1/2})²` for `ν, t > 0`. -/
private theorem heatKernel_smooth_factor {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (k : Fin 3 → ℤ) :
    (1 + ‖torusFreq k‖ ^ 2) * heatKernel ν t k ^ 2 ≤ (1 + (ν * t) ^ (-(1 / 2 : ℝ))) ^ 2 := by
  have hνt : 0 < ν * t := mul_pos hν ht
  set x : ℝ := ν * ‖torusFreq k‖ ^ 2 * t
  have hx : 0 ≤ x := by positivity
  have hsq_e : heatKernel ν t k ^ 2 = Real.exp (-(2 * x)) := by
    unfold heatKernel; rw [← Real.exp_nat_mul]; congr 1; dsimp only [x]; ring
  have h1 : Real.exp (-(2 * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : x * Real.exp (-(2 * x)) ≤ 1 := by
    have hexp : x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
    calc x * Real.exp (-(2 * x))
        ≤ Real.exp (2 * x) * Real.exp (-(2 * x)) :=
          mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have h3 : ‖torusFreq k‖ ^ 2 * Real.exp (-(2 * x)) ≤ (ν * t)⁻¹ := by
    have hx_eq : ‖torusFreq k‖ ^ 2 = x * (ν * t)⁻¹ := by
      dsimp only [x]; field_simp [hν.ne', ht.ne']
    rw [hx_eq, mul_assoc, mul_comm (ν * t)⁻¹, ← mul_assoc]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hνt.le) h2
  have hinv : (ν * t)⁻¹ = ((ν * t) ^ (-(1 / 2 : ℝ))) ^ 2 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hνt.le]; norm_num [Real.rpow_neg_one]
  rw [hsq_e]
  have hnn : 0 ≤ (ν * t) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hνt.le _
  nlinarith [h1, h3, hinv, hnn]

/-- Smoothing heat semigroup `e^{ν t Δ} : H^{m-1}(𝕋³)³ →L[ℂ] H^m(𝕋³)³` for `ν, t > 0`
(zero outside). -/
def heatSemigroupSmoothHm (ν t : ℝ) (m : ℕ) :
    PeriodicSobolevVec 3 ((m : ℝ) - 1) →L[ℂ] PeriodicSobolevVec 3 m :=
  if h : 0 < ν ∧ 0 < t then
    let C : ℝ := 1 + (ν * t) ^ (-(1 / 2 : ℝ))
    have hC_nn : 0 ≤ C := add_nonneg zero_le_one (Real.rpow_nonneg (mul_pos h.1 h.2).le _)
    have hmem : ∀ (u : PeriodicSobolevVec 3 ((m : ℝ) - 1)) (i : Fin 3),
        Memℓp (fun k : Fin 3 → ℤ =>
          (sobolevWeight (m : ℝ) k : ℂ) * ((heatKernel ν t k : ℂ) * (u i).coeff k)) 2 :=
      fun u i => (PeriodicSobolev.memℓp_weighted_iff (m : ℝ) _).mpr <|
        Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (heatKernel_pos ν t k).le, mul_pow]
          have hpow : (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) =
              (1 + ‖torusFreq k‖ ^ 2) ^ ((m : ℝ) - 1) * (1 + ‖torusFreq k‖ ^ 2) := by
            rw [← Real.rpow_add_one (one_add_norm_torusFreq_sq_pos k).ne', sub_add_cancel]
          rw [hpow, show (1 + ‖torusFreq k‖ ^ 2) ^ ((m : ℝ) - 1) * (1 + ‖torusFreq k‖ ^ 2) *
                (heatKernel ν t k ^ 2 * ‖(u i).coeff k‖ ^ 2) =
              ((1 + ‖torusFreq k‖ ^ 2) * heatKernel ν t k ^ 2) *
                ((1 + ‖torusFreq k‖ ^ 2) ^ ((m : ℝ) - 1) * ‖(u i).coeff k‖ ^ 2) by ring]
          exact mul_le_mul_of_nonneg_right (heatKernel_smooth_factor h.1 h.2 k) (by positivity))
          ((u i).summable_norm_sq.mul_left (C ^ 2))
    LinearMap.mkContinuous
      { toFun := fun u => WithLp.toLp 2 fun i : Fin 3 =>
          PeriodicSobolev.ofCoeff (m : ℝ) (fun k => (heatKernel ν t k : ℂ) * (u i).coeff k) (hmem u i)
        map_add' := fun u v => PiLp.ext fun i => PeriodicSobolev.ext_coeff fun k => by
          simp [PeriodicSobolev.coeff_ofCoeff, PeriodicSobolev.coeff_add, mul_add]
        map_smul' := fun c u => PiLp.ext fun i => PeriodicSobolev.ext_coeff fun k => by
          simp [PeriodicSobolev.coeff_ofCoeff, PeriodicSobolev.coeff_smul]; ring }
      C
      (fun u => by
        have hsq : ‖WithLp.toLp 2 (fun i : Fin 3 =>
            PeriodicSobolev.ofCoeff (m : ℝ) (fun k => (heatKernel ν t k : ℂ) * (u i).coeff k)
              (hmem u i))‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [PeriodicSobolev.norm_sq_eq_tsum, PeriodicSobolev.norm_sq_eq_tsum, ← tsum_mul_left]
          refine Summable.tsum_le_tsum (fun k => ?_) ?_ ((u i).summable_norm_sq.mul_left (C ^ 2))
          · simp only [PeriodicSobolev.coeff_ofCoeff, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (heatKernel_pos ν t k).le, mul_pow]
            have hpow : (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) =
                (1 + ‖torusFreq k‖ ^ 2) ^ ((m : ℝ) - 1) * (1 + ‖torusFreq k‖ ^ 2) := by
              rw [← Real.rpow_add_one (one_add_norm_torusFreq_sq_pos k).ne', sub_add_cancel]
            rw [hpow, show (1 + ‖torusFreq k‖ ^ 2) ^ ((m : ℝ) - 1) * (1 + ‖torusFreq k‖ ^ 2) *
                  (heatKernel ν t k ^ 2 * ‖(u i).coeff k‖ ^ 2) =
                ((1 + ‖torusFreq k‖ ^ 2) * heatKernel ν t k ^ 2) *
                  ((1 + ‖torusFreq k‖ ^ 2) ^ ((m : ℝ) - 1) * ‖(u i).coeff k‖ ^ 2) by ring]
            exact mul_le_mul_of_nonneg_right (heatKernel_smooth_factor h.1 h.2 k) (by positivity)
          · simpa only [PeriodicSobolev.coeff_ofCoeff] using (PeriodicSobolev.memℓp_weighted_iff (m : ℝ) _).mp (hmem u i)
        exact le_of_sq_le_sq hsq (mul_nonneg hC_nn (norm_nonneg u)))
  else 0

theorem coeff_heatSemigroupSmoothHm {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (m : ℕ)
    (w : PeriodicSobolevVec 3 ((m : ℝ) - 1)) (i : Fin 3) (k : Fin 3 → ℤ) :
    (heatSemigroupSmoothHm ν t m w i).coeff k = (heatKernel ν t k : ℂ) * (w i).coeff k := by
  unfold heatSemigroupSmoothHm
  rw [dite_eq_left ⟨hν, ht⟩]
  simp [PeriodicSobolev.coeff_ofCoeff]

theorem norm_heatSemigroupSmoothHm_le {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (m : ℕ)
    (w : PeriodicSobolevVec 3 ((m : ℝ) - 1)) :
    ‖heatSemigroupSmoothHm ν t m w‖ ≤ (1 + (ν * t) ^ (-(1 / 2 : ℝ))) * ‖w‖ := by
  set C : ℝ := 1 + (ν * t) ^ (-(1 / 2 : ℝ))
  have hsq : ‖heatSemigroupSmoothHm ν t m w‖ ^ 2 ≤ (C * ‖w‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [PeriodicSobolev.norm_sq_eq_tsum, PeriodicSobolev.norm_sq_eq_tsum, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k => ?_)
      (heatSemigroupSmoothHm ν t m w i).summable_norm_sq
      ((w i).summable_norm_sq.mul_left (C ^ 2))
    rw [coeff_heatSemigroupSmoothHm hν ht, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (heatKernel_pos ν t k).le, mul_pow]
    have hpow : (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) =
        (1 + ‖torusFreq k‖ ^ 2) ^ ((m : ℝ) - 1) * (1 + ‖torusFreq k‖ ^ 2) := by
      rw [← Real.rpow_add_one (one_add_norm_torusFreq_sq_pos k).ne', sub_add_cancel]
    rw [hpow, show (1 + ‖torusFreq k‖ ^ 2) ^ ((m : ℝ) - 1) * (1 + ‖torusFreq k‖ ^ 2) *
          (heatKernel ν t k ^ 2 * ‖(w i).coeff k‖ ^ 2) =
        ((1 + ‖torusFreq k‖ ^ 2) * heatKernel ν t k ^ 2) *
          ((1 + ‖torusFreq k‖ ^ 2) ^ ((m : ℝ) - 1) * ‖(w i).coeff k‖ ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right (heatKernel_smooth_factor hν ht k) (by positivity)
  exact le_of_sq_le_sq hsq (by positivity)

theorem heatSemigroup_comp_smoothHm {ν t₁ t₂ : ℝ} (hν : 0 < ν) (ht₁ : 0 ≤ t₁) (ht₂ : 0 < t₂)
    (m : ℕ) (w : PeriodicSobolevVec 3 ((m : ℝ) - 1)) :
    heatSemigroup ν t₁ m (heatSemigroupSmoothHm ν t₂ m w) =
      heatSemigroupSmoothHm ν (t₁ + t₂) m w :=
  PiLp.ext fun i => PeriodicSobolev.ext_coeff fun k => by
    rw [coeff_heatSemigroup hν.le ht₁, coeff_heatSemigroupSmoothHm hν ht₂,
        coeff_heatSemigroupSmoothHm hν (by linarith), heatKernel_add, Complex.ofReal_mul, mul_assoc]

theorem isRealVec_heatSemigroupSmoothHm {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (m : ℕ)
    {w : PeriodicSobolevVec 3 ((m : ℝ) - 1)} (hw : IsRealVec w) :
    IsRealVec (heatSemigroupSmoothHm ν t m w) := fun i k => by
  rw [coeff_heatSemigroupSmoothHm hν ht, coeff_heatSemigroupSmoothHm hν ht,
      map_mul, Complex.conj_ofReal, heatKernel_neg_mode, hw i k]

theorem isDivFree_heatSemigroupSmoothHm {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (m : ℕ)
    {w : PeriodicSobolevVec 3 ((m : ℝ) - 1)} (hw : IsDivFree w) :
    IsDivFree (heatSemigroupSmoothHm ν t m w) := fun k => by
  have heq : ∑ i : Fin 3, (torusFreq k i : ℂ) * (heatSemigroupSmoothHm ν t m w i).coeff k =
      (heatKernel ν t k : ℂ) * ∑ i : Fin 3, (torusFreq k i : ℂ) * (w i).coeff k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_heatSemigroupSmoothHm hν ht]; ring
  rw [heq, hw k, mul_zero]

private theorem tendsto_tsum_dom {ι α : Type*} {l : Filter α}
    {f : α → ι → ℝ} {b : ι → ℝ} (hb : Summable b)
    (hf : ∀ k, Tendsto (fun t => f t k) l (𝓝 0))
    (hbd : ∀ᶠ t in l, ∀ k, ‖f t k‖ ≤ b k) :
    Tendsto (fun t => ∑' k, f t k) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htail : ∃ s : Finset ι, ∑' k : ↑(s : Set ι)ᶜ, b k < ε / 4 := by
    obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp
      (hb.hasSum.eventually (Metric.ball_mem_nhds _ (by linarith : 0 < ε / 4)))
    refine ⟨s, ?_⟩
    have hsp : ∑ k ∈ s, b k + ∑' k : ↑(s : Set ι)ᶜ, b k = ∑' k, b k :=
      hb.sum_add_tsum_compl (s := s)
    have hd := hs s le_rfl
    rw [Real.dist_eq, abs_lt] at hd
    linarith [hsp, hd.1]
  obtain ⟨s, hs⟩ := htail
  have hfin : Tendsto (fun t => ∑ k ∈ s, f t k) l (𝓝 0) := by
    simpa using tendsto_finsetSum s fun k _ => hf k
  filter_upwards [hbd, (Metric.tendsto_nhds.mp hfin) (ε / 2) (by linarith)] with t ht hft
  rw [Real.dist_eq, sub_zero] at hft ⊢
  have hft_sum : Summable (fun k => f t k) := hb.of_norm_bounded ht
  rw [← hft_sum.sum_add_tsum_compl (s := s)]
  have hcomp_s : Summable (fun k : ↑(s : Set ι)ᶜ => b k) := hb.subtype _
  have hft_c : Summable (fun k : ↑(s : Set ι)ᶜ => f t k) := hcomp_s.of_norm_bounded (fun k => ht k)
  have htail_bd : |∑' k : ↑(s : Set ι)ᶜ, f t k| < ε / 2 := by
    calc |∑' k : ↑(s : Set ι)ᶜ, f t k|
        = ‖∑' k : ↑(s : Set ι)ᶜ, f t k‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ↑(s : Set ι)ᶜ, ‖f t k‖ := norm_tsum_le_tsum_norm hft_c.norm
      _ ≤ ∑' k : ↑(s : Set ι)ᶜ, b k := hft_c.norm.tsum_le_tsum (fun k => ht k) hcomp_s
      _ < ε / 4 := hs
      _ < ε / 2 := by linarith
  exact (abs_add_le _ _).trans_lt (by linarith [hft, htail_bd])

/-- Strong continuity of `t ↦ heatSemigroup ν t s u` on `[0, ∞)` in `H^s(𝕋³)³`. -/
theorem continuousOn_heatSemigroup_apply {ν s : ℝ} (hν : 0 ≤ ν)
    (u : PeriodicSobolevVec 3 s) :
    ContinuousOn (fun t => heatSemigroup ν t s u) (Ici 0) := by
  intro t₀ ht₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun t => ‖heatSemigroup ν t s u - heatSemigroup ν t₀ s u‖ ^ 2)
      (𝓝[Ici 0] t₀) (𝓝 0) := by
    have heq : ∀ᶠ t in 𝓝[Ici 0] t₀,
        ‖heatSemigroup ν t s u - heatSemigroup ν t₀ s u‖ ^ 2 =
          ∑ i : Fin 3, ∑' k : Fin 3 → ℤ,
            (1 + ‖torusFreq k‖ ^ 2) ^ s * (heatKernel ν t k - heatKernel ν t₀ k) ^ 2 *
              ‖(u i).coeff k‖ ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [PeriodicSobolev.norm_sq_eq_tsum]
      refine tsum_congr fun k => ?_
      rw [PiLp.sub_apply, PeriodicSobolev.coeff_sub, coeff_heatSemigroup hν ht, coeff_heatSemigroup hν ht₀,
          ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          mul_pow, sq_abs, mul_assoc]
    refine Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
    have hcoord : ∀ i : Fin 3,
        Tendsto (fun t => ∑' k : Fin 3 → ℤ,
          (1 + ‖torusFreq k‖ ^ 2) ^ s * (heatKernel ν t k - heatKernel ν t₀ k) ^ 2 *
            ‖(u i).coeff k‖ ^ 2) (𝓝[Ici 0] t₀) (𝓝 0) := fun i => by
      have h := tendsto_tsum_dom
        (f := fun t k => (1 + ‖torusFreq k‖ ^ 2) ^ s * (heatKernel ν t k - heatKernel ν t₀ k) ^ 2 *
          ‖(u i).coeff k‖ ^ 2)
        (b := fun k => 4 * ((1 + ‖torusFreq k‖ ^ 2) ^ s * ‖(u i).coeff k‖ ^ 2))
        ((u i).summable_norm_sq.mul_left 4)
        (fun k => by
          have hc : Continuous fun t : ℝ =>
              (1 + ‖torusFreq k‖ ^ 2) ^ s * (heatKernel ν t k - heatKernel ν t₀ k) ^ 2 *
                ‖(u i).coeff k‖ ^ 2 := by
            unfold heatKernel; fun_prop
          have hlim := (hc.continuousAt (x := t₀)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ici 0))
          simpa only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            mul_zero, zero_mul] using hlim)
        (by
          filter_upwards [self_mem_nhdsWithin] with t ht k
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg
            (Real.rpow_nonneg (one_add_norm_torusFreq_sq_pos k).le s) (sq_nonneg _)) (sq_nonneg _))]
          have hd : |heatKernel ν t k - heatKernel ν t₀ k| ≤ 2 := by
            calc |heatKernel ν t k - heatKernel ν t₀ k|
                ≤ |heatKernel ν t k| + |heatKernel ν t₀ k| := abs_sub _ _
              _ ≤ 1 + 1 := add_le_add
                  (by rw [abs_of_pos (heatKernel_pos _ _ _)]; exact heatKernel_le_one hν ht k)
                  (by rw [abs_of_pos (heatKernel_pos _ _ _)]; exact heatKernel_le_one hν ht₀ k)
              _ = 2 := by norm_num
          have hsqd : (heatKernel ν t k - heatKernel ν t₀ k) ^ 2 ≤ 4 := by
            have h2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
            rw [sq_abs] at h2; norm_num at h2; exact h2
          calc (1 + ‖torusFreq k‖ ^ 2) ^ s * (heatKernel ν t k - heatKernel ν t₀ k) ^ 2 * ‖(u i).coeff k‖ ^ 2
              = (heatKernel ν t k - heatKernel ν t₀ k) ^ 2 *
                ((1 + ‖torusFreq k‖ ^ 2) ^ s * ‖(u i).coeff k‖ ^ 2) := by ring
            _ ≤ 4 * ((1 + ‖torusFreq k‖ ^ 2) ^ s * ‖(u i).coeff k‖ ^ 2) :=
                mul_le_mul_of_nonneg_right hsqd (mul_nonneg (Real.rpow_nonneg (one_add_norm_torusFreq_sq_pos k).le s) (sq_nonneg _)))
      simpa using h
    simpa using tendsto_finsetSum Finset.univ fun i _ => hcoord i
  have := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using this

/-- Strong continuity of `t ↦ heatSemigroupSmoothHm ν t m w` on `(0, ∞)` in `H^m(𝕋³)³`. -/
theorem continuousOn_heatSemigroupSmoothHm_apply {ν : ℝ} (hν : 0 < ν) (m : ℕ)
    (w : PeriodicSobolevVec 3 ((m : ℝ) - 1)) :
    ContinuousOn (fun t => heatSemigroupSmoothHm ν t m w) (Ioi 0) := by
  intro t₀ ht₀
  have h1 : ∀ t ∈ Ioi (t₀ / 2),
      heatSemigroupSmoothHm ν t m w =
        heatSemigroup ν (t - t₀ / 2) m (heatSemigroupSmoothHm ν (t₀ / 2) m w) := fun t ht => by
    have := heatSemigroup_comp_smoothHm hν (by linarith [mem_Ioi.mp ht] : 0 ≤ t - t₀ / 2)
      (by linarith [mem_Ioi.mp ht₀] : 0 < t₀ / 2) m w
    simpa only [sub_add_cancel] using this.symm
  have hcont : ContinuousOn
      (fun t => heatSemigroup ν (t - t₀ / 2) m (heatSemigroupSmoothHm ν (t₀ / 2) m w))
      (Ioi (t₀ / 2)) :=
    (continuousOn_heatSemigroup_apply hν.le _).comp (continuousOn_id.sub continuousOn_const)
      (fun t ht => by change 0 ≤ t - t₀ / 2; linarith [mem_Ioi.mp ht])
  have hcwa := (hcont.congr h1).continuousWithinAt (show t₀ ∈ Ioi (t₀ / 2) by
    change t₀ / 2 < t₀; linarith [mem_Ioi.mp ht₀])
  exact (hcwa.continuousAt (isOpen_Ioi.mem_nhds (by change t₀ / 2 < t₀; linarith [mem_Ioi.mp ht₀]))).continuousWithinAt

/-- Spectral bound: `‖u‖_{H^{m-1}} ≤ ‖u‖_{H^m}`. -/
private theorem norm_inclusionVec_hmSub1_le (m : ℕ) (u : PeriodicSobolevVec 3 m) :
    ‖inclusionVec (by linarith : (m : ℝ) - 1 ≤ m) u‖ ≤ ‖u‖ :=
  PeriodicSobolevVec_norm_inclusion_le _ u
where
  PeriodicSobolevVec_norm_inclusion_le {s t : ℝ} (hst : t ≤ s) (u : PeriodicSobolevVec 3 s) :
      ‖inclusionVec hst u‖ ≤ ‖u‖ := by
    have hsq : ‖inclusionVec hst u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun i _ => ?_
      have h := PeriodicSobolev.norm_inclusionCLM_le hst (u i)
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    exact le_of_sq_le_sq hsq (norm_nonneg u)

private theorem norm_inclusionVec_le {s t : ℝ} (hst : t ≤ s) (u : PeriodicSobolevVec 3 s) :
    ‖inclusionVec hst u‖ ≤ ‖u‖ := by
  have hsq : ‖inclusionVec hst u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (PeriodicSobolev.norm_inclusionCLM_le hst (u i)) 2
  exact le_of_sq_le_sq hsq (norm_nonneg u)

/-- Helper: `IntervalIntegrable` of `(t - s)^{-1/2}` on `[0, t]` for `t ≥ 0`. -/
private theorem intervalIntegrable_sub_rpow_neg_half {t : ℝ} (_ht : 0 ≤ t) :
    IntervalIntegrable (fun s : ℝ => (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t := by
  have h1 : IntervalIntegrable (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
  simpa [sub_zero, sub_self] using (h1.comp_sub_left t).symm

/-- Exact integral `∫ s in 0..t, (t - s)^{-1/2} = 2 √t` for `t ≥ 0`. -/
private theorem integral_sub_rpow_neg_half {t : ℝ} (_ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt t := by
  rw [intervalIntegral.integral_comp_sub_left (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) t,
      sub_zero, sub_self, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
  rw [show (-(1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) by norm_num, Real.zero_rpow (by norm_num), sub_zero,
      ← Real.sqrt_eq_rpow]
  ring

/-- `IntervalIntegrable` of the Duhamel integrand `s ↦ e^{ν (t - s) Δ} f(s)` in `H^m` whenever
`f : ℝ → H^{m-1}` is bounded and strongly measurable (in particular continuous or limit of cube
truncations). -/
private theorem coeff_modeVec (s : ℝ) (i j : Fin 3) (k m : Fin 3 → ℤ) :
    (modeVec s i k j).coeff m = if j = i ∧ m = k then 1 else 0 := by
  dsimp only [modeVec]
  split_ifs with h1 h2 h3
  · rw [PeriodicSobolev.coeff_mode]; exact ite_eq_left h2.2
  · rw [PeriodicSobolev.coeff_mode]; exact ite_eq_right fun hm => h2 ⟨h1, hm⟩
  · exact absurd h3.1 h1
  · exact PeriodicSobolev.coeff_zero m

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
        have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (one_add_norm_torusFreq_sq_pos k).le (-s))
        rw [← mul_assoc, ← Real.rpow_add (one_add_norm_torusFreq_sq_pos k), neg_add_cancel,
            Real.rpow_zero, one_mul] at hmul
        exact hmul
      exact le_of_sq_le_sq hsq (mul_nonneg (sobolevWeight_pos (-s) k).le (norm_nonneg f)))

@[simp]
private theorem sobolevCoeffCLM_apply (s : ℝ) (k : Fin 3 → ℤ) (f : PeriodicSobolev 3 s) :
    sobolevCoeffCLM s k f = f.coeff k := rfl

private theorem isRealVec_inclusionVec {s t : ℝ} (hst : t ≤ s)
    {u : PeriodicSobolevVec 3 s} (hu : IsRealVec u) :
    IsRealVec (inclusionVec hst u) := fun i k => by
  simpa only [coeff_inclusionVec] using hu i k

private theorem coeff_galerkinConvCLM (N : ℕ) (u v : PeriodicSobolevVec 3 0)
    (i : Fin 3) (k : Fin 3 → ℤ) :
    ((galerkinConvCLM N u v) i).coeff k =
      if k ∈ freqCube 3 N then
        leraySymbol k (fun l => ((lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3) u v) l).coeff k) i
      else 0 := by
  rw [galerkinConvCLM_apply, coeff_galerkinLift]

private theorem isDivFree_of_mem_galerkinSpace {N : ℕ} {u : PeriodicSobolevVec 3 0}
    (hu : u ∈ GalerkinSpace N) : IsDivFree u := by
  rw [← hu.1]; exact isDivFree_galerkinProj N 0 u

private theorem coeff_eq_zero_of_mem_galerkinSpace {N : ℕ} {u : PeriodicSobolevVec 3 0}
    (hu : u ∈ GalerkinSpace N) {k : Fin 3 → ℤ} (hk : k ∉ freqCube 3 N) (i : Fin 3) :
    (u i).coeff k = 0 := by
  rw [← hu.1, coeff_galerkinProj, ite_eq_right hk]

private theorem coeff_lerayProjCLM_eq_self {s : ℝ} {u : PeriodicSobolevVec 3 s}
    (hu : IsDivFree u) (i : Fin 3) (k : Fin 3 → ℤ) :
    leraySymbol k (fun l => (u l).coeff k) i = (u i).coeff k := by
  have h := congrArg (fun x : PeriodicSobolevVec 3 s => (x i).coeff k)
    ((isDivFree_iff_lerayProjCLM_eq_self u).mp hu)
  simpa only [coeff_lerayProjCLM] using h

private theorem isDivFree_lerayProjCLM (s : ℝ) (u : PeriodicSobolevVec 3 s) :
    IsDivFree (lerayProjCLM 3 s u) :=
  (isDivFree_iff_lerayProjCLM_eq_self _).mpr (lerayProjCLM_idem s u)

private abbrev convTriConst : ℝ := 9 * sobolevEmbedConst 3 2

private theorem convTriConst_nonneg : 0 ≤ convTriConst :=
  mul_nonneg (by norm_num) (sobolevEmbedConst_nonneg 3 2)

private theorem continuousOn_integral_hasDerivWithinAt_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : ℝ} (_hT : 0 ≤ T) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => ∫ τ in (0 : ℝ)..s, g τ) (g t) (Icc 0 T) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hg.continuousWithinAt ht) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun s hs hds => ?_⟩
  have hs_mem : s ∈ Icc 0 T := hs.1
  have hne : s - t ≠ 0 := sub_ne_zero.mpr hs.2
  rw [Real.dist_eq] at hds
  have hsplit : (∫ τ in (0 : ℝ)..s, g τ) - (∫ τ in (0 : ℝ)..t, g τ) = ∫ τ in t..s, g τ := by
    have h1 := (hg.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1
    have h2 : IntervalIntegrable g volume t s := by
      rcases le_total t s with hts | hst
      · exact (hg.mono (Icc_subset_Icc ht.1 hs_mem.2)).intervalIntegrable_of_Icc (μ := volume) hts
      · exact ((hg.mono (Icc_subset_Icc hs_mem.1 ht.2)).intervalIntegrable_of_Icc (μ := volume) hst).symm
    have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
    exact (eq_sub_of_add_eq' hadj).symm
  have hconst : ∫ _τ in t..s, g t = (s - t) • g t := by
    rw [intervalIntegral.integral_const]
  have hdiff : ∫ τ in t..s, (g τ - g t) = (∫ τ in t..s, g τ) - (s - t) • g t := by
    have h2 : IntervalIntegrable g volume t s := by
      rcases le_total t s with hts | hst
      · exact (hg.mono (Icc_subset_Icc ht.1 hs_mem.2)).intervalIntegrable_of_Icc (μ := volume) hts
      · exact ((hg.mono (Icc_subset_Icc hs_mem.1 ht.2)).intervalIntegrable_of_Icc (μ := volume) hst).symm
    rw [intervalIntegral.integral_sub h2 intervalIntegrable_const, hconst]
  have hbound : ‖∫ τ in t..s, (g τ - g t)‖ ≤ (ε / 2) * |s - t| := by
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
  rw [dist_eq_norm, slope_def_module, hsplit]
  have hrew : (s - t)⁻¹ • (∫ τ in t..s, g τ) - g t = (s - t)⁻¹ • ∫ τ in t..s, (g τ - g t) := by
    rw [hdiff, smul_sub, inv_smul_smul₀ hne]
  rw [hrew, norm_smul, norm_inv, Real.norm_eq_abs]
  calc |s - t|⁻¹ * ‖∫ τ in t..s, (g τ - g t)‖
      ≤ |s - t|⁻¹ * ((ε / 2) * |s - t|) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ε / 2 := by field_simp [abs_ne_zero.mpr hne]
    _ < ε := half_lt_self hε

private theorem intervalIntegrable_duhamel_of_bound {ν : ℝ} (hν : 0 < ν) {m : ℕ}
    {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) {f : ℝ → PeriodicSobolevVec 3 ((m : ℝ) - 1)} {B : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hf_bd : ∀ s ∈ Icc 0 T, ‖f s‖ ≤ B) :
    IntervalIntegrable (fun s => heatSemigroupSmoothHm ν (t - s) m (f s)) volume 0 t := by
  have hB_nn : 0 ≤ B := (norm_nonneg (f 0)).trans (hf_bd 0 ⟨le_rfl, ht0.trans htT⟩)
  have hmeas_Ioc : AEStronglyMeasurable (fun s => heatSemigroupSmoothHm ν (t - s) m (f s))
      (volume.restrict (Ioc 0 t)) := by
    let g : ℕ → ℝ → PeriodicSobolevVec 3 m := fun R s =>
      freqCutoffVec m m R (heatSemigroupSmoothHm ν (t - s) m (f s))
    have hpt_lim : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)),
        Tendsto (fun R : ℕ => g R s) atTop (𝓝 (heatSemigroupSmoothHm ν (t - s) m (f s))) :=
      ae_of_all _ fun s => tendsto_freqCutoffVec _
    have hgm : ∀ R : ℕ, AEStronglyMeasurable (g R) (volume.restrict (Ioc 0 t)) := fun R => by
      have hae : (fun s => g R s) =ᵐ[volume.restrict (Ioc 0 t)]
          fun s => ∑ i : Fin 3, ∑ k ∈ freqCube 3 R,
            ((heatKernel ν (t - s) k : ℂ) * (f s i).coeff k) • modeVec m i k := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae (show ∀ᵐ s : ℝ, s ≠ t by
            rw [ae_iff]; simp)] with s hs hne
        have hst : s < t := lt_of_le_of_ne hs.2 hne
        apply PiLp.ext; intro j; apply PeriodicSobolev.ext_coeff; intro q
        change (freqCutoffCLM m m R (heatSemigroupSmoothHm ν (t - s) m (f s) j)).coeff q = _
        rw [coeff_freqCutoffCLM, coeff_heatSemigroupSmoothHm hν (sub_pos.mpr hst)]
        have hsum : (∑ i : Fin 3, ∑ k ∈ freqCube 3 R,
            ((heatKernel ν (t - s) k : ℂ) * (f s i).coeff k) • modeVec m i k) j =
            ∑ i : Fin 3, ∑ k ∈ freqCube 3 R,
              ((heatKernel ν (t - s) k : ℂ) * (f s i).coeff k) • (modeVec m i k j) := by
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
      have hc_ker : AEStronglyMeasurable (fun s : ℝ => (heatKernel ν (t - s) k : ℂ))
          (volume.restrict (Ioc 0 t)) :=
        (Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))).aestronglyMeasurable
      have hc_cf : AEStronglyMeasurable (fun s : ℝ => (f s i).coeff k)
          (volume.restrict (Ioc 0 t)) := by
        have hsub : Ioc 0 t ⊆ Icc 0 T := fun s hs => ⟨hs.1.le, hs.2.trans htT⟩
        have hf_m := hf_meas.mono_set hsub
        have hproj : Continuous (fun w : PeriodicSobolevVec 3 ((m : ℝ) - 1) => (w i).coeff k) :=
          (sobolevCoeffCLM ((m : ℝ) - 1) k).continuous.comp
            (PiLp.continuous_apply 2 (fun _ : Fin 3 => PeriodicSobolev 3 ((m : ℝ) - 1)) i)
        exact hproj.comp_aestronglyMeasurable hf_m
      exact (hc_ker.mul hc_cf).smul_const (modeVec m i k)
    exact aestronglyMeasurable_of_tendsto_ae atTop hgm hpt_lim
  have hdom : IntervalIntegrable (fun s : ℝ => B * (1 + ν ^ (-(1 / 2 : ℝ)) * (t - s) ^ (-(1 / 2 : ℝ))))
      volume 0 t :=
    ((intervalIntegrable_const (c := (1 : ℝ))).add
      ((intervalIntegrable_sub_rpow_neg_half ht0).const_mul (ν ^ (-(1 / 2 : ℝ))))).const_mul B
  refine IntervalIntegrable.mono_fun' hdom (by
    rw [uIoc_of_le ht0]; exact hmeas_Ioc) ?_
  rw [uIoc_of_le ht0]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (show ∀ᵐ s : ℝ, s ≠ t by rw [ae_iff]; simp)]
    with s hs hne
  have hst : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
  calc ‖heatSemigroupSmoothHm ν (t - s) m (f s)‖
      ≤ (1 + (ν * (t - s)) ^ (-(1 / 2 : ℝ))) * ‖f s‖ :=
        norm_heatSemigroupSmoothHm_le hν hst m (f s)
    _ ≤ (1 + (ν * (t - s)) ^ (-(1 / 2 : ℝ))) * B :=
        mul_le_mul_of_nonneg_left (hf_bd s ⟨hs.1.le, hs.2.trans htT⟩) (by positivity)
    _ = B * (1 + ν ^ (-(1 / 2 : ℝ)) * (t - s) ^ (-(1 / 2 : ℝ))) := by
        rw [Real.mul_rpow hν.le hst.le]; ring

/-- Helper: Duhamel convolution integral `t ↦ ∫ s in 0..t, e^{ν (t - s) Δ} f(s)` is strongly
continuous on `[0, T]` in `H^m(𝕋³)³` whenever `f : ℝ → H^{m-1}` is bounded and strongly measurable. -/
theorem continuousOn_duhamel_conv {ν : ℝ} (hν : 0 < ν) {m : ℕ}
    {T : ℝ} (hT : 0 ≤ T) {f : ℝ → PeriodicSobolevVec 3 ((m : ℝ) - 1)} {B : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hf_bd : ∀ s ∈ Icc 0 T, ‖f s‖ ≤ B) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, heatSemigroupSmoothHm ν (t - s) m (f s))
      (Icc 0 T) := by
  have hB_nn : 0 ≤ B := (norm_nonneg (f 0)).trans (hf_bd 0 ⟨le_rfl, hT⟩)
  let I : ℝ → PeriodicSobolevVec 3 m := fun t =>
    ∫ s in (0 : ℝ)..t, heatSemigroupSmoothHm ν (t - s) m (f s)
  have hint : ∀ t ∈ Icc 0 T,
      IntervalIntegrable (fun s => heatSemigroupSmoothHm ν (t - s) m (f s)) volume 0 t :=
    fun t ht => intervalIntegrable_duhamel_of_bound hν ht.1 ht.2 hf_meas hf_bd
  have hbound_tail : ∀ a b t : ℝ, 0 ≤ a → a ≤ b → b ≤ t → t ≤ T →
      ‖∫ s in a..b, heatSemigroupSmoothHm ν (t - s) m (f s)‖ ≤
        B * ((b - a) + 2 * ν ^ (-(1 / 2 : ℝ)) * (Real.sqrt (t - a) - Real.sqrt (t - b))) := by
    intro a b t ha hab hbt htT
    have hi_dom : IntervalIntegrable
        (fun s : ℝ => B * (1 + ν ^ (-(1 / 2 : ℝ)) * (t - s) ^ (-(1 / 2 : ℝ)))) volume a b :=
      (((intervalIntegrable_const (c := (1 : ℝ))).add
        (((intervalIntegrable_sub_rpow_neg_half (by linarith : 0 ≤ t)).mono_set
          (by rw [uIcc_of_le hab, uIcc_of_le (by linarith : 0 ≤ t)]
              exact Icc_subset_Icc ha hbt)).const_mul _)).const_mul B)
    calc ‖∫ s in a..b, heatSemigroupSmoothHm ν (t - s) m (f s)‖
        ≤ ∫ s in a..b, B * (1 + ν ^ (-(1 / 2 : ℝ)) * (t - s) ^ (-(1 / 2 : ℝ))) := by
          refine intervalIntegral.norm_integral_le_of_norm_le hab ?_ hi_dom
          filter_upwards [show ∀ᵐ s : ℝ, s ≠ t by rw [ae_iff]; simp]
            with s hne hs
          have hst : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne (hs.2.trans hbt) hne)
          calc ‖heatSemigroupSmoothHm ν (t - s) m (f s)‖
              ≤ (1 + (ν * (t - s)) ^ (-(1 / 2 : ℝ))) * ‖f s‖ :=
                norm_heatSemigroupSmoothHm_le hν hst m (f s)
            _ ≤ (1 + (ν * (t - s)) ^ (-(1 / 2 : ℝ))) * B :=
                mul_le_mul_of_nonneg_left (hf_bd s ⟨ha.trans hs.1.le, hs.2.trans (hbt.trans htT)⟩) (by positivity)
            _ = B * (1 + ν ^ (-(1 / 2 : ℝ)) * (t - s) ^ (-(1 / 2 : ℝ))) := by
                rw [Real.mul_rpow hν.le hst.le]; ring
      _ = B * ((b - a) + 2 * ν ^ (-(1 / 2 : ℝ)) * (Real.sqrt (t - a) - Real.sqrt (t - b))) := by
          rw [intervalIntegral.integral_const_mul,
              intervalIntegral.integral_add intervalIntegrable_const
                (((intervalIntegrable_sub_rpow_neg_half (by linarith : 0 ≤ t)).mono_set
                  (by rw [uIcc_of_le hab, uIcc_of_le (by linarith : 0 ≤ t)]
                      exact Icc_subset_Icc ha hbt)).const_mul _),
              intervalIntegral.integral_const, smul_eq_mul, mul_one,
              intervalIntegral.integral_const_mul,
              intervalIntegral.integral_comp_sub_left (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) t,
              integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
          rw [show (-(1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) by norm_num,
              ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
          ring
  intro t₀ ht₀
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  by_cases hB0 : B = 0
  · refine ⟨1, zero_lt_one, fun t ht _ => ?_⟩
    have h0 : ∀ r ∈ Icc 0 T, I r = 0 := fun r hr => by
      have := hbound_tail 0 r r le_rfl hr.1 le_rfl hr.2
      rw [hB0, zero_mul] at this
      exact norm_eq_zero.mp (le_antisymm this (norm_nonneg _))
    change dist (I t) (I t₀) < ε; rw [h0 t ht, h0 t₀ ht₀, dist_self]; exact hε
  · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
    -- Choose small `δ₀ > 0` cutting off `[t₀ - δ₀, t₀]` and then use semigroup continuity on `[0, t₀ - δ₀]`.
    have hsmall : ∃ δ₀ : ℝ, 0 < δ₀ ∧
        B * (2 * δ₀ + 2 * ν ^ (-(1 / 2 : ℝ)) * Real.sqrt (2 * δ₀)) < ε / 3 := by
      have hlim : Tendsto (fun δ : ℝ =>
          B * (2 * δ + 2 * ν ^ (-(1 / 2 : ℝ)) * Real.sqrt (2 * δ))) (𝓝 0) (𝓝 0) := by
        have hc : Continuous (fun δ : ℝ =>
            B * (2 * δ + 2 * ν ^ (-(1 / 2 : ℝ)) * Real.sqrt (2 * δ))) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
      obtain ⟨r, hr, hball⟩ := Metric.tendsto_nhds_nhds.mp hlim (ε / 3) (by positivity)
      refine ⟨r / 2, half_pos hr, ?_⟩
      have := hball (show dist (r / 2) 0 < r by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith)
      rw [Real.dist_eq, sub_zero] at this
      exact (le_abs_self _).trans_lt this
    obtain ⟨δ₀, hδ₀, hδ₀_bd⟩ := hsmall
    by_cases ht₀_small : t₀ ≤ δ₀
    · refine ⟨δ₀, hδ₀, fun t ht hdt => ?_⟩
      rw [Real.dist_eq] at hdt
      have ht_le : t ≤ 2 * δ₀ := by linarith [(abs_lt.mp hdt).2]
      have hIt : ‖I t‖ < ε / 3 := by
        have h1 := hbound_tail 0 t t le_rfl ht.1 le_rfl ht.2
        simp only [sub_zero, sub_self, Real.sqrt_zero] at h1
        exact h1.trans_lt (lt_of_le_of_lt (by gcongr) hδ₀_bd)
      have hIt₀ : ‖I t₀‖ < ε / 3 := by
        have h1 := hbound_tail 0 t₀ t₀ le_rfl ht₀.1 le_rfl ht₀.2
        simp only [sub_zero, sub_self, Real.sqrt_zero] at h1
        exact h1.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
          (add_le_add (by linarith) (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (by linarith)) (by positivity))) hB_nn) hδ₀_bd)
      rw [dist_eq_norm]
      calc ‖I t - I t₀‖ ≤ ‖I t‖ + ‖I t₀‖ := norm_sub_le _ _
        _ < ε / 3 + ε / 3 := add_lt_add hIt hIt₀
        _ < ε := by linarith
    · push Not at ht₀_small
      set a : ℝ := t₀ - δ₀
      have ha_pos : 0 < a := sub_pos.mpr ht₀_small
      have ha_lt_t₀ : a < t₀ := by linarith
      let v₀ : PeriodicSobolevVec 3 m := ∫ s in (0 : ℝ)..a, heatSemigroupSmoothHm ν (t₀ - s) m (f s)
      let v : PeriodicSobolevVec 3 m :=
        ∫ s in (0 : ℝ)..a, heatSemigroupSmoothHm ν (δ₀ / 2 + (a - s)) m (f s)
      have hsemigroup_t : ∀ t ∈ Icc 0 T, a ≤ t →
          (∫ s in (0 : ℝ)..a, heatSemigroupSmoothHm ν (t - s) m (f s)) =
            heatSemigroup ν (t - a - δ₀ / 2) m v → True := fun _ _ _ _ => trivial
      have hcont_head : ContinuousAt
          (fun t : ℝ => heatSemigroup ν (t - a - δ₀ / 2) m v) t₀ := by
        have hpos : t₀ ∈ Ioi (a + δ₀ / 2) := by
          change a + δ₀ / 2 < t₀; dsimp only [a]; linarith
        exact ((continuousOn_heatSemigroup_apply hν.le v).comp
          ((continuousOn_id.sub continuousOn_const).sub continuousOn_const)
          (fun t ht => by
            change 0 ≤ t - a - δ₀ / 2
            linarith [mem_Ioi.mp ht])).continuousAt
          (isOpen_Ioi.mem_nhds hpos)
      obtain ⟨δ₁, hδ₁, hhead⟩ := Metric.continuousAt_iff.mp hcont_head (ε / 3) (by positivity)
      refine ⟨min (min (δ₀ / 2) δ₀) δ₁, by positivity, fun t ht hdt => ?_⟩
      rw [Real.dist_eq] at hdt
      have hdt_half : |t - t₀| < δ₀ / 2 := hdt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hdt_1 : |t - t₀| < δ₁ := hdt.trans_le (min_le_right _ _)
      have ht_ge : a + δ₀ / 2 ≤ t := by dsimp only [a]; linarith [(abs_lt.mp hdt_half).1]
      have ht_sub_le : t - a ≤ 2 * δ₀ := by dsimp only [a]; linarith [(abs_lt.mp hdt_half).2]
      have hhead_eq : ∀ r ∈ Icc 0 T, a + δ₀ / 2 ≤ r →
          (∫ s in (0 : ℝ)..a, heatSemigroupSmoothHm ν (r - s) m (f s)) =
            heatSemigroup ν (r - a - δ₀ / 2) m v := fun r hr hrg => by
        have hint_v : IntervalIntegrable
            (fun s => heatSemigroupSmoothHm ν (δ₀ / 2 + (a - s)) m (f s)) volume 0 a := by
          have := intervalIntegrable_duhamel_of_bound hν (by linarith : 0 ≤ a + δ₀ / 2)
            (by dsimp only [a]; linarith [ht₀.2] : a + δ₀ / 2 ≤ T) hf_meas hf_bd
          refine (this.mono_set (by
            rw [uIcc_of_le ha_pos.le, uIcc_of_le (by linarith : 0 ≤ a + δ₀ / 2)]
            exact Icc_subset_Icc le_rfl (by linarith))).congr_ae ?_
          filter_upwards with s; congr 2; ring
        rw [← (heatSemigroup ν (r - a - δ₀ / 2) m).intervalIntegral_comp_comm hint_v]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with s hs
        rw [uIoc_of_le ha_pos.le] at hs
        have := heatSemigroup_comp_smoothHm hν (by linarith : 0 ≤ r - a - δ₀ / 2)
          (by linarith [hs.2] : 0 < δ₀ / 2 + (a - s)) m (f s)
        simpa only [show r - a - δ₀ / 2 + (δ₀ / 2 + (a - s)) = r - s by ring] using this.symm
      have hsplit_t : I t = heatSemigroup ν (t - a - δ₀ / 2) m v +
          ∫ s in a..t, heatSemigroupSmoothHm ν (t - s) m (f s) := by
        dsimp only [I]
        have hi := hint t ht
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hi.mono_set (by rw [uIcc_of_le ha_pos.le, uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl (by linarith)))
          (hi.mono_set (by rw [uIcc_of_le (by linarith : a ≤ t), uIcc_of_le ht.1]; exact Icc_subset_Icc ha_pos.le le_rfl)),
          hhead_eq t ht ht_ge]
      have hsplit_t₀ : I t₀ = heatSemigroup ν (t₀ - a - δ₀ / 2) m v +
          ∫ s in a..t₀, heatSemigroupSmoothHm ν (t₀ - s) m (f s) := by
        dsimp only [I]
        have hi := hint t₀ ht₀
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hi.mono_set (by rw [uIcc_of_le ha_pos.le, uIcc_of_le ht₀.1]; exact Icc_subset_Icc le_rfl ha_lt_t₀.le))
          (hi.mono_set (by rw [uIcc_of_le ha_lt_t₀.le, uIcc_of_le ht₀.1]; exact Icc_subset_Icc ha_pos.le le_rfl)),
          hhead_eq t₀ ht₀ (by dsimp only [a]; linarith)]
      have htail_t : ‖∫ s in a..t, heatSemigroupSmoothHm ν (t - s) m (f s)‖ < ε / 3 := by
        have h1 := hbound_tail a t t ha_pos.le (by linarith) le_rfl ht.2
        simp only [sub_self, Real.sqrt_zero, sub_zero] at h1
        exact h1.trans_lt (lt_of_le_of_lt (by gcongr) hδ₀_bd)
      have htail_t₀ : ‖∫ s in a..t₀, heatSemigroupSmoothHm ν (t₀ - s) m (f s)‖ < ε / 3 := by
        have h1 := hbound_tail a t₀ t₀ ha_pos.le ha_lt_t₀.le le_rfl ht₀.2
        simp only [sub_self, Real.sqrt_zero, sub_zero] at h1
        exact h1.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
          (add_le_add (by dsimp only [a]; linarith) (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (by dsimp only [a]; linarith)) (by positivity))) hB_nn) hδ₀_bd)
      have hhd : ‖heatSemigroup ν (t - a - δ₀ / 2) m v -
          heatSemigroup ν (t₀ - a - δ₀ / 2) m v‖ < ε / 3 := by
        simpa [dist_eq_norm] using hhead (show dist t t₀ < δ₁ by rwa [Real.dist_eq])
      change dist (I t) (I t₀) < ε
      rw [dist_eq_norm, hsplit_t, hsplit_t₀]
      have hrew : (heatSemigroup ν (t - a - δ₀ / 2) m v +
            ∫ s in a..t, heatSemigroupSmoothHm ν (t - s) m (f s)) -
          (heatSemigroup ν (t₀ - a - δ₀ / 2) m v +
            ∫ s in a..t₀, heatSemigroupSmoothHm ν (t₀ - s) m (f s)) =
          (heatSemigroup ν (t - a - δ₀ / 2) m v - heatSemigroup ν (t₀ - a - δ₀ / 2) m v) +
            (∫ s in a..t, heatSemigroupSmoothHm ν (t - s) m (f s)) -
            (∫ s in a..t₀, heatSemigroupSmoothHm ν (t₀ - s) m (f s)) := by abel
      rw [hrew]
      calc _ ≤ ‖heatSemigroup ν (t - a - δ₀ / 2) m v - heatSemigroup ν (t₀ - a - δ₀ / 2) m v‖ +
              ‖∫ s in a..t, heatSemigroupSmoothHm ν (t - s) m (f s)‖ +
              ‖∫ s in a..t₀, heatSemigroupSmoothHm ν (t₀ - s) m (f s)‖ :=
            (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hhd htail_t) htail_t₀
        _ = ε := by ring

/-! ## Strong Solutions in `H^m(𝕋³)³` (`m ≥ 3`) -/

/-- A strong (mild/Duhamel) solution of the 3D unforced periodic incompressible Navier–Stokes
equations on `[0, T]` with viscosity `ν` and initial datum `u₀ ∈ H^m(𝕋³)³` (`m ≥ 3`). -/
structure IsStrongSolution (ν : ℝ) {m : ℕ} (u₀ : PeriodicSobolevVec 3 m)
    (hm : 3 ≤ m) (T : ℝ) (u : ℝ → PeriodicSobolevVec 3 m) : Prop where
  isReal : ∀ t ∈ Icc 0 T, IsRealVec (u t)
  isDivFree : ∀ t ∈ Icc 0 T, IsDivFree (u t)
  init_eq : u 0 = u₀
  continuousOn : ContinuousOn u (Icc 0 T)
  duhamel : ∀ t ∈ Icc 0 T,
    u t = heatSemigroup ν t m u₀ -
      ∫ s in (0 : ℝ)..t, heatSemigroupSmoothHm ν (t - s) m (lerayConvHm m hm (u s) (u s))

/-- A strong solution on the half-open interval `[0, T)` (`T : ℝ≥0∞`). -/
def IsStrongSolutionOnIco (ν : ℝ) {m : ℕ} (u₀ : PeriodicSobolevVec 3 m)
    (hm : 3 ≤ m) (T : ℝ≥0∞) (u : ℝ → PeriodicSobolevVec 3 m) : Prop :=
  0 < T ∧ ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T → IsStrongSolution ν u₀ hm t u

/-- A global strong solution on `[0, ∞)`. -/
def IsGlobalStrongSolution (ν : ℝ) {m : ℕ} (u₀ : PeriodicSobolevVec 3 m)
    (hm : 3 ≤ m) (u : ℝ → PeriodicSobolevVec 3 m) : Prop :=
  ∀ T : ℝ, 0 ≤ T → IsStrongSolution ν u₀ hm T u

theorem IsStrongSolution.mono {ν : ℝ} {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m}
    {T₁ T₂ : ℝ} {u : ℝ → PeriodicSobolevVec 3 m} (hu : IsStrongSolution ν u₀ hm T₂ u)
    (hT : T₁ ≤ T₂) : IsStrongSolution ν u₀ hm T₁ u where
  isReal := fun t ht => hu.isReal t ⟨ht.1, ht.2.trans hT⟩
  isDivFree := fun t ht => hu.isDivFree t ⟨ht.1, ht.2.trans hT⟩
  init_eq := hu.init_eq
  continuousOn := hu.continuousOn.mono (Icc_subset_Icc_right hT)
  duhamel := fun t ht => hu.duhamel t ⟨ht.1, ht.2.trans hT⟩

theorem IsStrongSolution.congr {ν : ℝ} {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m}
    {T : ℝ} {u v : ℝ → PeriodicSobolevVec 3 m} (hu : IsStrongSolution ν u₀ hm T u)
    (hT : 0 ≤ T) (huv : ∀ t ∈ Icc 0 T, v t = u t) : IsStrongSolution ν u₀ hm T v where
  isReal := fun t ht => (huv t ht) ▸ hu.isReal t ht
  isDivFree := fun t ht => (huv t ht) ▸ hu.isDivFree t ht
  init_eq := (huv 0 ⟨le_rfl, hT⟩).trans hu.init_eq
  continuousOn := hu.continuousOn.congr huv
  duhamel := fun t ht => by
    rw [huv t ht, hu.duhamel t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    rw [huv s ⟨hs.1, hs.2.trans ht.2⟩]

/-- Mode-by-mode Duhamel identity and `H^{m-2}` (hence `L²`) `C¹` regularity of any strong solution. -/
theorem IsStrongSolution.intervalIntegrable_duhamel {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m} {T : ℝ} (_hT : 0 ≤ T)
    {u : ℝ → PeriodicSobolevVec 3 m} (hu : IsStrongSolution ν u₀ hm T u)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable
      (fun s => heatSemigroupSmoothHm ν (t - s) m (lerayConvHm m hm (u s) (u s)))
      volume 0 t := by
  let f : ℝ → PeriodicSobolevVec 3 ((m : ℝ) - 1) := fun s => lerayConvHm m hm (u s) (u s)
  have hf_cont : ContinuousOn f (Icc 0 T) :=
    ((lerayConvHm m hm).continuous.comp_continuousOn hu.continuousOn).clm_apply hu.continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  exact intervalIntegrable_duhamel_of_bound hν ht.1 ht.2
    (hf_cont.aestronglyMeasurable measurableSet_Icc) (fun s hs => hB s hs)

theorem IsStrongSolution.coeff_duhamel {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → PeriodicSobolevVec 3 m} (hu : IsStrongSolution ν u₀ hm T u)
    {t : ℝ} (ht : t ∈ Icc 0 T) (i : Fin 3) (k : Fin 3 → ℤ) :
    (u t i).coeff k =
      (heatKernel ν t k : ℂ) * (u₀ i).coeff k -
        ∫ s in (0 : ℝ)..t,
          (heatKernel ν (t - s) k : ℂ) * (lerayConvHm m hm (u s) (u s) i).coeff k := by
  let L : PeriodicSobolevVec 3 m →L[ℂ] ℂ :=
    (sobolevCoeffCLM (m : ℝ) k).comp
      (PiLp.proj 2 (fun _ : Fin 3 => PeriodicSobolev 3 m) i)
  have hL := congrArg L (hu.duhamel t ht)
  simp only [map_sub] at hL
  rw [← L.intervalIntegral_comp_comm (hu.intervalIntegrable_duhamel hν hT ht)] at hL
  have h1 : L (u t) = (u t i).coeff k := rfl
  have h2 : L (heatSemigroup ν t m u₀) = (heatKernel ν t k : ℂ) * (u₀ i).coeff k :=
    coeff_heatSemigroup hν.le ht.1 u₀ i k
  rw [h1, h2] at hL
  refine hL.trans ?_
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [show ∀ᵐ s : ℝ, s ≠ t by rw [ae_iff]; simp] with s hne
  intro hs
  rw [uIoc_of_le ht.1] at hs
  exact coeff_heatSemigroupSmoothHm hν (sub_pos.mpr (lt_of_le_of_ne hs.2 hne)) m _ i k

private theorem re_inner_negLaplacianH2_eq_gradNormSq {m : ℕ} (hm : 3 ≤ m)
    (u : PeriodicSobolevVec 3 m) :
    (⟪negLaplacianH2 (inclusionVec (by exact_mod_cast (by omega : 2 ≤ m) : (2 : ℝ) ≤ m) u),
        inclusionVec (by positivity : (0 : ℝ) ≤ m) u⟫_ℂ).re =
      gradNormSq (inclusionVec (by positivity : (0 : ℝ) ≤ m) u) := by
  have h2m : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  rw [← inner_conj_symm, Complex.conj_re]
  have h := gradNormSq_eq_re_inner_negLaplacian (inclusionVec h2m u)
  simpa only [inclusionVec_comp] using h.symm

private theorem re_inner_lerayConvHm_eq_convectiveTrilinDiv {m : ℕ} (hm : 3 ≤ m)
    (a b : PeriodicSobolevVec 3 m) {φ : PeriodicSobolevVec 3 3} (hφ : IsDivFree φ) :
    (⟪inclusionVec (by linarith [show (3 : ℝ) ≤ m by exact_mod_cast hm] : (0 : ℝ) ≤ (m : ℝ) - 1)
          (lerayConvHm m hm a b),
        inclusionVec (by norm_num : (0 : ℝ) ≤ 3) φ⟫_ℂ).re =
      convectiveTrilinDiv (inclusionVec (by positivity : (0 : ℝ) ≤ m) a)
        (inclusionVec (by positivity : (0 : ℝ) ≤ m) b) φ := by
  have h0m : (0 : ℝ) ≤ m := by positivity
  have h3m : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h0m1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  have hinc : lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3) (inclusionVec h0m a) (inclusionVec h0m b) =
      inclusionVec (by linarith : (-3 : ℝ) ≤ (m : ℝ) - 1) (lerayConvHm m hm a b) := by
    simpa only [inclusionVec_comp] using (inclusionVec_lerayConvHm m hm a b).symm
  rw [convectiveTrilinDiv_eq_pairing _ _ hφ, hinc, ← inner_conj_symm, Complex.conj_re]
  congr 1
  rw [PiLp.inner_apply]; unfold sobolevPairing
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PeriodicSobolev.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  simp only [coeff_inclusionVec, Complex.ofReal_one, one_mul, Real.rpow_zero]

private theorem re_inner_lerayConvHm_right_eq_convectiveTrilinDiv {m : ℕ} (hm : 3 ≤ m)
    (a b : PeriodicSobolevVec 3 m) {φ : PeriodicSobolevVec 3 3} (hφ : IsDivFree φ) :
    (⟪inclusionVec (by norm_num : (0 : ℝ) ≤ 3) φ,
        inclusionVec (by linarith [show (3 : ℝ) ≤ m by exact_mod_cast hm] : (0 : ℝ) ≤ (m : ℝ) - 1)
          (lerayConvHm m hm a b)⟫_ℂ).re =
      convectiveTrilinDiv (inclusionVec (by positivity : (0 : ℝ) ≤ m) a)
        (inclusionVec (by positivity : (0 : ℝ) ≤ m) b) φ := by
  rw [← inner_conj_symm, Complex.conj_re]
  exact re_inner_lerayConvHm_eq_convectiveTrilinDiv hm a b hφ

private theorem coeff_hasDerivWithinAt_l2 {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → PeriodicSobolevVec 3 m} (hu : IsStrongSolution ν u₀ hm T u)
    (i : Fin 3) (k : Fin 3 → ℤ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => (u s i).coeff k)
      (-((ν * ‖torusFreq k‖ ^ 2 : ℝ) : ℂ) * (u t i).coeff k -
        (lerayConvHm m hm (u t) (u t) i).coeff k) (Icc 0 T) t := by
  set lam : ℝ := ν * ‖torusFreq k‖ ^ 2
  let f : ℝ → ℂ := fun s => (lerayConvHm m hm (u s) (u s) i).coeff k
  have hf_cont : ContinuousOn f (Icc 0 T) :=
    ((sobolevCoeffCLM ((m : ℝ) - 1) k).continuous.comp
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => PeriodicSobolev 3 ((m : ℝ) - 1)) i)).comp_continuousOn
      (((lerayConvHm m hm).continuous.comp_continuousOn hu.continuousOn).clm_apply hu.continuousOn)
  let g : ℝ → ℂ := fun s => (Real.exp (lam * s) : ℂ) * f s
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn.mul hf_cont
  have hcoeff_eq : ∀ s ∈ Icc 0 T,
      (u s i).coeff k = (Real.exp (-lam * s) : ℂ) * ((u₀ i).coeff k - ∫ τ in (0 : ℝ)..s, g τ) := by
    intro s hs
    rw [hu.coeff_duhamel hν hT hs i k]
    have hhk : heatKernel ν s k = Real.exp (-lam * s) := by
      unfold heatKernel; congr 1; dsimp only [lam]; ring
    rw [hhk, mul_sub]; congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    dsimp only [g, f, heatKernel, lam]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  have hd_real : HasDerivWithinAt (fun s : ℝ => Real.exp (-lam * s))
      (-lam * Real.exp (-lam * t)) (Icc 0 T) t :=
    (((hasDerivAt_id t).const_mul (-lam)).exp.hasDerivWithinAt (s := Icc 0 T)).congr_deriv
      (by simp only [id_eq, mul_one]; ring)
  have hd_e : HasDerivWithinAt (fun s : ℝ => (Real.exp (-lam * s) : ℂ))
      (((-lam : ℝ) : ℂ) * (Real.exp (-lam * t) : ℂ)) (Icc 0 T) t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t hd_real).congr_deriv
      (by simp [Complex.ofRealCLM_apply])
  have hd_I : HasDerivWithinAt (fun s : ℝ => (u₀ i).coeff k - ∫ τ in (0 : ℝ)..s, g τ)
      (-g t) (Icc 0 T) t := by
    have hi := continuousOn_integral_hasDerivWithinAt_right hT hg_cont ht
    exact ((hasDerivWithinAt_const t (Icc 0 T) ((u₀ i).coeff k)).sub hi).congr_deriv (by ring)
  refine ((hd_e.mul hd_I).congr_of_mem (fun s hs => hcoeff_eq s hs) ht).congr_deriv ?_
  have hcancel : (Real.exp (-lam * t) : ℂ) * (Real.exp (lam * t) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    have h0 : -lam * t + lam * t = 0 := by ring
    rw [h0, Real.exp_zero, Complex.ofReal_one]
  rw [hcoeff_eq t ht, mul_neg, ← mul_assoc, hcancel, one_mul]
  dsimp only [g]
  simp only [Complex.ofReal_neg, neg_mul]
  ring

private theorem continuous_bilin_diag {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F] (B : E →L[ℂ] E →L[ℂ] F) :
    Continuous (fun x : E => B x x) := by
  rw [continuous_iff_continuousAt]; intro x
  rw [Metric.continuousAt_iff]; intro ε hε
  set C : ℝ := ‖B‖ * (2 * ‖x‖ + 1) + 1
  have hC : 0 < C := by positivity
  refine ⟨min 1 (ε / C), lt_min zero_lt_one (div_pos hε hC), fun y hy => ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have h1 : ‖y - x‖ < 1 := lt_of_lt_of_le hy (min_le_left _ _)
  have h2 : ‖y - x‖ < ε / C := lt_of_lt_of_le hy (min_le_right _ _)
  have hy_bd : ‖y‖ ≤ ‖x‖ + 1 := by linarith [norm_sub_norm_le y x]
  have hsplit : B y y - B x x = B (y - x) y + B x (y - x) := by
    simp only [map_sub, sub_apply]; abel
  rw [hsplit]
  calc ‖B (y - x) y + B x (y - x)‖
      ≤ ‖B (y - x) y‖ + ‖B x (y - x)‖ := norm_add_le _ _
    _ ≤ ‖B‖ * ‖y - x‖ * ‖y‖ + ‖B‖ * ‖x‖ * ‖y - x‖ :=
        add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _)
    _ = ‖B‖ * (‖y‖ + ‖x‖) * ‖y - x‖ := by ring
    _ ≤ C * ‖y - x‖ := mul_le_mul_of_nonneg_right
        (by dsimp only [C]; nlinarith [norm_nonneg B, hy_bd]) (norm_nonneg _)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left h2 hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- Every strong solution satisfies the exact ODE `u'(t) = -ν (-Δ) u(t) - B(u(t), u(t))` in `L²(𝕋³)³`. -/
theorem IsStrongSolution.hasDerivWithinAt_l2 {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → PeriodicSobolevVec 3 m} (hu : IsStrongSolution ν u₀ hm T u) :
    ∀ t ∈ Icc 0 T,
      HasDerivWithinAt
        (fun s => inclusionVec (Nat.cast_nonneg m) (u s))
        (-ν • negLaplacianH2 (inclusionVec (by exact_mod_cast (by omega : 2 ≤ m) : (2 : ℝ) ≤ m) (u t)) -
          inclusionVec (by linarith [show (3 : ℝ) ≤ m by exact_mod_cast hm] : (0 : ℝ) ≤ (m : ℝ) - 1)
            (lerayConvHm m hm (u t) (u t)))
        (Icc 0 T) t := by
  have h0m : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h2m : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  have h0m1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith [show (3 : ℝ) ≤ m by exact_mod_cast hm]
  let rhs : ℝ → PeriodicSobolevVec 3 0 := fun t =>
    -ν • negLaplacianH2 (inclusionVec h2m (u t)) -
      inclusionVec h0m1 (lerayConvHm m hm (u t) (u t))
  have hlap_cont : ContinuousOn (fun t => negLaplacianH2 (inclusionVec h2m (u t))) (Icc 0 T) :=
    (negLaplacianH2.comp (inclusionVec h2m)).continuous.comp_continuousOn hu.continuousOn
  have hconv_cont : ContinuousOn (fun t => inclusionVec h0m1 (lerayConvHm m hm (u t) (u t))) (Icc 0 T) :=
    ((inclusionVec h0m1).continuous.comp (continuous_bilin_diag (lerayConvHm m hm))).comp_continuousOn
      hu.continuousOn
  have hrhs_cont : ContinuousOn rhs (Icc 0 T) :=
    ((continuous_const_smul (-ν)).comp_continuousOn hlap_cont).sub hconv_cont
  have hmode_deriv : ∀ (i : Fin 3) (k : Fin 3 → ℤ) (t : ℝ), t ∈ Icc 0 T →
      HasDerivWithinAt (fun s => (u s i).coeff k) ((rhs t i).coeff k) (Icc 0 T) t := by
    intro i k t ht
    refine (coeff_hasDerivWithinAt_l2 hν hT hu i k ht).congr_deriv ?_
    dsimp only [rhs]
    rw [PiLp.sub_apply, PeriodicSobolev.coeff_sub, PiLp.smul_apply, coeff_smul_real,
        coeff_negLaplacianH2, coeff_inclusionVec, coeff_inclusionVec]
    push_cast; ring
  have heq_int : ∀ t ∈ Icc 0 T,
      inclusionVec h0m (u t) = inclusionVec h0m u₀ + ∫ s in (0 : ℝ)..t, rhs s := fun t ht => by
    apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
    let L : PeriodicSobolevVec 3 0 →L[ℂ] ℂ :=
      (sobolevCoeffCLM 0 k).comp (PiLp.proj 2 (fun _ : Fin 3 => PeriodicSobolev 3 0) i)
    have hL_apply : ∀ w : PeriodicSobolevVec 3 0, L w = (w i).coeff k := fun _ => rfl
    have hL_comm : L (inclusionVec h0m u₀ + ∫ s in (0 : ℝ)..t, rhs s) =
        (u₀ i).coeff k + ∫ s in (0 : ℝ)..t, (rhs s i).coeff k := by
      rw [map_add, hL_apply, coeff_inclusionVec]
      change (u₀ i).coeff k + (L.restrictScalars ℝ) (∫ s in (0 : ℝ)..t, rhs s) = _
      rw [← (L.restrictScalars ℝ).intervalIntegral_comp_comm
            ((hrhs_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1)]
      rfl
    have hL_lhs : (inclusionVec h0m (u t) i).coeff k = L (inclusionVec h0m (u t)) := rfl
    rw [hL_lhs, ← hL_apply (inclusionVec h0m u₀ + ∫ s in (0 : ℝ)..t, rhs s), hL_comm]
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
  have hi := continuousOn_integral_hasDerivWithinAt_right hT hrhs_cont ht
  exact (hi.const_add (inclusionVec h0m u₀)).congr_of_mem (fun s hs => heq_int s hs) ht

/-- Exact `L²` energy equality for any strong solution on `[0, T]`. -/
theorem IsStrongSolution.energy_eq {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → PeriodicSobolevVec 3 m} (hu : IsStrongSolution ν u₀ hm T u)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let h0m : (0 : ℝ) ≤ m := by positivity
    (1 / 2 : ℝ) * ‖inclusionVec h0m (u t)‖ ^ 2 +
        ν * ∫ s in (0 : ℝ)..t, gradNormSq (inclusionVec h0m (u s)) =
      (1 / 2 : ℝ) * ‖inclusionVec h0m u₀‖ ^ 2 := by
  intro h0m
  have h2m : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  have h3m : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h0m1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  let v : ℝ → PeriodicSobolevVec 3 0 := fun s => inclusionVec h0m (u s)
  let rhs : ℝ → PeriodicSobolevVec 3 0 := fun s =>
    -ν • negLaplacianH2 (inclusionVec h2m (u s)) -
      inclusionVec h0m1 (lerayConvHm m hm (u s) (u s))
  let _inst : InnerProductSpace ℝ (PeriodicSobolevVec 3 0) := InnerProductSpace.rclikeToReal ℂ _
  have hd : ∀ s ∈ Icc 0 t,
      HasDerivWithinAt (fun τ => (1 / 2 : ℝ) * ‖v τ‖ ^ 2)
        (-ν * gradNormSq (v s)) (Icc 0 t) s := fun s hs => by
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hv_d : HasDerivWithinAt v (rhs s) (Icc 0 t) s :=
      (hu.hasDerivWithinAt_l2 hν hT s hsT).mono (Icc_subset_Icc_right ht.2)
    have hn := (hv_d.inner ℝ hv_d).congr_of_mem
      (fun τ _ => (@real_inner_self_eq_norm_sq (PeriodicSobolevVec 3 0) _ _ (v τ)).symm) hs
    have hreal : HasDerivWithinAt (fun τ => ‖v τ‖ ^ 2) (2 * (⟪rhs s, v s⟫_ℂ).re) (Icc 0 t) s :=
      hn.congr_deriv (by
        change (⟪v s, rhs s⟫_ℂ).re + (⟪rhs s, v s⟫_ℂ).re = _
        rw [← inner_conj_symm (v s) (rhs s), Complex.conj_re]; ring)
    refine (hreal.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    have h1 : (⟪negLaplacianH2 (inclusionVec h2m (u s)), v s⟫_ℂ).re = gradNormSq (v s) :=
      re_inner_negLaplacianH2_eq_gradNormSq hm (u s)
    have h2 : (⟪inclusionVec h0m1 (lerayConvHm m hm (u s) (u s)), v s⟫_ℂ).re = 0 := by
      have hveq : v s = inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (inclusionVec h3m (u s)) := by
        simp only [v, inclusionVec_comp]
      rw [hveq, re_inner_lerayConvHm_eq_convectiveTrilinDiv hm (u s) (u s)
        (isDivFree_inclusionVec h3m (hu.isDivFree s hsT))]
      have hself := convectiveTrilinDiv_self_eq_zero
        (isDivFree_inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (isDivFree_inclusionVec h3m (hu.isDivFree s hsT)))
        (isRealVec_inclusionVec h3m (hu.isReal s hsT))
      simpa only [inclusionVec_comp] using hself
    dsimp only [rhs]
    rw [inner_sub_left, Complex.sub_re, h2, sub_zero]
    have hsm : (-ν : ℝ) • negLaplacianH2 (inclusionVec h2m (u s)) =
        ((-ν : ℝ) : ℂ) • negLaplacianH2 (inclusionVec h2m (u s)) := (Complex.coe_smul _ _).symm
    rw [hsm, inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, h1]
    ring
  have hg_cont : ContinuousOn (fun s => gradNormSq (v s)) (Icc 0 t) := by
    have h1m : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have heq : EqOn (fun s => gradNormSq (v s))
        (fun s => ∑ i : Fin 3, ∑ j : Fin 3,
          ‖partialDerivH1 j (inclusionVec h1m (u s) i)‖ ^ 2) (Icc 0 t) := fun s _ => by
      simpa only [v, inclusionVec_comp] using gradNormSq_eq_sum_partialDeriv (inclusionVec h1m (u s))
    refine ContinuousOn.congr (continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun j _ =>
        ((partialDerivH1 j).continuous.comp_continuousOn
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 => PeriodicSobolev 3 1) i).comp_continuousOn
            ((inclusionVec h1m).continuous.comp_continuousOn
              (hu.continuousOn.mono (Icc_subset_Icc_right ht.2))))).norm.pow 2) heq
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    ((continuousOn_const.mul hg_cont).intervalIntegrable_of_Icc ht.1)
  rw [intervalIntegral.integral_const_mul] at hftc
  have hv0 : v 0 = inclusionVec h0m u₀ := by simp only [v, hu.init_eq]
  rw [hv0] at hftc
  dsimp only [v] at hftc
  linarith

/-- Weak momentum identity for any strong solution on `[0, T]`. -/
theorem IsStrongSolution.weak_eq_boundary {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → PeriodicSobolevVec 3 m} (hu : IsStrongSolution ν u₀ hm T u)
    {φ φ' : ℝ → PeriodicSobolevVec 3 3}
    (hφ_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt φ (φ' t) (Icc 0 T) t)
    (hφ'_cont : ContinuousOn φ' (Icc 0 T))
    (hφ_admissible : ∀ t ∈ Icc 0 T, IsRealVec (φ t) ∧ IsDivFree (φ t)) :
    let h0m : (0 : ℝ) ≤ m := by positivity
    (⟪inclusionVec h0m (u T), inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (φ T)⟫_ℂ).re -
        (⟪inclusionVec h0m u₀, inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (φ 0)⟫_ℂ).re -
        (∫ t in (0 : ℝ)..T,
          (⟪inclusionVec h0m (u t), inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (φ' t)⟫_ℂ).re) +
        ν * (∫ t in (0 : ℝ)..T,
          (⟪inclusionVec h0m (u t), inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (negLaplacianH3 (φ t))⟫_ℂ).re) +
        (∫ t in (0 : ℝ)..T, convectiveTrilinDiv (inclusionVec h0m (u t)) (inclusionVec h0m (u t)) (φ t)) = 0 := by
  intro h0m
  have h2m : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  have h3m : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h0m1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  let v : ℝ → PeriodicSobolevVec 3 0 := fun s => inclusionVec h0m (u s)
  let ψ : ℝ → PeriodicSobolevVec 3 0 := fun s => inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (φ s)
  let ψ' : ℝ → PeriodicSobolevVec 3 0 := fun s => inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (φ' s)
  let rhs : ℝ → PeriodicSobolevVec 3 0 := fun s =>
    -ν • negLaplacianH2 (inclusionVec h2m (u s)) -
      inclusionVec h0m1 (lerayConvHm m hm (u s) (u s))
  let _inst : InnerProductSpace ℝ (PeriodicSobolevVec 3 0) := InnerProductSpace.rclikeToReal ℂ _
  have hd : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun s => (⟪v s, ψ s⟫_ℂ).re)
        ((⟪v t, ψ' t⟫_ℂ).re -
          ν * (⟪v t, inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (negLaplacianH3 (φ t))⟫_ℂ).re -
          convectiveTrilinDiv (v t) (v t) (φ t)) (Icc 0 T) t := fun t ht => by
    have hv_d := hu.hasDerivWithinAt_l2 hν hT t ht
    have hψ_d : HasDerivWithinAt ψ (ψ' t) (Icc 0 T) t :=
      ((inclusionVec (by norm_num : (0 : ℝ) ≤ 3)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt
        t (hφ_deriv t ht)
    refine (hv_d.inner ℝ hψ_d).congr_deriv ?_
    change (⟪v t, ψ' t⟫_ℂ).re + (⟪rhs t, ψ t⟫_ℂ).re = _
    have hvisc : (⟪negLaplacianH2 (inclusionVec h2m (u t)), ψ t⟫_ℂ).re =
        (⟪v t, inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (negLaplacianH3 (φ t))⟫_ℂ).re := by
      congr 1
      rw [PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [PeriodicSobolev.inner_eq_tsum, PeriodicSobolev.inner_eq_tsum]
      refine tsum_congr fun k => ?_
      simp [coeff_negLaplacianH2, coeff_negLaplacianH3, v, ψ]; ring
    have hconv : (⟪inclusionVec h0m1 (lerayConvHm m hm (u t) (u t)), ψ t⟫_ℂ).re =
        convectiveTrilinDiv (v t) (v t) (φ t) :=
      re_inner_lerayConvHm_eq_convectiveTrilinDiv hm (u t) (u t) (hφ_admissible t ht).2
    dsimp only [rhs]
    rw [inner_sub_left, Complex.sub_re, hconv]
    have hsm : (-ν : ℝ) • negLaplacianH2 (inclusionVec h2m (u t)) =
        ((-ν : ℝ) : ℂ) • negLaplacianH2 (inclusionVec h2m (u t)) := (Complex.coe_smul _ _).symm
    rw [hsm, inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hvisc]
    ring
  have hv_cont : ContinuousOn v (Icc 0 T) := (inclusionVec h0m).continuous.comp_continuousOn hu.continuousOn
  have hφ_cont : ContinuousOn φ (Icc 0 T) := fun t ht => (hφ_deriv t ht).continuousWithinAt
  have hψ'_cont : ContinuousOn ψ' (Icc 0 T) := (inclusionVec (by norm_num : (0 : ℝ) ≤ 3)).continuous.comp_continuousOn hφ'_cont
  have hc1 : ContinuousOn (fun t => (⟪v t, ψ' t⟫_ℂ).re) (Icc 0 T) :=
    Complex.continuous_re.comp_continuousOn (hv_cont.inner hψ'_cont)
  have hc2 : ContinuousOn (fun t => (⟪v t, inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (negLaplacianH3 (φ t))⟫_ℂ).re) (Icc 0 T) :=
    Complex.continuous_re.comp_continuousOn (hv_cont.inner
      (((inclusionVec (by norm_num : (0 : ℝ) ≤ 1)).comp negLaplacianH3).continuous.comp_continuousOn hφ_cont))
  have hc3 : ContinuousOn (fun t => convectiveTrilinDiv (v t) (v t) (φ t)) (Icc 0 T) := by
    have heq : EqOn (fun t => convectiveTrilinDiv (v t) (v t) (φ t))
        (fun t => (⟪inclusionVec h0m1 (lerayConvHm m hm (u t) (u t)), ψ t⟫_ℂ).re) (Icc 0 T) :=
      fun t ht => (re_inner_lerayConvHm_eq_convectiveTrilinDiv hm (u t) (u t) (hφ_admissible t ht).2).symm
    exact (Complex.continuous_re.comp_continuousOn
      (((inclusionVec h0m1).continuous.comp_continuousOn
        (((lerayConvHm m hm).continuous.comp_continuousOn hu.continuousOn).clm_apply hu.continuousOn)).inner
        ((inclusionVec (by norm_num : (0 : ℝ) ≤ 3)).continuous.comp_continuousOn hφ_cont))).congr heq
  have hi1 : IntervalIntegrable (fun t => (⟪v t, ψ' t⟫_ℂ).re) volume 0 T :=
    hc1.intervalIntegrable_of_Icc hT
  have hi2 : IntervalIntegrable
      (fun t => ν * (⟪v t, inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (negLaplacianH3 (φ t))⟫_ℂ).re)
      volume 0 T := (continuousOn_const.mul hc2).intervalIntegrable_of_Icc hT
  have hi3 : IntervalIntegrable (fun t => convectiveTrilinDiv (v t) (v t) (φ t)) volume 0 T :=
    hc3.intervalIntegrable_of_Icc hT
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    ((hi1.sub hi2).sub hi3)
  have hsub1 := intervalIntegral.integral_sub (hi1.sub hi2) hi3
  have hsub2 := intervalIntegral.integral_sub hi1 hi2
  have hmul2 := intervalIntegral.integral_const_mul (a := 0) (b := T) (μ := volume) ν
    (fun t => (⟪v t, inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (negLaplacianH3 (φ t))⟫_ℂ).re)
  rw [hsub1, hsub2, hmul2] at hftc
  have hv0 : v 0 = inclusionVec h0m u₀ := by simp only [v, hu.init_eq]
  rw [hv0] at hftc
  dsimp only [v, ψ, ψ'] at hftc
  linarith

/-- **Every global strong solution is a global Leray–Hopf weak solution** (with exact energy
equality from every `s ≥ 0`). -/
theorem IsGlobalStrongSolution.isLerayHopfWeakSolution {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m} {u : ℝ → PeriodicSobolevVec 3 m}
    (hu : IsGlobalStrongSolution ν u₀ hm u) :
    IsLerayHopfWeakSolution ν (inclusionVec (by positivity : (0 : ℝ) ≤ m) u₀)
      (fun t => inclusionVec (by positivity : (0 : ℝ) ≤ m) (u t)) := by
  have h0m : (0 : ℝ) ≤ m := by positivity
  have h1m : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hgrad_cont : ∀ T ≥ 0, ContinuousOn (fun s => gradNormSq (inclusionVec h0m (u s))) (Icc 0 T) :=
    fun T hT => by
      have heq : EqOn (fun s => gradNormSq (inclusionVec h0m (u s)))
          (fun s => ∑ i : Fin 3, ∑ j : Fin 3,
            ‖partialDerivH1 j (inclusionVec h1m (u s) i)‖ ^ 2) (Icc 0 T) := fun s _ => by
        simpa only [inclusionVec_comp] using gradNormSq_eq_sum_partialDeriv (inclusionVec h1m (u s))
      refine ContinuousOn.congr (continuousOn_finsetSum _ fun i _ =>
        continuousOn_finsetSum _ fun j _ =>
          ((partialDerivH1 j).continuous.comp_continuousOn
            ((PiLp.continuous_apply 2 (fun _ : Fin 3 => PeriodicSobolev 3 1) i).comp_continuousOn
              ((inclusionVec h1m).continuous.comp_continuousOn (hu T hT).continuousOn))).norm.pow 2) heq
  refine
    { isReal := fun t ht => isRealVec_inclusionVec h0m ((hu t ht).isReal t ⟨ht, le_rfl⟩)
      isDivFree := fun t ht => isDivFree_inclusionVec h0m ((hu t ht).isDivFree t ⟨ht, le_rfl⟩)
      init_eq := by rw [(hu 0 le_rfl).init_eq]
      weak_continuousOn := fun w => by
        intro t ht
        have ht' : 0 ≤ t := ht
        have hc : ContinuousOn (fun s => (⟪inclusionVec h0m (u s), w⟫_ℂ).re) (Icc 0 (t + 1)) :=
          Complex.continuous_re.comp_continuousOn
            (((inclusionVec h0m).continuous.comp_continuousOn (hu (t + 1) (by linarith)).continuousOn).inner
              continuousOn_const)
        exact (hc.continuousWithinAt ⟨ht', by linarith⟩).mono_of_mem_nhdsWithin (by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : t < t + 1)),
            self_mem_nhdsWithin] with s hs1 hs2
          exact ⟨hs2, hs1.le⟩)
      integrable_gradNormSq := fun t ht => (hgrad_cont t ht).integrableOn_compact (μ := volume) isCompact_Icc
      ae_hasFiniteGradNorm := fun t _ht => ae_of_all _ fun s => by
        change Summable _
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
          (PeriodicSobolev.summable_norm_sq (inclusionVec h1m (u s) 0) |>.add
            ((PeriodicSobolev.summable_norm_sq (inclusionVec h1m (u s) 1)).add
              (PeriodicSobolev.summable_norm_sq (inclusionVec h1m (u s) 2))))
        simp only [Real.rpow_one, coeff_inclusionVec, Fin.sum_univ_three]
        have hle : ‖torusFreq k‖ ^ 2 ≤ 1 + ‖torusFreq k‖ ^ 2 := by linarith
        nlinarith [sq_nonneg ‖(u s 0).coeff k‖, sq_nonneg ‖(u s 1).coeff k‖,
          sq_nonneg ‖(u s 2).coeff k‖, hle]
      energy_ineq := fun t ht => ((hu t ht).energy_eq hν ht ⟨ht, le_rfl⟩).le
      ae_energy_ineq := by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs0 t hst
        have hs0' : 0 ≤ s := hs0
        have ht0 : 0 ≤ t := hs0'.trans hst
        have h1 := (hu t ht0).energy_eq hν ht0 ⟨hs0', hst⟩
        have h2 := (hu t ht0).energy_eq hν ht0 ⟨ht0, le_rfl⟩
        have hi := hgrad_cont t ht0
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          ((hi.mono (Icc_subset_Icc_right hst)).intervalIntegrable_of_Icc (μ := volume) hs0')
          ((hi.mono (Icc_subset_Icc_left hs0')).intervalIntegrable_of_Icc (μ := volume) hst)
        dsimp only at h1 h2 hsplit
        rw [← hsplit, mul_add] at h2
        linarith
      weak_eq_boundary := fun hT _ _ hφ_d hφ'_c hφ_adm =>
        (hu _ hT).weak_eq_boundary hν hT hφ_d hφ'_c hφ_adm }

/-! ## Weak–Strong Uniqueness and Strong Uniqueness -/

/-- Elementary zero-initial-data Grönwall lemma for bounded measurable nonnegative functions
(no continuity hypothesis needed). -/
private theorem eq_zero_of_le_integral {T M K : ℝ} (_hT : 0 ≤ T) (_hM : 0 ≤ M) (hK : 0 ≤ K)
    {y : ℝ → ℝ} (hy_meas : AEStronglyMeasurable y (volume.restrict (Icc 0 T)))
    (hy_nn : ∀ t ∈ Icc 0 T, 0 ≤ y t) (hy_bd : ∀ t ∈ Icc 0 T, y t ≤ M)
    (hineq : ∀ t ∈ Icc 0 T, y t ≤ K * ∫ s in (0 : ℝ)..t, y s) :
    ∀ t ∈ Icc 0 T, y t = 0 := by
  have hint : ∀ t ∈ Icc 0 T, IntervalIntegrable y volume 0 t := fun t ht =>
    (IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M))
      (by rw [uIoc_of_le ht.1]; exact hy_meas.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
      (by rw [uIoc_of_le ht.1]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_of_nonneg (hy_nn s ⟨hs.1.le, hs.2.trans ht.2⟩)]
          exact hy_bd s ⟨hs.1.le, hs.2.trans ht.2⟩))
  have hiter : ∀ (n : ℕ) (t : ℝ), t ∈ Icc 0 T → y t ≤ M * (K * t) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero => intro t ht; simpa using hy_bd t ht
    | succ n ih =>
      intro t ht
      calc y t ≤ K * ∫ s in (0 : ℝ)..t, y s := hineq t ht
        _ ≤ K * ∫ s in (0 : ℝ)..t, M * (K * s) ^ n / (n.factorial : ℝ) := by
            refine mul_le_mul_of_nonneg_left
              (intervalIntegral.integral_mono_on ht.1 (hint t ht)
                (((continuous_const.mul ((continuous_const.mul continuous_id).pow n)).div_const _).intervalIntegrable 0 t)
                fun s hs => ih s ⟨hs.1, hs.2.trans ht.2⟩) hK
        _ = K * (M * K ^ n / (n.factorial : ℝ) * ∫ s in (0 : ℝ)..t, s ^ n) := by
            congr 1; rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun s _ => by rw [mul_pow]; ring
        _ = M * (K * t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
            rw [integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ,
                Nat.cast_mul, mul_pow]
            push_cast; field_simp; ring
  intro t ht
  refine le_antisymm ?_ (hy_nn t ht)
  have hlim : Tendsto (fun n : ℕ => M * (K * t) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using (Real.summable_pow_div_factorial (K * t)).tendsto_atTop_zero.const_mul M
  exact ge_of_tendsto hlim (Eventually.of_forall fun n => hiter n t ht)

/-- Pointwise bound `|b(w, w, u)| ≤ 3 * ‖∇ u‖_{L^∞} * ‖w‖_{L²}²` for real-valued `w ∈ L²`
and `u ∈ H³(𝕋³)³`. -/
private theorem abs_convectiveTrilinDiv_self_gradInfNorm_le {w : PeriodicSobolevVec 3 0}
    (hw : IsRealVec w) {u : PeriodicSobolevVec 3 3} (hu : IsRealVec u) :
    |convectiveTrilinDiv w w u| ≤
      3 * gradInfNorm (by norm_num : (5 : ℝ) < 2 * 3) u * ‖w‖ ^ 2 := by
  have hm5 : (5 : ℝ) < 2 * 3 := by norm_num
  have h2 : (3 : ℝ) < 2 * 2 := by norm_num
  rw [convectiveTrilinDiv_eq_integral hw hw hu, abs_neg]
  have hpt : ∀ x : UnitAddTorus (Fin 3),
      |∑ i : Fin 3, ∑ j : Fin 3,
          (toL2VecEquiv 3 w j x).re * (toL2VecEquiv 3 w i x).re *
            (toContinuousMapCLM h2 (partialDerivH3 j (u i)) x).re| ≤
        3 * gradInfNorm hm5 u * ∑ i : Fin 3, ‖toL2VecEquiv 3 w i x‖ ^ 2 := fun x => by
    calc _ ≤ ∑ i : Fin 3, ∑ j : Fin 3,
            |(toL2VecEquiv 3 w j x).re * (toL2VecEquiv 3 w i x).re *
              (toContinuousMapCLM h2 (partialDerivH3 j (u i)) x).re| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3,
            ‖toL2VecEquiv 3 w j x‖ * ‖toL2VecEquiv 3 w i x‖ * gradInfNorm hm5 u := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          have h1 : |(toL2VecEquiv 3 w j x).re| ≤ ‖toL2VecEquiv 3 w j x‖ := Complex.abs_re_le_norm _
          have h2' : |(toL2VecEquiv 3 w i x).re| ≤ ‖toL2VecEquiv 3 w i x‖ := Complex.abs_re_le_norm _
          have h3 : |(toContinuousMapCLM h2 (partialDerivH3 j (u i)) x).re| ≤ gradInfNorm hm5 u := by
            refine (Complex.abs_re_le_norm _).trans ?_
            have heq : toContinuousMapCLM h2 (partialDerivH3 j (u i)) x =
                toContinuousMapCLM (by linarith : (3 : ℝ) < 2 * (3 - 1))
                  (partialDerivCLM j (3 - 1) (inclusionVec (by linarith : (3 : ℝ) - 1 + 1 ≤ 3) u i)) x := by
              rw [← (hasSum_toContinuousMapCLM_apply h2 _ x).tsum_eq,
                  ← (hasSum_toContinuousMapCLM_apply (by linarith : (3 : ℝ) < 2 * (3 - 1)) _ x).tsum_eq]
              refine tsum_congr fun k => by simp [coeff_partialDerivH3, coeff_partialDerivCLM]
            rw [heq]; exact norm_partialDeriv_apply_le_gradInfNorm hm5 u j i x
          exact mul_le_mul (mul_le_mul h1 h2' (abs_nonneg _) (norm_nonneg _)) h3
            (abs_nonneg _) (by positivity)
      _ = gradInfNorm hm5 u * (∑ i : Fin 3, ‖toL2VecEquiv 3 w i x‖) ^ 2 := by
          rw [Fin.sum_univ_three]; simp_rw [Fin.sum_univ_three]; ring
      _ ≤ gradInfNorm hm5 u * (3 * ∑ i : Fin 3, ‖toL2VecEquiv 3 w i x‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (gradInfNorm_nonneg hm5 u)
          rw [Fin.sum_univ_three, Fin.sum_univ_three]
          nlinarith [sq_nonneg (‖toL2VecEquiv 3 w 0 x‖ - ‖toL2VecEquiv 3 w 1 x‖),
                     sq_nonneg (‖toL2VecEquiv 3 w 0 x‖ - ‖toL2VecEquiv 3 w 2 x‖),
                     sq_nonneg (‖toL2VecEquiv 3 w 1 x‖ - ‖toL2VecEquiv 3 w 2 x‖)]
      _ = 3 * gradInfNorm hm5 u * ∑ i : Fin 3, ‖toL2VecEquiv 3 w i x‖ ^ 2 := by ring
  have hL2_int : ∀ i : Fin 3, Integrable (fun x => ‖toL2VecEquiv 3 w i x‖ ^ 2) volume := fun i =>
    (Complex.reCLM.integrable_comp (L2.integrable_inner (toL2VecEquiv 3 w i) (toL2VecEquiv 3 w i))).congr
      (ae_of_all _ fun x => by
        change (⟪toL2VecEquiv 3 w i x, toL2VecEquiv 3 w i x⟫_ℂ).re = ‖toL2VecEquiv 3 w i x‖ ^ 2
        rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow])
  have hL2_eq : ∫ x : UnitAddTorus (Fin 3), ∑ i : Fin 3, ‖toL2VecEquiv 3 w i x‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [integral_finsetSum _ fun i _ => hL2_int i, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiso : ‖toL2VecEquiv 3 w i‖ = ‖w i‖ :=
      (PeriodicSobolev.toL2Equiv (d := 3)).norm_map (w i)
    rw [← hiso]
    have hself : (⟪toL2VecEquiv 3 w i, toL2VecEquiv 3 w i⟫_ℂ).re = ‖toL2VecEquiv 3 w i‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
    rw [← hself, L2.inner_def, ← Complex.reCLM_apply,
        ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner _ _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change ‖toL2VecEquiv 3 w i x‖ ^ 2 = (⟪toL2VecEquiv 3 w i x, toL2VecEquiv 3 w i x⟫_ℂ).re
    rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
  calc |∫ x : UnitAddTorus (Fin 3), ∑ i : Fin 3, ∑ j : Fin 3,
          (toL2VecEquiv 3 w j x).re * (toL2VecEquiv 3 w i x).re *
            (toContinuousMapCLM h2 (partialDerivH3 j (u i)) x).re|
      ≤ ∫ x : UnitAddTorus (Fin 3), |∑ i : Fin 3, ∑ j : Fin 3,
          (toL2VecEquiv 3 w j x).re * (toL2VecEquiv 3 w i x).re *
            (toContinuousMapCLM h2 (partialDerivH3 j (u i)) x).re| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x : UnitAddTorus (Fin 3),
          3 * gradInfNorm hm5 u * ∑ i : Fin 3, ‖toL2VecEquiv 3 w i x‖ ^ 2 :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          ((integrable_finsetSum _ fun i _ => hL2_int i).const_mul _)
          (ae_of_all _ hpt)
    _ = 3 * gradInfNorm hm5 u * ‖w‖ ^ 2 := by rw [MeasureTheory.integral_const_mul, hL2_eq]

private theorem aestronglyMeasurable_convectiveTrilinDiv_of_ae
    {t : ℝ} (_ht : 0 ≤ t)
    {w : ℝ → PeriodicSobolevVec 3 0}
    (hwm : AEStronglyMeasurable w (volume.restrict (Ioc 0 t)))
    {φ : ℝ → PeriodicSobolevVec 3 3}
    (hφ_cont : ContinuousOn φ (Icc 0 t))
    (hφ_div : ∀ s ∈ Icc 0 t, IsDivFree (φ s)) :
    AEStronglyMeasurable (fun s => convectiveTrilinDiv (w s) (w s) (φ s))
      (volume.restrict (Ioc 0 t)) := by
  have hBm : AEStronglyMeasurable
      (fun s => lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3) (w s) (w s))
      (volume.restrict (Ioc 0 t)) :=
    (continuous_bilin_diag (lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3))).comp_aestronglyMeasurable hwm
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun N s => convectiveTrilinDiv (w s) (w s) (galerkinProj N 3 (φ s)))
    (fun N => ?_)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => ?_)
  · have hpair_eq : ∀ s, convectiveTrilinDiv (w s) (w s) (galerkinProj N 3 (φ s)) =
        (∑ i : Fin 3, ∑ k ∈ freqCube 3 N,
          conj ((galerkinProj N 3 (φ s) i).coeff k) *
            (lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3) (w s) (w s) i).coeff k).re := fun s => by
      rw [convectiveTrilinDiv_eq_pairing _ _ (isDivFree_galerkinProj N 3 (φ s))]
      congr 1; unfold sobolevPairing
      refine Finset.sum_congr rfl fun i _ =>
        tsum_eq_sum fun k hk => by
          have hk0 : (galerkinProj N 3 (φ s) i).coeff k = 0 := by
            rw [coeff_galerkinProj, ite_eq_right hk]
          rw [hk0, map_zero, zero_mul]
    simp_rw [hpair_eq]
    have hφm := (((galerkinProj N 3).continuous.comp_continuousOn hφ_cont).aestronglyMeasurable
      (μ := volume) measurableSet_Icc).mono_set Ioc_subset_Icc_self
    exact Complex.continuous_re.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
          (Complex.continuous_conj.comp_aestronglyMeasurable
            (((sobolevCoeffCLM 3 k).continuous.comp
              (PiLp.continuous_apply 2 (fun _ : Fin 3 => PeriodicSobolev 3 3) i)).comp_aestronglyMeasurable hφm)).mul
            (((sobolevCoeffCLM (-3) k).continuous.comp
              (PiLp.continuous_apply 2 (fun _ : Fin 3 => PeriodicSobolev 3 (-3)) i)).comp_aestronglyMeasurable hBm))
  · rw [Metric.tendsto_atTop]; intro ε hε
    have hl3 := tendsto_galerkinProj (hφ_div s (Ioc_subset_Icc_self hs))
    have hcb : Tendsto (fun N => convTriConst * ‖w s‖ ^ 2 * ‖galerkinProj N 3 (φ s) - φ s‖)
        atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hl3).const_mul (convTriConst * ‖w s‖ ^ 2)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hcb ε hε
    refine ⟨N₀, fun N hN => ?_⟩
    rw [Real.dist_eq, ← convectiveTrilinDiv_sub_right]
    have h1 := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := convTriConst_nonneg; positivity)] at h1
    have h2 := abs_convectiveTrilinDiv_le (w s) (w s) (galerkinProj N 3 (φ s) - φ s)
    refine lt_of_le_of_lt ?_ h1
    dsimp only [convTriConst] at *
    nlinarith [h2, convTriConst_nonneg, norm_nonneg (w s), norm_nonneg (galerkinProj N 3 (φ s) - φ s)]

private theorem weak_strong_v_norm_le {ν : ℝ} (hν : 0 < ν) {u₀ : PeriodicSobolevVec 3 0}
    {v : ℝ → PeriodicSobolevVec 3 0} (hv : IsLerayHopfWeakSolution ν u₀ v)
    {s : ℝ} (hs : 0 ≤ s) : ‖v s‖ ≤ ‖u₀‖ := by
  have he := hv.energy_ineq s hs
  have hg : 0 ≤ ∫ τ in (0 : ℝ)..s, gradNormSq (v τ) :=
    intervalIntegral.integral_nonneg hs fun _ _ => gradNormSq_nonneg _
  exact le_of_sq_le_sq (by nlinarith [hν, he, hg]) (norm_nonneg _)

private theorem weak_strong_hN {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → PeriodicSobolevVec 3 m} (hu : IsStrongSolution ν u₀ hm T u)
    {v : ℝ → PeriodicSobolevVec 3 0}
    (hv : IsLerayHopfWeakSolution ν (inclusionVec (Nat.cast_nonneg m) u₀) v)
    {t : ℝ} (ht : t ∈ Icc 0 T) (N : ℕ) :
    (⟪v t, galerkinProj N 0 (inclusionVec (Nat.cast_nonneg m) (u t))⟫_ℂ).re -
      (⟪inclusionVec (Nat.cast_nonneg m) u₀, galerkinProj N 0 (inclusionVec (Nat.cast_nonneg m) u₀)⟫_ℂ).re +
      ν * (∫ s in (0 : ℝ)..t,
        (⟪v s, galerkinProj N 0 (negLaplacianH2 (inclusionVec (by exact_mod_cast (by omega : 2 ≤ m) : (2 : ℝ) ≤ m) (u s)))⟫_ℂ).re) +
      (∫ s in (0 : ℝ)..t,
        (⟪v s, galerkinProj N 0 (inclusionVec (by linarith [show (3 : ℝ) ≤ m by exact_mod_cast hm] : (0 : ℝ) ≤ (m : ℝ) - 1) (lerayConvHm m hm (u s) (u s)))⟫_ℂ).re) +
      ν * (∫ s in (0 : ℝ)..t,
        (⟪v s, galerkinProj N 0 (negLaplacianH2 (inclusionVec (by exact_mod_cast (by omega : 2 ≤ m) : (2 : ℝ) ≤ m) (u s)))⟫_ℂ).re) +
      (∫ s in (0 : ℝ)..t, convectiveTrilinDiv (v s) (v s) (galerkinLift N (s := 0) (t := 3) (inclusionVec (Nat.cast_nonneg m) (u s)))) = 0 := by
  have h0m : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h2m : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  have h0m1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith [show (3 : ℝ) ≤ m by exact_mod_cast hm]
  let u0 : ℝ → PeriodicSobolevVec 3 0 := fun s => inclusionVec h0m (u s)
  have h3m : (3 : ℝ) ≤ m := by exact_mod_cast hm
  let rhs : ℝ → PeriodicSobolevVec 3 0 := fun s =>
    -ν • negLaplacianH2 (inclusionVec h2m (u s)) -
      inclusionVec h0m1 (lerayConvHm m hm (u s) (u s))
  let φN : ℝ → PeriodicSobolevVec 3 3 := fun s => galerkinLift N (s := 0) (t := 3) (u0 s)
  let φN' : ℝ → PeriodicSobolevVec 3 3 := fun s => galerkinLift N (s := 0) (t := 3) (rhs s)
  have hproj_eq : ∀ w : PeriodicSobolevVec 3 0,
      inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (galerkinLift N (s := 0) (t := 3) w) =
        galerkinProj N 0 w := fun w =>
    PiLp.ext fun i => PeriodicSobolev.ext_coeff fun k => by
      simp [coeff_galerkinLift, coeff_galerkinProj]
  have hlap_eq : ∀ s : ℝ,
      inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (negLaplacianH3 (φN s)) =
        galerkinProj N 0 (negLaplacianH2 (inclusionVec h2m (u s))) := fun s =>
    PiLp.ext fun i => PeriodicSobolev.ext_coeff fun k => by
      simp only [φN, coeff_inclusionVec, coeff_negLaplacianH3, coeff_negLaplacianH2,
        coeff_galerkinLift, coeff_galerkinProj, u0]
      by_cases hk : k ∈ freqCube 3 N
      · rw [ite_eq_left hk, ite_eq_left hk]
        have hfun : (fun l => ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) * ((u s l).coeff k)) =
            fun l => ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) * ((u s l).coeff k) := rfl
        have hsym : leraySymbol k (fun l => ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) * ((u s l).coeff k)) i =
            ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) * leraySymbol k (fun l => ((u s l).coeff k)) i := by
          unfold leraySymbol
          by_cases hk0 : k = 0
          · simp [hk0]
          · simp only [ite_eq_right hk0]
            have : ∑ j : Fin 3, (torusFreq k j : ℂ) * (((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) * ((u s j).coeff k)) =
                ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) * ∑ j : Fin 3, (torusFreq k j : ℂ) * ((u s j).coeff k) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            rw [this]; ring
        exact hsym.symm
      · simp [hk]
  have hL_d : ∀ s ∈ Icc 0 t, HasDerivWithinAt φN (φN' s) (Icc 0 t) s := fun s hs =>
    ((galerkinLift N (s := 0) (t := 3)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      ((hu.hasDerivWithinAt_l2 hν hT s ⟨hs.1, hs.2.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2))
  have hrhs_c : ContinuousOn rhs (Icc 0 t) :=
    (((continuous_const_smul (-ν)).comp_continuousOn
        ((negLaplacianH2.comp (inclusionVec h2m)).continuous.comp_continuousOn hu.continuousOn)).sub
      (((inclusionVec h0m1).continuous.comp (continuous_bilin_diag (lerayConvHm m hm))).comp_continuousOn
        hu.continuousOn)).mono (Icc_subset_Icc_right ht.2)
  have hwb := hv.weak_eq_boundary ht.1 hL_d
    ((galerkinLift N (s := 0) (t := 3)).continuous.comp_continuousOn hrhs_c)
    (fun s hs => ⟨isRealVec_galerkinLift N (isRealVec_inclusionVec h0m (hu.isReal s ⟨hs.1, hs.2.trans ht.2⟩)),
                  isDivFree_galerkinLift N (u0 s)⟩)
  have hφ'_split : ∀ s : ℝ,
      (⟪v s, inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (φN' s)⟫_ℂ).re =
        -ν * (⟪v s, galerkinProj N 0 (negLaplacianH2 (inclusionVec h2m (u s)))⟫_ℂ).re -
        (⟪v s, galerkinProj N 0 (inclusionVec h0m1 (lerayConvHm m hm (u s) (u s)))⟫_ℂ).re := fun s => by
    have hmap : φN' s =
        (-ν : ℂ) • galerkinLift N (s := 0) (t := 3) (negLaplacianH2 (inclusionVec h2m (u s))) -
          galerkinLift N (s := 0) (t := 3) (inclusionVec h0m1 (lerayConvHm m hm (u s) (u s))) := by
      dsimp only [φN', rhs]
      rw [map_sub]; congr 1
      have h1 : ((-ν : ℝ) : ℂ) • negLaplacianH2 (inclusionVec h2m (u s)) =
          -ν • negLaplacianH2 (inclusionVec h2m (u s)) := Complex.coe_smul (-ν) _
      rw [← h1, map_smul, Complex.ofReal_neg]
    rw [hmap, map_sub, map_smul, hproj_eq, hproj_eq, inner_sub_right, Complex.sub_re,
        inner_smul_right, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
        Complex.neg_im, Complex.ofReal_im]
    ring
  have hint_inner : ∀ (g : ℝ → PeriodicSobolevVec 3 0), ContinuousOn g (Icc 0 t) →
      IntervalIntegrable (fun s => (⟪v s, g s⟫_ℂ).re) volume 0 t := fun g hg => by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := ‖inclusionVec h0m u₀‖ * max B 0))
      (by rw [uIoc_of_le ht.1]
          exact Complex.continuous_re.comp_aestronglyMeasurable
            (((hv.aestronglyMeasurable ht.1).mono_set Ioc_subset_Icc_self).inner
              ((hg.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self))) ?_
    rw [uIoc_of_le ht.1]; filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul (weak_strong_v_norm_le hν hv hs.1.le)
        ((hB s (Ioc_subset_Icc_self hs)).trans (le_max_left _ _)) (norm_nonneg _) (norm_nonneg _)))
  have hi1 := hint_inner (fun s => galerkinProj N 0 (negLaplacianH2 (inclusionVec h2m (u s))))
    (((galerkinProj N 0).comp (negLaplacianH2.comp (inclusionVec h2m))).continuous.comp_continuousOn
      (hu.continuousOn.mono (Icc_subset_Icc_right ht.2)))
  have hi2 := hint_inner (fun s => galerkinProj N 0 (inclusionVec h0m1 (lerayConvHm m hm (u s) (u s))))
    (((galerkinProj N 0).comp (inclusionVec h0m1)).continuous.comp_continuousOn
      ((((lerayConvHm m hm).continuous.comp_continuousOn hu.continuousOn).clm_apply hu.continuousOn).mono
        (Icc_subset_Icc_right ht.2)))
  simp_rw [hφ'_split] at hwb
  rw [intervalIntegral.integral_sub (hi1.const_mul (-ν)) hi2,
      intervalIntegral.integral_const_mul] at hwb
  have h0eq : inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (φN 0) = galerkinProj N 0 (inclusionVec h0m u₀) := by
    dsimp only [φN]; rw [hproj_eq]; simp only [u0, hu.init_eq]
  have hteq : inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (φN t) = galerkinProj N 0 (u0 t) := hproj_eq (u0 t)
  simp_rw [hlap_eq] at hwb
  rw [hteq, h0eq] at hwb
  linarith

private theorem weak_strong_cross_eq {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → PeriodicSobolevVec 3 m} (hu : IsStrongSolution ν u₀ hm T u)
    {v : ℝ → PeriodicSobolevVec 3 0}
    (hv : IsLerayHopfWeakSolution ν (inclusionVec (by positivity : (0 : ℝ) ≤ m) u₀) v)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let h0m : (0 : ℝ) ≤ m := by positivity
    let h3m : (3 : ℝ) ≤ m := by exact_mod_cast hm
    let h0m1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
    let u0 : ℝ → PeriodicSobolevVec 3 0 := fun s => inclusionVec h0m (u s)
    let u3 : ℝ → PeriodicSobolevVec 3 3 := fun s => inclusionVec h3m (u s)
    (⟪v t, u0 t⟫_ℂ).re =
      ‖inclusionVec h0m u₀‖ ^ 2 -
        2 * ν * (∫ s in (0 : ℝ)..t,
          (⟪v s, inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (negLaplacianH3 (u3 s))⟫_ℂ).re) -
        (∫ s in (0 : ℝ)..t,
          ((⟪v s, inclusionVec h0m1 (lerayConvHm m hm (u s) (u s))⟫_ℂ).re +
            convectiveTrilinDiv (v s) (v s) (u3 s))) := by
  intro h0m h3m h0m1 u0 u3
  have h2m : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  have hvb : ∀ s ≥ 0, ‖v s‖ ≤ ‖inclusionVec h0m u₀‖ := fun s hs => weak_strong_v_norm_le hν hv hs
  have hlim_pt : ∀ s ∈ Icc 0 T, Tendsto (fun N : ℕ => galerkinProj N 0 (u0 s)) atTop (𝓝 (u0 s)) :=
    fun s hs => tendsto_galerkinProj (isDivFree_inclusionVec h0m (hu.isDivFree s hs))
  have hlim_lap : ∀ s ∈ Icc 0 T,
      Tendsto (fun N : ℕ => galerkinProj N 0 (negLaplacianH2 (inclusionVec h2m (u s))))
        atTop (𝓝 (negLaplacianH2 (inclusionVec h2m (u s)))) := fun s hs =>
    tendsto_galerkinProj fun k => by
      have heq : ∑ i : Fin 3, (torusFreq k i : ℂ) *
            (negLaplacianH2 (inclusionVec h2m (u s)) i).coeff k =
          ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) * ∑ i : Fin 3, (torusFreq k i : ℂ) * (u s i).coeff k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        simp [coeff_negLaplacianH2]; ring
      rw [heq, hu.isDivFree s hs k, mul_zero]
  have hlim_conv : ∀ s ∈ Icc 0 T,
      Tendsto (fun N : ℕ => galerkinProj N 0 (inclusionVec h0m1 (lerayConvHm m hm (u s) (u s))))
        atTop (𝓝 (inclusionVec h0m1 (lerayConvHm m hm (u s) (u s)))) := fun s _ =>
    tendsto_galerkinProj (isDivFree_inclusionVec h0m1 (isDivFree_lerayProjCLM ((m : ℝ) - 1) _))
  obtain ⟨Bu, hBu⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((inclusionVec h3m).continuous.comp_continuousOn hu.continuousOn)
  obtain ⟨Blap, hBlap⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((negLaplacianH2.comp (inclusionVec h2m)).continuous.comp_continuousOn hu.continuousOn)
  obtain ⟨Bconv, hBconv⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((inclusionVec h0m1).continuous.comp_continuousOn
      (((lerayConvHm m hm).continuous.comp_continuousOn hu.continuousOn).clm_apply hu.continuousOn))
  have hbd_0 : Tendsto (fun N : ℕ => (⟪v t, galerkinProj N 0 (u0 t)⟫_ℂ).re)
      atTop (𝓝 (⟪v t, u0 t⟫_ℂ).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (tendsto_const_nhds.inner (hlim_pt t ht))
  have hbd_init : Tendsto (fun N : ℕ =>
      (⟪inclusionVec h0m u₀, galerkinProj N 0 (inclusionVec h0m u₀)⟫_ℂ).re)
      atTop (𝓝 (‖inclusionVec h0m u₀‖ ^ 2)) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := inclusionVec h0m u₀)).inner
        (tendsto_galerkinProj (isDivFree_inclusionVec h0m (hu.init_eq ▸ hu.isDivFree 0 ⟨le_rfl, hT⟩))))
    have hre : (⟪inclusionVec h0m u₀, inclusionVec h0m u₀⟫_ℂ).re = ‖inclusionVec h0m u₀‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
    rwa [hre] at h
  have hbd_lap : Tendsto (fun N : ℕ => ∫ s in (0 : ℝ)..t,
      (⟪v s, galerkinProj N 0 (negLaplacianH2 (inclusionVec h2m (u s)))⟫_ℂ).re)
      atTop (𝓝 (∫ s in (0 : ℝ)..t,
        (⟪v s, inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (negLaplacianH3 (u3 s))⟫_ℂ).re)) := by
    have heq_lim : ∀ s : ℝ,
        negLaplacianH2 (inclusionVec h2m (u s)) =
          inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (negLaplacianH3 (u3 s)) := fun s =>
      PiLp.ext fun i => PeriodicSobolev.ext_coeff fun k => by
        simp [coeff_negLaplacianH2, coeff_negLaplacianH3, u3]
    simp_rw [← heq_lim]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => ‖inclusionVec h0m u₀‖ * max Blap 0) ?_ ?_ intervalIntegrable_const ?_
    · exact Eventually.of_forall fun N => by
        rw [uIoc_of_le ht.1]
        exact Complex.continuous_re.comp_aestronglyMeasurable
          (((hv.aestronglyMeasurable ht.1).mono_set Ioc_subset_Icc_self).inner
            ((((galerkinProj N 0).comp (negLaplacianH2.comp (inclusionVec h2m))).continuous.comp_continuousOn
              (hu.continuousOn.mono (Icc_subset_Icc_right ht.2))).aestronglyMeasurable measurableSet_Icc
              |>.mono_set Ioc_subset_Icc_self))
    · exact Eventually.of_forall fun N => ae_of_all _ fun s hs => by
        rw [uIoc_of_le ht.1] at hs
        exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
          (mul_le_mul (hvb s hs.1.le)
            ((norm_galerkinProj_le N 0 _).trans ((hBlap s ⟨hs.1.le, hs.2.trans ht.2⟩).trans (le_max_left _ _)))
            (norm_nonneg _) (norm_nonneg _)))
    · exact ae_of_all _ fun s hs => by
        rw [uIoc_of_le ht.1] at hs
        exact Complex.continuous_re.continuousAt.tendsto.comp
          (tendsto_const_nhds.inner (hlim_lap s ⟨hs.1.le, hs.2.trans ht.2⟩))
  have hbd_conv1 : Tendsto (fun N : ℕ => ∫ s in (0 : ℝ)..t,
      (⟪v s, galerkinProj N 0 (inclusionVec h0m1 (lerayConvHm m hm (u s) (u s)))⟫_ℂ).re)
      atTop (𝓝 (∫ s in (0 : ℝ)..t,
        (⟪v s, inclusionVec h0m1 (lerayConvHm m hm (u s) (u s))⟫_ℂ).re)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => ‖inclusionVec h0m u₀‖ * max Bconv 0) ?_ ?_ intervalIntegrable_const ?_
    · exact Eventually.of_forall fun N => by
        rw [uIoc_of_le ht.1]
        exact Complex.continuous_re.comp_aestronglyMeasurable
          (((hv.aestronglyMeasurable ht.1).mono_set Ioc_subset_Icc_self).inner
            ((((galerkinProj N 0).comp (inclusionVec h0m1)).continuous.comp_continuousOn
              ((((lerayConvHm m hm).continuous.comp_continuousOn hu.continuousOn).clm_apply
                hu.continuousOn).mono (Icc_subset_Icc_right ht.2))).aestronglyMeasurable measurableSet_Icc
              |>.mono_set Ioc_subset_Icc_self))
    · exact Eventually.of_forall fun N => ae_of_all _ fun s hs => by
        rw [uIoc_of_le ht.1] at hs
        exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
          (mul_le_mul (hvb s hs.1.le)
            ((norm_galerkinProj_le N 0 _).trans ((hBconv s ⟨hs.1.le, hs.2.trans ht.2⟩).trans (le_max_left _ _)))
            (norm_nonneg _) (norm_nonneg _)))
    · exact ae_of_all _ fun s hs => by
        rw [uIoc_of_le ht.1] at hs
        exact Complex.continuous_re.continuousAt.tendsto.comp
          (tendsto_const_nhds.inner (hlim_conv s ⟨hs.1.le, hs.2.trans ht.2⟩))
  have hproj3 : ∀ N s, galerkinLift N (s := 0) (t := 3) (u0 s) = galerkinProj N 3 (u3 s) :=
    fun N s => PiLp.ext fun i => PeriodicSobolev.ext_coeff fun k => by
      simp [coeff_galerkinLift, coeff_galerkinProj, u0, u3]
  have hbd_conv2 : Tendsto (fun N : ℕ => ∫ s in (0 : ℝ)..t,
      convectiveTrilinDiv (v s) (v s) (galerkinLift N (s := 0) (t := 3) (u0 s)))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, convectiveTrilinDiv (v s) (v s) (u3 s))) := by
    simp_rw [hproj3]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => convTriConst * ‖inclusionVec h0m u₀‖ ^ 2 * max Bu 0) ?_ ?_ intervalIntegrable_const ?_
    · exact Eventually.of_forall fun N => by
        rw [uIoc_of_le ht.1]
        exact aestronglyMeasurable_convectiveTrilinDiv_of_ae ht.1
          ((hv.aestronglyMeasurable ht.1).mono_set Ioc_subset_Icc_self)
          ((galerkinProj N 3).continuous.comp_continuousOn
            ((inclusionVec h3m).continuous.comp_continuousOn (hu.continuousOn.mono (Icc_subset_Icc_right ht.2))))
          (fun s _ => isDivFree_galerkinProj N 3 (u3 s))
    · exact Eventually.of_forall fun N => ae_of_all _ fun s hs => by
        rw [uIoc_of_le ht.1] at hs
        calc |convectiveTrilinDiv (v s) (v s) (galerkinProj N 3 (u3 s))|
            ≤ convTriConst * ‖v s‖ * ‖v s‖ * ‖galerkinProj N 3 (u3 s)‖ :=
              abs_convectiveTrilinDiv_le _ _ _
          _ ≤ convTriConst * ‖inclusionVec h0m u₀‖ * ‖inclusionVec h0m u₀‖ * max Bu 0 := by
              have hc : 0 ≤ convTriConst := convTriConst_nonneg
              exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hvb s hs.1.le) hc)
                (hvb s hs.1.le) (norm_nonneg _) (by positivity))
                ((norm_galerkinProj_le N 3 (u3 s)).trans
                  ((hBu s ⟨hs.1.le, hs.2.trans ht.2⟩).trans (le_max_left _ _)))
                (norm_nonneg _) (by positivity)
          _ = convTriConst * ‖inclusionVec h0m u₀‖ ^ 2 * max Bu 0 := by ring
    · exact ae_of_all _ fun s hs => by
        rw [uIoc_of_le ht.1] at hs
        have hlim3 := tendsto_galerkinProj (isDivFree_inclusionVec h3m (hu.isDivFree s ⟨hs.1.le, hs.2.trans ht.2⟩))
        rw [Metric.tendsto_atTop]; intro ε hε
        have hcb : Tendsto (fun N => convTriConst * ‖v s‖ ^ 2 * ‖galerkinProj N 3 (u3 s) - u3 s‖)
            atTop (𝓝 0) := by
          simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hlim3).const_mul (convTriConst * ‖v s‖ ^ 2)
        obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hcb ε hε
        refine ⟨N₀, fun N hN => ?_⟩
        rw [Real.dist_eq, ← convectiveTrilinDiv_sub_right]
        have h1 := hN₀ N hN
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := convTriConst_nonneg; positivity)] at h1
        have h2 := abs_convectiveTrilinDiv_le (v s) (v s) (galerkinProj N 3 (u3 s) - u3 s)
        refine lt_of_le_of_lt ?_ h1
        dsimp only [convTriConst] at *
        linarith [h2, mul_assoc (9 * sobolevEmbedConst 3 2) (‖v s‖ ^ 2) ‖galerkinProj N 3 (u3 s) - u3 s‖]
  have hsum_lim := ((((hbd_0.sub hbd_init).add (hbd_lap.const_mul ν)).add hbd_conv1).add
    (hbd_lap.const_mul ν)).add hbd_conv2
  have hlim_eq := tendsto_nhds_unique hsum_lim
    (tendsto_const_nhds.congr fun N => (weak_strong_hN hν hT hu hv ht N).symm)
  have hi1 : IntervalIntegrable (fun s =>
      (⟪v s, inclusionVec h0m1 (lerayConvHm m hm (u s) (u s))⟫_ℂ).re) volume 0 t := by
    have hcm := (inclusionVec h0m1).continuous.comp_continuousOn
      ((((lerayConvHm m hm).continuous.comp_continuousOn hu.continuousOn).clm_apply
        hu.continuousOn).mono (Icc_subset_Icc_right ht.2))
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := ‖inclusionVec h0m u₀‖ * max Bconv 0))
      (by rw [uIoc_of_le ht.1]
          exact Complex.continuous_re.comp_aestronglyMeasurable
            (((hv.aestronglyMeasurable ht.1).mono_set Ioc_subset_Icc_self).inner
              ((hcm.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self))) ?_
    rw [uIoc_of_le ht.1]; filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul (hvb s hs.1.le) ((hBconv s ⟨hs.1.le, hs.2.trans ht.2⟩).trans (le_max_left _ _))
        (norm_nonneg _) (norm_nonneg _)))
  have hi2 : IntervalIntegrable (fun s => convectiveTrilinDiv (v s) (v s) (u3 s)) volume 0 t := by
    refine IntervalIntegrable.mono_fun'
      (intervalIntegrable_const (c := convTriConst * ‖inclusionVec h0m u₀‖ ^ 2 * max Bu 0))
      (by rw [uIoc_of_le ht.1]
          exact aestronglyMeasurable_convectiveTrilinDiv_of_ae ht.1
            ((hv.aestronglyMeasurable ht.1).mono_set Ioc_subset_Icc_self)
            ((inclusionVec h3m).continuous.comp_continuousOn (hu.continuousOn.mono (Icc_subset_Icc_right ht.2)))
            (fun s hs => isDivFree_inclusionVec h3m (hu.isDivFree s ⟨hs.1, hs.2.trans ht.2⟩))) ?_
    rw [uIoc_of_le ht.1]; filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    calc |convectiveTrilinDiv (v s) (v s) (u3 s)|
        ≤ convTriConst * ‖v s‖ * ‖v s‖ * ‖u3 s‖ := abs_convectiveTrilinDiv_le _ _ _
      _ ≤ convTriConst * ‖inclusionVec h0m u₀‖ * ‖inclusionVec h0m u₀‖ * max Bu 0 := by
          have hc : 0 ≤ convTriConst := convTriConst_nonneg
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hvb s hs.1.le) hc)
            (hvb s hs.1.le) (norm_nonneg _) (by positivity))
            ((hBu s ⟨hs.1.le, hs.2.trans ht.2⟩).trans (le_max_left _ _))
            (norm_nonneg _) (by positivity)
      _ = convTriConst * ‖inclusionVec h0m u₀‖ ^ 2 * max Bu 0 := by ring
  have hadd_conv := (intervalIntegral.integral_add hi1 hi2).symm
  linarith [hlim_eq, hadd_conv]

private theorem weak_strong_conv_id {m : ℕ} (hm : 3 ≤ m)
    {u : PeriodicSobolevVec 3 m} (hu_real : IsRealVec u) (hu_div : IsDivFree u)
    {v : PeriodicSobolevVec 3 0} (hv_real : IsRealVec v) (hv_div : IsDivFree v) :
    let h0m : (0 : ℝ) ≤ m := by positivity
    let h3m : (3 : ℝ) ≤ m := by exact_mod_cast hm
    let h0m1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
    (⟪v, inclusionVec h0m1 (lerayConvHm m hm u u)⟫_ℂ).re +
        convectiveTrilinDiv v v (inclusionVec h3m u) =
      convectiveTrilinDiv (v - inclusionVec h0m u) (v - inclusionVec h0m u) (inclusionVec h3m u) := by
  intro h0m h3m h0m1
  set u0 : PeriodicSobolevVec 3 0 := inclusionVec h0m u
  set u3 : PeriodicSobolevVec 3 3 := inclusionVec h3m u
  have hdu : IsDivFree u0 := isDivFree_inclusionVec h0m hu_div
  have hru : IsRealVec u3 := isRealVec_inclusionVec h3m hu_real
  have hb_eq : (⟪v, inclusionVec h0m1 (lerayConvHm m hm u u)⟫_ℂ).re =
      -convectiveTrilinDiv u0 v u3 := by
    have hlim_v : Tendsto (fun N : ℕ => galerkinProj N 0 v) atTop (𝓝 v) := tendsto_galerkinProj hv_div
    have hlim_v3 : ∀ N : ℕ,
        (⟪galerkinProj N 0 v, inclusionVec h0m1 (lerayConvHm m hm u u)⟫_ℂ).re =
          -convectiveTrilinDiv u0 (galerkinProj N 0 v) u3 := fun N => by
      let φN : PeriodicSobolevVec 3 3 := galerkinLift N (s := 0) (t := 3) v
      have hφN_inc : inclusionVec (by norm_num : (0 : ℝ) ≤ 3) φN = galerkinProj N 0 v :=
        PiLp.ext fun i => PeriodicSobolev.ext_coeff fun k => by
          simp [φN, coeff_galerkinLift, coeff_galerkinProj]
      have hL : (⟪galerkinProj N 0 v, inclusionVec h0m1 (lerayConvHm m hm u u)⟫_ℂ).re =
          convectiveTrilinDiv u0 u0 φN := by
        rw [← hφN_inc]
        exact re_inner_lerayConvHm_right_eq_convectiveTrilinDiv hm u u (isDivFree_galerkinLift N v)
      have hu0_eq : u0 = inclusionVec (by norm_num : (0 : ℝ) ≤ 3) u3 := by
        simp only [u0, u3, inclusionVec_comp]
      rw [hL]
      nth_rw 2 [hu0_eq]
      rw [convectiveTrilinDiv_skew hdu hru (isRealVec_galerkinLift N hv_real), hφN_inc]
    have hL_t : Tendsto (fun N : ℕ => (⟪galerkinProj N 0 v,
        inclusionVec h0m1 (lerayConvHm m hm u u)⟫_ℂ).re)
        atTop (𝓝 (⟪v, inclusionVec h0m1 (lerayConvHm m hm u u)⟫_ℂ).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp
        ((continuous_inner (𝕜 := ℂ)).continuousAt.tendsto.comp
          (hlim_v.prodMk_nhds (tendsto_const_nhds (x := inclusionVec h0m1 (lerayConvHm m hm u u)))))
    have hR_t : Tendsto (fun N : ℕ => -convectiveTrilinDiv u0 (galerkinProj N 0 v) u3)
        atTop (𝓝 (-convectiveTrilinDiv u0 v u3)) := by
      refine Tendsto.neg ?_
      rw [Metric.tendsto_atTop]; intro ε hε
      have hcb : Tendsto (fun N => convTriConst * ‖u0‖ * ‖u3‖ * ‖galerkinProj N 0 v - v‖)
          atTop (𝓝 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hlim_v).const_mul (convTriConst * ‖u0‖ * ‖u3‖)
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hcb ε hε
      refine ⟨N₀, fun N hN => ?_⟩
      rw [Real.dist_eq, ← convectiveTrilinDiv_sub_mid]
      have h1 := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := convTriConst_nonneg; positivity)] at h1
      have h2 := abs_convectiveTrilinDiv_le u0 (galerkinProj N 0 v - v) u3
      refine lt_of_le_of_lt ?_ h1
      dsimp only [convTriConst] at *
      nlinarith [h2, convTriConst_nonneg, norm_nonneg u0, norm_nonneg u3, norm_nonneg (galerkinProj N 0 v - v)]
    exact tendsto_nhds_unique hL_t (hR_t.congr fun N => (hlim_v3 N).symm)
  have hbilin : convectiveTrilinDiv (v - u0) (v - u0) u3 =
      convectiveTrilinDiv v v u3 - convectiveTrilinDiv v u0 u3 -
        convectiveTrilinDiv u0 v u3 + convectiveTrilinDiv u0 u0 u3 := by
    rw [convectiveTrilinDiv_sub_left, convectiveTrilinDiv_sub_mid, convectiveTrilinDiv_sub_mid]
    ring
  have hzero1 : convectiveTrilinDiv v u0 u3 = 0 := by
    have hu0_eq : u0 = inclusionVec (by norm_num : (0 : ℝ) ≤ 3) u3 := by
      simp only [u0, u3, inclusionVec_comp]
    rw [hu0_eq]
    exact convectiveTrilinDiv_self_eq_zero hv_div hru
  have hzero2 : convectiveTrilinDiv u0 u0 u3 = 0 := by
    have hu0_eq : u0 = inclusionVec (by norm_num : (0 : ℝ) ≤ 3) u3 := by
      simp only [u0, u3, inclusionVec_comp]
    nth_rw 2 [hu0_eq]
    exact convectiveTrilinDiv_self_eq_zero hdu hru
  linarith [hb_eq, hbilin, hzero1, hzero2]

private theorem weak_strong_grad_pt {m : ℕ} (hm : 3 ≤ m)
    {u : PeriodicSobolevVec 3 m} {v : PeriodicSobolevVec 3 0} (hfin : HasFiniteGradNorm v) :
    let h0m : (0 : ℝ) ≤ m := by positivity
    let h3m : (3 : ℝ) ≤ m := by exact_mod_cast hm
    0 ≤ gradNormSq v + gradNormSq (inclusionVec h0m u) -
      2 * (⟪v, inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (negLaplacianH3 (inclusionVec h3m u))⟫_ℂ).re := by
  intro h0m h3m
  have h1m : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  let v1 := h1Lift v hfin
  let u1 := inclusionVec h1m u
  let u0 := inclusionVec h0m u
  let u3 := inclusionVec h3m u
  have hsub_nn : 0 ≤ gradNormSq (v - u0) := gradNormSq_nonneg _
  have h1 : gradNormSq (v - u0) =
      ∑ i : Fin 3, ∑ j : Fin 3, ‖partialDerivH1 j (v1 i - u1 i)‖ ^ 2 := by
    have hv_inc : inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (v1 - u1) = v - u0 := by
      rw [map_sub, inclusionVec_h1Lift]; simp only [u1, u0, inclusionVec_comp]
    simpa only [hv_inc, PiLp.sub_apply] using gradNormSq_eq_sum_partialDeriv (v1 - u1)
  have h2 : gradNormSq v = ∑ i : Fin 3, ∑ j : Fin 3, ‖partialDerivH1 j (v1 i)‖ ^ 2 := by
    have h := gradNormSq_eq_sum_partialDeriv v1
    rwa [show inclusionVec _ v1 = v from inclusionVec_h1Lift v hfin] at h
  have h3 : gradNormSq u0 = ∑ i : Fin 3, ∑ j : Fin 3, ‖partialDerivH1 j (u1 i)‖ ^ 2 := by
    simpa only [u1, u0, inclusionVec_comp] using gradNormSq_eq_sum_partialDeriv u1
  have h4 : (⟪v, inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (negLaplacianH3 u3)⟫_ℂ).re =
      ∑ i : Fin 3, ∑ j : Fin 3, (⟪partialDerivH1 j (v1 i), partialDerivH1 j (u1 i)⟫_ℂ).re := by
    have hL : (⟪v, inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (negLaplacianH3 u3)⟫_ℂ).re =
        (∑ i : Fin 3, ∑' k : Fin 3 → ℤ,
          ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) * conj ((v1 i).coeff k) * (u1 i).coeff k).re := by
      congr 1; rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [PeriodicSobolev.inner_eq_tsum]; refine tsum_congr fun k => ?_
      have hvc : (v i).coeff k = (v1 i).coeff k := by
        rw [← inclusionVec_h1Lift v hfin, coeff_inclusionVec]
      simp [hvc, coeff_negLaplacianH3, u1, u3]; ring
    have hR : ∑ i : Fin 3, ∑ j : Fin 3, (⟪partialDerivH1 j (v1 i), partialDerivH1 j (u1 i)⟫_ℂ).re =
        (∑ i : Fin 3, ∑' k : Fin 3 → ℤ,
          ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) * conj ((v1 i).coeff k) * (u1 i).coeff k).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.re_sum]; congr 1
      have hsum_j : ∀ j : Fin 3,
          HasSum (fun k : Fin 3 → ℤ =>
            ((torusFreq k j ^ 2 : ℝ) : ℂ) * conj ((v1 i).coeff k) * (u1 i).coeff k)
            ⟪partialDerivH1 j (v1 i), partialDerivH1 j (u1 i)⟫_ℂ := fun j =>
        (PeriodicSobolev.hasSum_inner_eq (partialDerivH1 j (v1 i)) (partialDerivH1 j (u1 i))).congr_fun fun k => by
          simp only [Real.rpow_zero, Complex.ofReal_one, one_mul, coeff_partialDerivH1,
            map_mul, Complex.conj_I, Complex.conj_ofReal]
          simp only [Complex.ofReal_pow]; ring_nf; simp only [Complex.I_sq]; ring
      rw [← (hasSum_sum fun j _ => hsum_j j).tsum_eq]
      refine tsum_congr fun k => ?_
      have hsq : ∑ j : Fin 3, ((torusFreq k j ^ 2 : ℝ) : ℂ) = ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sum, norm_torusFreq_sq]
        simp only [torusFreq_apply]
      rw [← Finset.sum_mul, ← Finset.sum_mul, hsq]
    rw [hL, hR]
  let _inst0 : InnerProductSpace ℝ (PeriodicSobolev 3 0) := InnerProductSpace.rclikeToReal ℂ _
  have hstep : ∀ i j : Fin 3, ‖partialDerivH1 j (v1 i - u1 i)‖ ^ 2 =
      ‖partialDerivH1 j (v1 i)‖ ^ 2 + ‖partialDerivH1 j (u1 i)‖ ^ 2 -
        2 * (⟪partialDerivH1 j (v1 i), partialDerivH1 j (u1 i)⟫_ℂ).re := fun i j => by
    rw [map_sub, @norm_sub_sq ℝ (PeriodicSobolev 3 0) _ _]
    change _ - 2 * (⟪partialDerivH1 j (v1 i), partialDerivH1 j (u1 i)⟫_ℂ).re + _ = _
    ring
  have hstep' : ∑ i : Fin 3, ∑ j : Fin 3, ‖partialDerivH1 j (v1 i - u1 i)‖ ^ 2 =
      ∑ i : Fin 3, ∑ j : Fin 3, ‖partialDerivH1 j (v1 i)‖ ^ 2 +
        ∑ i : Fin 3, ∑ j : Fin 3, ‖partialDerivH1 j (u1 i)‖ ^ 2 -
        2 * ∑ i : Fin 3, ∑ j : Fin 3, (⟪partialDerivH1 j (v1 i), partialDerivH1 j (u1 i)⟫_ℂ).re := by
    calc ∑ i : Fin 3, ∑ j : Fin 3, ‖partialDerivH1 j (v1 i - u1 i)‖ ^ 2
        = ∑ i : Fin 3, ∑ j : Fin 3,
            (‖partialDerivH1 j (v1 i)‖ ^ 2 + ‖partialDerivH1 j (u1 i)‖ ^ 2 -
              2 * (⟪partialDerivH1 j (v1 i), partialDerivH1 j (u1 i)⟫_ℂ).re) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hstep i j
      _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1, hstep', ← h2, ← h3, ← h4] at hsub_nn
  exact hsub_nn

private theorem weak_strong_grad_int_nn {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m} {T : ℝ}
    {u : ℝ → PeriodicSobolevVec 3 m} (hu : IsStrongSolution ν u₀ hm T u)
    {v : ℝ → PeriodicSobolevVec 3 0}
    (hv : IsLerayHopfWeakSolution ν (inclusionVec (Nat.cast_nonneg m) u₀) v)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 ≤ (∫ s in (0 : ℝ)..t, gradNormSq (v s)) +
      (∫ s in (0 : ℝ)..t, gradNormSq (inclusionVec (Nat.cast_nonneg m) (u s))) -
      2 * (∫ s in (0 : ℝ)..t,
        (⟪v s, inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (negLaplacianH3 (inclusionVec (by exact_mod_cast hm : (3 : ℝ) ≤ m) (u s)))⟫_ℂ).re) := by
  have h0m : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3m : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h1m : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hiv := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hv.integrable_gradNormSq t ht.1)
  have hiu : IntervalIntegrable (fun s => gradNormSq (inclusionVec h0m (u s))) volume 0 t := by
    have heq : EqOn (fun s => gradNormSq (inclusionVec h0m (u s)))
        (fun s => ∑ i : Fin 3, ∑ j : Fin 3, ‖partialDerivH1 j (inclusionVec h1m (u s) i)‖ ^ 2)
        (Icc 0 t) := fun s _ => by
          simpa only [inclusionVec_comp] using gradNormSq_eq_sum_partialDeriv (inclusionVec h1m (u s))
    exact (ContinuousOn.congr (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((partialDerivH1 j).continuous.comp_continuousOn
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 => PeriodicSobolev 3 1) i).comp_continuousOn
          ((inclusionVec h1m).continuous.comp_continuousOn (hu.continuousOn.mono (Icc_subset_Icc_right ht.2))))).norm.pow 2)
      heq).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hcm := (((inclusionVec (by norm_num : (0 : ℝ) ≤ 1)).comp negLaplacianH3).comp
    (inclusionVec h3m)).continuous.comp_continuousOn (hu.continuousOn.mono (Icc_subset_Icc_right ht.2))
  obtain ⟨Bl, hBl⟩ := isCompact_Icc.exists_bound_of_continuousOn hcm
  have hic : IntervalIntegrable (fun s =>
      (⟪v s, inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (negLaplacianH3 (inclusionVec h3m (u s)))⟫_ℂ).re) volume 0 t := by
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := ‖inclusionVec h0m u₀‖ * max Bl 0))
      (by rw [uIoc_of_le ht.1]
          exact Complex.continuous_re.comp_aestronglyMeasurable
            (((hv.aestronglyMeasurable ht.1).mono_set Ioc_subset_Icc_self).inner
              ((hcm.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self))) ?_
    rw [uIoc_of_le ht.1]; filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul (weak_strong_v_norm_le hν hv hs.1.le)
        ((hBl s (Ioc_subset_Icc_self hs)).trans (le_max_left _ _)) (norm_nonneg _) (norm_nonneg _)))
  rw [← intervalIntegral.integral_add hiv hiu,
      ← intervalIntegral.integral_const_mul (a := 0) (b := t) (μ := volume) 2,
      ← intervalIntegral.integral_sub (hiv.add hiu) (hic.const_mul 2)]
  rw [intervalIntegral.integral_of_le ht.1]
  refine MeasureTheory.integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
    (hv.ae_hasFiniteGradNorm t ht.1)] with s hfin
  exact weak_strong_grad_pt hm hfin

/-- **Weak–strong uniqueness (Serrin–Prodi)**: if `u` is a strong `H^m` solution (`m ≥ 3`) on
`[0, T]` and `v` is *any* Leray–Hopf weak solution with the same initial datum, then
`v t = inclusionVec _ (u t)` for every `t ∈ [0, T]`. -/
theorem weak_strong_uniqueness {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → PeriodicSobolevVec 3 m} (hu : IsStrongSolution ν u₀ hm T u)
    {v : ℝ → PeriodicSobolevVec 3 0}
    (hv : IsLerayHopfWeakSolution ν (inclusionVec (by positivity : (0 : ℝ) ≤ m) u₀) v) :
    ∀ t ∈ Icc 0 T, v t = inclusionVec (by positivity : (0 : ℝ) ≤ m) (u t) := by
  have h0m : (0 : ℝ) ≤ m := by positivity
  have h1m : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have h3m : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h0m1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  let u0 : ℝ → PeriodicSobolevVec 3 0 := fun s => inclusionVec h0m (u s)
  let u3 : ℝ → PeriodicSobolevVec 3 3 := fun s => inclusionVec h3m (u s)
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_gradInfNorm (by norm_num : (5 : ℝ) < 2 * 3)).comp_continuousOn
      ((inclusionVec h3m).continuous.comp_continuousOn hu.continuousOn))
  obtain ⟨Bu0, hBu0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((inclusionVec h0m).continuous.comp_continuousOn hu.continuousOn)
  have hgron : ∀ t ∈ Icc 0 T,
      ‖v t - u0 t‖ ^ 2 ≤ (6 * max G 0) * ∫ s in (0 : ℝ)..t, ‖v s - u0 s‖ ^ 2 := by
    intro t ht
    have hen_v := hv.energy_ineq t ht.1
    have hen_u := hu.energy_eq hν hT ht
    have hcr := weak_strong_cross_eq hν hT hu hv ht
    have hnorm_diff : ‖v t - u0 t‖ ^ 2 = ‖v t‖ ^ 2 + ‖u0 t‖ ^ 2 - 2 * (⟪v t, u0 t⟫_ℂ).re := by
      let _inst : InnerProductSpace ℝ (PeriodicSobolevVec 3 0) := InnerProductSpace.rclikeToReal ℂ _
      rw [@norm_sub_sq ℝ (PeriodicSobolevVec 3 0) _ _]
      change _ - 2 * (⟪v t, u0 t⟫_ℂ).re + _ = _
      ring
    have hgrad_int_nn := weak_strong_grad_int_nn hν hu hv ht
    have hw_meas : AEStronglyMeasurable (fun s => v s - u0 s) (volume.restrict (Ioc 0 t)) :=
      ((hv.aestronglyMeasurable ht.1).mono_set Ioc_subset_Icc_self).sub
        ((((inclusionVec h0m).continuous.comp_continuousOn
          (hu.continuousOn.mono (Icc_subset_Icc_right ht.2))).aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self)
    have hw_int : IntervalIntegrable (fun s => ‖v s - u0 s‖ ^ 2) volume 0 t := by
      refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (‖inclusionVec h0m u₀‖ + max Bu0 0) ^ 2))
        (by rw [uIoc_of_le ht.1]; exact hw_meas.norm.pow 2) ?_
      rw [uIoc_of_le ht.1]; filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (weak_strong_v_norm_le hν hv hs.1.le)
          ((hBu0 s ⟨hs.1.le, hs.2.trans ht.2⟩).trans (le_max_left _ _)))) 2
    have hpt_bd : ∀ s ∈ Ioc 0 t,
        |convectiveTrilinDiv (v s - u0 s) (v s - u0 s) (u3 s)| ≤ 3 * max G 0 * ‖v s - u0 s‖ ^ 2 :=
      fun s hs => by
        have h1 := abs_convectiveTrilinDiv_self_gradInfNorm_le (w := v s - u0 s) (u := u3 s)
          (fun i k => by
            rw [PiLp.sub_apply, PeriodicSobolev.coeff_sub, PeriodicSobolev.coeff_sub, map_sub,
                hv.isReal s hs.1.le i k,
                isRealVec_inclusionVec h0m (hu.isReal s ⟨hs.1.le, hs.2.trans ht.2⟩) i k])
          (isRealVec_inclusionVec h3m (hu.isReal s ⟨hs.1.le, hs.2.trans ht.2⟩))
        have h2 : gradInfNorm (by norm_num : (5 : ℝ) < 2 * 3) (u3 s) ≤ max G 0 := by
          have hb := hG s ⟨hs.1.le, hs.2.trans ht.2⟩
          simp only [Function.comp_apply, Real.norm_eq_abs] at hb
          exact (le_abs_self _).trans (hb.trans (le_max_left _ _))
        exact h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2 (by norm_num)) (sq_nonneg _))
    have hconv_bd : ∫ s in (0 : ℝ)..t,
        ((⟪v s, inclusionVec h0m1 (lerayConvHm m hm (u s) (u s))⟫_ℂ).re +
          convectiveTrilinDiv (v s) (v s) (u3 s)) ≤
        3 * max G 0 * ∫ s in (0 : ℝ)..t, ‖v s - u0 s‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      have hlhs_int : IntervalIntegrable (fun s =>
          (⟪v s, inclusionVec h0m1 (lerayConvHm m hm (u s) (u s))⟫_ℂ).re +
            convectiveTrilinDiv (v s) (v s) (u3 s)) volume 0 t := by
        refine ((hw_int.const_mul (3 * max G 0)).mono_fun'
          (by rw [uIoc_of_le ht.1]
              exact aestronglyMeasurable_convectiveTrilinDiv_of_ae ht.1 hw_meas
                ((inclusionVec h3m).continuous.comp_continuousOn (hu.continuousOn.mono (Icc_subset_Icc_right ht.2)))
                (fun s hs => isDivFree_inclusionVec h3m (hu.isDivFree s ⟨hs.1, hs.2.trans ht.2⟩)))
          (by rw [uIoc_of_le ht.1]; filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
              exact hpt_bd s hs)).congr fun s hs => by
          rw [uIoc_of_le ht.1] at hs
          exact (weak_strong_conv_id hm (hu.isReal s ⟨hs.1.le, hs.2.trans ht.2⟩)
            (hu.isDivFree s ⟨hs.1.le, hs.2.trans ht.2⟩) (hv.isReal s hs.1.le) (hv.isDivFree s hs.1.le)).symm
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      refine MeasureTheory.integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hlhs_int)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp (hw_int.const_mul _)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [weak_strong_conv_id hm (hu.isReal s ⟨hs.1.le, hs.2.trans ht.2⟩)
        (hu.isDivFree s ⟨hs.1.le, hs.2.trans ht.2⟩) (hv.isReal s hs.1.le) (hv.isDivFree s hs.1.le)]
      exact (le_abs_self _).trans (hpt_bd s hs)
    dsimp only [u0] at hen_u hnorm_diff hgrad_int_nn hconv_bd hcr ⊢
    nlinarith [hen_v, hen_u, hcr, hnorm_diff, hgrad_int_nn, hconv_bd]
  have hzero := eq_zero_of_le_integral hT (by positivity : 0 ≤ (‖inclusionVec h0m u₀‖ + max Bu0 0) ^ 2)
    (by positivity : 0 ≤ 6 * max G 0)
    (y := fun s => ‖v s - u0 s‖ ^ 2)
    (((hv.aestronglyMeasurable hT).sub
      (((inclusionVec h0m).continuous.comp_continuousOn hu.continuousOn).aestronglyMeasurable
        measurableSet_Icc)).norm.pow 2)
    (fun _ _ => sq_nonneg _)
    (fun s hs => pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (weak_strong_v_norm_le hν hv hs.1) ((hBu0 s hs).trans (le_max_left _ _)))) 2)
    hgron
  intro t ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hzero t ht)))

/-- **Uniqueness of strong solutions** in `H^m(𝕋³)³` (`m ≥ 3`) on `[0, T]`. -/
theorem IsStrongSolution.unique {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m} {T : ℝ} (hT : 0 ≤ T)
    {u₁ u₂ : ℝ → PeriodicSobolevVec 3 m}
    (hu₁ : IsStrongSolution ν u₀ hm T u₁) (hu₂ : IsStrongSolution ν u₀ hm T u₂) :
    ∀ t ∈ Icc 0 T, u₁ t = u₂ t := by
  have h0m : (0 : ℝ) ≤ m := by positivity
  have h1m : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have h2m : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  have h3m : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h0m1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  let w : ℝ → PeriodicSobolevVec 3 0 := fun s => inclusionVec h0m (u₁ s - u₂ s)
  let _inst : InnerProductSpace ℝ (PeriodicSobolevVec 3 0) := InnerProductSpace.rclikeToReal ℂ _
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_gradInfNorm (by norm_num : (5 : ℝ) < 2 * 3)).comp_continuousOn
      ((inclusionVec h3m).continuous.comp_continuousOn hu₂.continuousOn))
  have hw_cont : ContinuousOn w (Icc 0 T) :=
    (inclusionVec h0m).continuous.comp_continuousOn (hu₁.continuousOn.sub hu₂.continuousOn)
  have hderiv : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun τ => ‖w τ‖ ^ 2)
        (-2 * ν * gradNormSq (w s) +
          2 * convectiveTrilinDiv (w s) (w s) (inclusionVec h3m (u₂ s))) (Icc 0 T) s := by
    intro s hs
    have hd : HasDerivWithinAt w
        ((-ν • negLaplacianH2 (inclusionVec h2m (u₁ s)) -
            inclusionVec h0m1 (lerayConvHm m hm (u₁ s) (u₁ s))) -
          (-ν • negLaplacianH2 (inclusionVec h2m (u₂ s)) -
            inclusionVec h0m1 (lerayConvHm m hm (u₂ s) (u₂ s)))) (Icc 0 T) s :=
      ((hu₁.hasDerivWithinAt_l2 hν hT s hs).sub (hu₂.hasDerivWithinAt_l2 hν hT s hs)).congr_of_mem
        (fun τ _ => by dsimp only [Pi.sub_apply, w]; rw [map_sub]) hs
    have hn := (hd.inner ℝ hd).congr_of_mem
      (fun τ _ => (@real_inner_self_eq_norm_sq (PeriodicSobolevVec 3 0) _ _ (w τ)).symm) hs
    refine hn.congr_deriv ?_
    set d : PeriodicSobolevVec 3 0 :=
      (-ν • negLaplacianH2 (inclusionVec h2m (u₁ s)) -
          inclusionVec h0m1 (lerayConvHm m hm (u₁ s) (u₁ s))) -
      (-ν • negLaplacianH2 (inclusionVec h2m (u₂ s)) -
          inclusionVec h0m1 (lerayConvHm m hm (u₂ s) (u₂ s)))
    have hsym : (⟪w s, d⟫_ℂ).re + (⟪d, w s⟫_ℂ).re = 2 * (⟪d, w s⟫_ℂ).re := by
      rw [← inner_conj_symm (w s) d, Complex.conj_re]; ring
    change (⟪w s, d⟫_ℂ).re + (⟪d, w s⟫_ℂ).re = _
    rw [hsym]
    have hvisc : (⟪negLaplacianH2 (inclusionVec h2m (u₁ s - u₂ s)), w s⟫_ℂ).re = gradNormSq (w s) := by
      rw [← inner_conj_symm, Complex.conj_re]
      simpa only [w, inclusionVec_comp] using (gradNormSq_eq_re_inner_negLaplacian (inclusionVec h2m (u₁ s - u₂ s))).symm
    have hdiff_div : IsDivFree (u₁ s - u₂ s) := fun k => by
      have : ∑ i : Fin 3, (torusFreq k i : ℂ) * ((u₁ s - u₂ s) i).coeff k =
          (∑ i : Fin 3, (torusFreq k i : ℂ) * (u₁ s i).coeff k) -
          (∑ i : Fin 3, (torusFreq k i : ℂ) * (u₂ s i).coeff k) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [PiLp.sub_apply, PeriodicSobolev.coeff_sub, mul_sub]
      rw [this, hu₁.isDivFree s hs k, hu₂.isDivFree s hs k, sub_self]
    have hpair_eq : ∀ (a b : PeriodicSobolevVec 3 m),
        (⟪inclusionVec h0m1 (lerayConvHm m hm a b), w s⟫_ℂ).re =
          convectiveTrilinDiv (inclusionVec h0m a) (inclusionVec h0m b) (inclusionVec h3m (u₁ s - u₂ s)) :=
      fun a b => by
        have hweq : w s = inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (inclusionVec h3m (u₁ s - u₂ s)) := by
          simp only [w, inclusionVec_comp]
        rw [hweq]
        exact re_inner_lerayConvHm_eq_convectiveTrilinDiv hm a b (isDivFree_inclusionVec h3m hdiff_div)
    have hconv : (⟪inclusionVec h0m1 (lerayConvHm m hm (u₁ s) (u₁ s) - lerayConvHm m hm (u₂ s) (u₂ s)), w s⟫_ℂ).re =
        -convectiveTrilinDiv (w s) (w s) (inclusionVec h3m (u₂ s)) := by
      have hsub : (⟪inclusionVec h0m1 (lerayConvHm m hm (u₁ s) (u₁ s) - lerayConvHm m hm (u₂ s) (u₂ s)), w s⟫_ℂ).re =
          convectiveTrilinDiv (inclusionVec h0m (u₁ s)) (inclusionVec h0m (u₁ s)) (inclusionVec h3m (u₁ s - u₂ s)) -
          convectiveTrilinDiv (inclusionVec h0m (u₂ s)) (inclusionVec h0m (u₂ s)) (inclusionVec h3m (u₁ s - u₂ s)) := by
        rw [map_sub, inner_sub_left, Complex.sub_re, hpair_eq, hpair_eq]
      rw [hsub]
      have hsplit : convectiveTrilinDiv (inclusionVec h0m (u₁ s)) (inclusionVec h0m (u₁ s)) (inclusionVec h3m (u₁ s - u₂ s)) -
          convectiveTrilinDiv (inclusionVec h0m (u₂ s)) (inclusionVec h0m (u₂ s)) (inclusionVec h3m (u₁ s - u₂ s)) =
          convectiveTrilinDiv (inclusionVec h0m (u₁ s)) (w s) (inclusionVec h3m (u₁ s - u₂ s)) +
          convectiveTrilinDiv (w s) (inclusionVec h0m (u₂ s)) (inclusionVec h3m (u₁ s - u₂ s)) := by
        have hw_eq : w s = inclusionVec h0m (u₁ s) - inclusionVec h0m (u₂ s) := by simp [w, map_sub]
        rw [hw_eq, convectiveTrilinDiv_sub_mid, convectiveTrilinDiv_sub_left]; ring
      rw [hsplit]
      have hsub_real : IsRealVec (u₁ s - u₂ s) := fun i k => by
        rw [PiLp.sub_apply, PeriodicSobolev.coeff_sub, PeriodicSobolev.coeff_sub, map_sub,
            hu₁.isReal s hs i k, hu₂.isReal s hs i k]
      have h0 := convectiveTrilinDiv_self_eq_zero (isDivFree_inclusionVec h0m (hu₁.isDivFree s hs))
        (isRealVec_inclusionVec h3m hsub_real)
      have h1 : convectiveTrilinDiv (inclusionVec h0m (u₁ s)) (w s) (inclusionVec h3m (u₁ s - u₂ s)) = 0 := by
        simpa only [w, inclusionVec_comp] using h0
      have hdiff_div : IsDivFree (u₁ s - u₂ s) := fun k => by
        have hsum : ∑ j : Fin 3, (torusFreq k j : ℂ) * (((u₁ s - u₂ s) j).coeff k) =
            ∑ j : Fin 3, (torusFreq k j : ℂ) * ((u₁ s j).coeff k) -
              ∑ j : Fin 3, (torusFreq k j : ℂ) * ((u₂ s j).coeff k) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [PiLp.sub_apply, PeriodicSobolev.coeff_sub, mul_sub]
        rw [hsum, hu₁.isDivFree s hs k, hu₂.isDivFree s hs k, sub_self]
      have hskew := convectiveTrilinDiv_skew (isDivFree_inclusionVec h0m hdiff_div)
        (isRealVec_inclusionVec h3m (hu₂.isReal s hs))
        (isRealVec_inclusionVec h3m hsub_real)
      have h2 : convectiveTrilinDiv (w s) (inclusionVec h0m (u₂ s)) (inclusionVec h3m (u₁ s - u₂ s)) =
          -convectiveTrilinDiv (w s) (w s) (inclusionVec h3m (u₂ s)) := by
        simpa only [w, inclusionVec_comp] using hskew
      rw [h1, h2, zero_add]
    have hd_eq : d = -ν • negLaplacianH2 (inclusionVec h2m (u₁ s - u₂ s)) -
        inclusionVec h0m1 (lerayConvHm m hm (u₁ s) (u₁ s) - lerayConvHm m hm (u₂ s) (u₂ s)) := by
      dsimp only [d]; simp only [map_sub, smul_sub]; abel
    rw [hd_eq, inner_sub_left, Complex.sub_re, hconv]
    have hsm : (⟪-ν • negLaplacianH2 (inclusionVec h2m (u₁ s - u₂ s)), w s⟫_ℂ).re =
        -ν * (⟪negLaplacianH2 (inclusionVec h2m (u₁ s - u₂ s)), w s⟫_ℂ).re := by
      have h1 : ((-ν : ℝ) : ℂ) • negLaplacianH2 (inclusionVec h2m (u₁ s - u₂ s)) =
          -ν • negLaplacianH2 (inclusionVec h2m (u₁ s - u₂ s)) :=
        Complex.coe_smul (-ν) _
      rw [← h1, inner_smul_left, Complex.conj_ofReal, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hsm, hvisc]
    ring
  have hineq : ∀ t ∈ Icc 0 T,
      ‖w t‖ ^ 2 ≤ 0 + ∫ s in (0 : ℝ)..t, (6 * max G 0) * ‖w s‖ ^ 2 := fun t ht => by
    have hg_cont : ContinuousOn (fun s => gradNormSq (w s)) (Icc 0 t) := by
      have heq : EqOn (fun s => gradNormSq (w s))
          (fun s => ∑ i : Fin 3, ∑ j : Fin 3,
            ‖partialDerivH1 j (inclusionVec h1m (u₁ s - u₂ s) i)‖ ^ 2) (Icc 0 t) := fun s _ => by
        simpa only [w, inclusionVec_comp] using gradNormSq_eq_sum_partialDeriv (inclusionVec h1m (u₁ s - u₂ s))
      exact ContinuousOn.congr (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        ((partialDerivH1 j).continuous.comp_continuousOn
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 => PeriodicSobolev 3 1) i).comp_continuousOn
            ((inclusionVec h1m).continuous.comp_continuousOn
              ((hu₁.continuousOn.sub hu₂.continuousOn).mono (Icc_subset_Icc_right ht.2))))).norm.pow 2) heq
    have hc_cont : ContinuousOn (fun s => convectiveTrilinDiv (w s) (w s) (inclusionVec h3m (u₂ s))) (Icc 0 t) := by
      have heq : EqOn (fun s => convectiveTrilinDiv (w s) (w s) (inclusionVec h3m (u₂ s)))
          (fun s => (⟪inclusionVec h0m1 (lerayConvHm m hm (u₁ s - u₂ s) (u₁ s - u₂ s)),
            inclusionVec h0m (u₂ s)⟫_ℂ).re) (Icc 0 t) :=
        fun s hs => by
          dsimp only
          have h := re_inner_lerayConvHm_eq_convectiveTrilinDiv hm (u₁ s - u₂ s) (u₁ s - u₂ s)
            (isDivFree_inclusionVec h3m (hu₂.isDivFree s ⟨hs.1, hs.2.trans ht.2⟩))
          simpa only [w, inclusionVec_comp] using h.symm
      exact (Complex.continuous_re.comp_continuousOn
        (((inclusionVec h0m1).continuous.comp_continuousOn
          (((lerayConvHm m hm).continuous.comp_continuousOn
            ((hu₁.continuousOn.sub hu₂.continuousOn).mono (Icc_subset_Icc_right ht.2))).clm_apply
            ((hu₁.continuousOn.sub hu₂.continuousOn).mono (Icc_subset_Icc_right ht.2)))).inner
          ((inclusionVec h0m).continuous.comp_continuousOn (hu₂.continuousOn.mono (Icc_subset_Icc_right ht.2))))).congr heq
    have hi_g : IntervalIntegrable (fun s => (-2 * ν) * gradNormSq (w s)) volume 0 t :=
      (continuousOn_const.mul hg_cont).intervalIntegrable_of_Icc (μ := volume) ht.1
    have hi_c : IntervalIntegrable (fun s => 2 * convectiveTrilinDiv (w s) (w s) (inclusionVec h3m (u₂ s))) volume 0 t :=
      (continuousOn_const.mul hc_cont).intervalIntegrable_of_Icc (μ := volume) ht.1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (fun s hs => ((hderiv s ⟨hs.1, hs.2.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2)).continuousWithinAt)
      (fun s hs => (hderiv s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
      (hi_g.add hi_c)
    have hw0 : w 0 = 0 := by simp [w, hu₁.init_eq, hu₂.init_eq]
    have hftc' : (-2 * ν) * (∫ s in (0 : ℝ)..t, gradNormSq (w s)) +
        2 * (∫ s in (0 : ℝ)..t, convectiveTrilinDiv (w s) (w s) (inclusionVec h3m (u₂ s))) = ‖w t‖ ^ 2 := by
      have hadd := intervalIntegral.integral_add hi_g hi_c
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hadd
      rw [hw0, norm_zero, zero_pow two_ne_zero, sub_zero] at hftc
      exact hadd.symm.trans hftc
    have hgnn : 0 ≤ ∫ s in (0 : ℝ)..t, gradNormSq (w s) :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ => gradNormSq_nonneg _
    have hcb : 2 * (∫ s in (0 : ℝ)..t, convectiveTrilinDiv (w s) (w s) (inclusionVec h3m (u₂ s))) ≤
        ∫ s in (0 : ℝ)..t, (6 * max G 0) * ‖w s‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht.1
        ((continuousOn_const.mul hc_cont).intervalIntegrable_of_Icc (μ := volume) ht.1)
        ((continuousOn_const.mul ((hw_cont.mono (Icc_subset_Icc_right ht.2)).norm.pow 2)).intervalIntegrable_of_Icc (μ := volume) ht.1)
        fun s hs => by
          have h1 := abs_convectiveTrilinDiv_self_gradInfNorm_le (w := w s) (u := inclusionVec h3m (u₂ s))
            (isRealVec_inclusionVec h0m (fun i k => by
              rw [PiLp.sub_apply, PeriodicSobolev.coeff_sub, PeriodicSobolev.coeff_sub, map_sub,
                  hu₁.isReal s ⟨hs.1, hs.2.trans ht.2⟩ i k,
                  hu₂.isReal s ⟨hs.1, hs.2.trans ht.2⟩ i k]))
            (isRealVec_inclusionVec h3m (hu₂.isReal s ⟨hs.1, hs.2.trans ht.2⟩))
          have h2 : gradInfNorm (by norm_num : (5 : ℝ) < 2 * 3) (inclusionVec h3m (u₂ s)) ≤ max G 0 := by
            have hb := hG s ⟨hs.1, hs.2.trans ht.2⟩
            simp only [Function.comp_apply, Real.norm_eq_abs] at hb
            exact (le_abs_self _).trans (hb.trans (le_max_left _ _))
          nlinarith [le_abs_self (convectiveTrilinDiv (w s) (w s) (inclusionVec h3m (u₂ s))), h1, h2, sq_nonneg ‖w s‖]
    nlinarith [hftc', hgnn, hcb, hν]
  have hgr := gronwall_continuous_le hT (hw_cont.norm.pow 2) continuousOn_const
    (fun _ _ => by positivity) hineq
  intro t ht
  have hw0 : ‖w t‖ ^ 2 = 0 := le_antisymm (by simpa using hgr t ht) (sq_nonneg _)
  have hweq : w t = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hw0)
  apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
  have := congrArg (fun x : PeriodicSobolevVec 3 0 => (x i).coeff k) hweq
  simpa [w, coeff_inclusionVec, PeriodicSobolev.coeff_sub, sub_eq_zero] using this

/-! ## Local Existence of Strong Solutions via Galerkin Limit and `H^m` Grönwall -/

/-- Diagonal compactness extraction: any sequence `v_N : ℝ → H^m` uniformly bounded in `H^m`
and uniformly Lipschitz in `H^0` on `[0, T]` has a subsequence converging uniformly on `[0, T]`
in `H^0` (and hence in `H^r` for every `0 ≤ r < m` by Sobolev interpolation) to a limit
`v : ℝ → H^m` satisfying the same uniform `H^m` bound. -/
private theorem exists_subseq_tendsto_uniform_L2 {m : ℕ} (hm : 1 ≤ m) {T M L : ℝ}
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hL : 0 ≤ L)
    {v : ℕ → ℝ → PeriodicSobolevVec 3 m}
    (hbd : ∀ N t, t ∈ Icc 0 T → ‖v N t‖ ≤ M)
    (hlip : ∀ N s t, s ∈ Icc 0 T → t ∈ Icc 0 T →
      ‖inclusionVec (by positivity : (0 : ℝ) ≤ m) (v N t) -
        inclusionVec (by positivity : (0 : ℝ) ≤ m) (v N s)‖ ≤ L * |t - s|) :
    ∃ (φ : ℕ → ℕ) (w : ℝ → PeriodicSobolevVec 3 m),
      StrictMono φ ∧
      (∀ t ∈ Icc 0 T, ‖w t‖ ≤ M) ∧
      (∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t ∈ Icc 0 T,
        ‖inclusionVec (by positivity : (0 : ℝ) ≤ m) (v (φ n) t) -
          inclusionVec (by positivity : (0 : ℝ) ≤ m) (w t)‖ < ε) := by
  have h0m : (0 : ℝ) ≤ m := by positivity
  -- Compactness of closed `H^m`-ball in `H^0` via finite Fourier cube truncation.
  have hcompact_seq : ∀ (x : ℕ → PeriodicSobolevVec 3 m), (∀ n, ‖x n‖ ≤ M) →
      ∃ (ψ : ℕ → ℕ) (y : PeriodicSobolevVec 3 m), StrictMono ψ ∧ ‖y‖ ≤ M ∧
        Tendsto (fun n => inclusionVec h0m (x (ψ n))) atTop (𝓝 (inclusionVec h0m y)) := by
    intro x hx
    -- Diagonal extraction on countable `(Fin 3 × (Fin 3 → ℤ))`.
    let e0 : (Fin 3 → ℤ) ≃ ℤ × ℤ × ℤ :=
      { toFun := fun k => (k 0, k 1, k 2)
        invFun := fun p => ![p.1, p.2.1, p.2.2]
        left_inv := fun k => by funext i; fin_cases i <;> rfl
        right_inv := fun _ => rfl }
    let d0 : Denumerable (Fin 3 × (ℤ × ℤ × ℤ)) := Denumerable.ofEncodableOfInfinite _
    let e : ℕ ≃ Fin 3 × (Fin 3 → ℤ) :=
      d0.eqv.symm.trans (Equiv.prodCongr (Equiv.refl _) e0.symm)
    have hstep : ∀ (j : ℕ) (σ : ℕ → ℕ),
        ∃ (τ : ℕ → ℕ) (c : ℂ), StrictMono τ ∧
          Tendsto (fun n => (x (σ (τ n)) (e j).1).coeff (e j).2) atTop (𝓝 c) := fun j σ => by
      have hcb : ∀ n, (x (σ n) (e j).1).coeff (e j).2 ∈ Metric.closedBall (0 : ℂ) M := fun n => by
        rw [Metric.mem_closedBall, dist_zero_right]
        have h1 : ‖(x (σ n) (e j).1).coeff (e j).2‖ ^ 2 ≤ ‖x (σ n) (e j).1‖ ^ 2 := by
          rw [PeriodicSobolev.norm_sq_eq_tsum]
          calc ‖(x (σ n) (e j).1).coeff (e j).2‖ ^ 2
              ≤ (1 + ‖torusFreq (e j).2‖ ^ 2) ^ (m : ℝ) * ‖(x (σ n) (e j).1).coeff (e j).2‖ ^ 2 :=
                le_mul_of_one_le_left (sq_nonneg _)
                  (Real.one_le_rpow (one_le_one_add_norm_torusFreq_sq _) h0m)
            _ ≤ _ := (x (σ n) (e j).1).summable_norm_sq.le_tsum (e j).2 (fun _ _ => by positivity)
        exact le_of_sq_le_sq h1 (norm_nonneg _) |>.trans ((PiLp.norm_apply_le _ _).trans (hx _))
      obtain ⟨c, _, τ, hτ, hlim⟩ := (isCompact_closedBall (0 : ℂ) M).tendsto_subseq hcb
      exact ⟨τ, c, hτ, hlim⟩
    let recSeq : ℕ → ℕ → ℕ := Nat.rec id fun j prev => prev ∘ (hstep j prev).choose
    have hrec_succ : ∀ j, recSeq (j + 1) = recSeq j ∘ (hstep j (recSeq j)).choose := fun _ => rfl
    have hmono : ∀ j, StrictMono (recSeq j) := fun j => by
      induction j with
      | zero => exact strictMono_id
      | succ j ih => exact ih.comp (hstep j (recSeq j)).choose_spec.choose_spec.1
    let ψ : ℕ → ℕ := fun n => recSeq n n
    have hψ_mono : StrictMono ψ := fun a b hab => by
      have hsub : ∀ j k, j ≤ k → ∃ τ, StrictMono τ ∧ recSeq k = recSeq j ∘ τ := fun j k hjk => by
        induction hjk with
        | refl => exact ⟨id, strictMono_id, rfl⟩
        | @step m' _ ih =>
          obtain ⟨τ, hτ, heq⟩ := ih
          refine ⟨τ ∘ (hstep m' (recSeq m')).choose, hτ.comp (hstep m' (recSeq m')).choose_spec.choose_spec.1, ?_⟩
          rw [hrec_succ, heq, Function.comp_assoc]
      obtain ⟨τ, hτ, heq⟩ := hsub a b hab.le
      calc recSeq a a < recSeq a b := hmono a hab
        _ ≤ recSeq a (τ b) := (hmono a).monotone (hτ.id_le b)
        _ = recSeq b b := by rw [heq]; rfl
    let coeffLim : Fin 3 → (Fin 3 → ℤ) → ℂ := fun i k =>
      (hstep (e.symm (i, k)) (recSeq (e.symm (i, k)))).choose_spec.choose
    have hlim_all : ∀ i k, Tendsto (fun n => (x (ψ n) i).coeff k) atTop (𝓝 (coeffLim i k)) := by
      intro i k
      set j := e.symm (i, k)
      have hej : e j = (i, k) := e.apply_symm_apply _
      have hsub : ∀ k', j + 1 ≤ k' → ∃ τ, StrictMono τ ∧ recSeq k' = recSeq (j + 1) ∘ τ := fun k' hk' => by
        induction hk' with
        | refl => exact ⟨id, strictMono_id, rfl⟩
        | @step m' _ ih =>
          obtain ⟨τ, hτ, heq⟩ := ih
          refine ⟨τ ∘ (hstep m' (recSeq m')).choose, hτ.comp (hstep m' (recSeq m')).choose_spec.choose_spec.1, ?_⟩
          rw [hrec_succ, heq, Function.comp_assoc]
      have hbase : Tendsto (fun n => (x (recSeq (j + 1) n) i).coeff k) atTop (𝓝 (coeffLim i k)) := by
        have h := (hstep j (recSeq j)).choose_spec.choose_spec.2
        have hgen : ∀ (p : Fin 3 × (Fin 3 → ℤ)), p = e j →
            Tendsto (fun n => (x (recSeq (j + 1) n) p.1).coeff p.2)
              atTop (𝓝 (hstep j (recSeq j)).choose_spec.choose) := by
          rintro _ rfl; exact h
        exact hgen (i, k) hej.symm
      have hle_ev : ∀ᶠ n in atTop, ∃ m' ≥ n, ψ n = recSeq (j + 1) m' :=
        eventually_atTop.mpr ⟨j + 1, fun n hn => by
          obtain ⟨τ, hτ, heq⟩ := hsub n hn
          exact ⟨τ n, hτ.id_le n, by dsimp only [ψ]; rw [heq]; rfl⟩⟩
      rw [Metric.tendsto_atTop] at hbase ⊢
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := hbase ε hε
      refine ⟨max N₀ (j + 1), fun n hn => ?_⟩
      obtain ⟨τ, hτ, heq⟩ := hsub n (le_of_max_le_right hn)
      have hm' : N₀ ≤ τ n := (le_of_max_le_left hn).trans (hτ.id_le n)
      have := hN₀ (τ n) hm'
      simpa [ψ, heq] using this
    -- Fatou on finite sums yields `y ∈ H^m` with `‖y‖ ≤ M`.
    have hfin_bd : ∀ (S : Finset (Fin 3 → ℤ)),
        ∑ i : Fin 3, ∑ k ∈ S, (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) * ‖coeffLim i k‖ ^ 2 ≤ M ^ 2 := fun S => by
      have hlim_S : Tendsto (fun n => ∑ i : Fin 3, ∑ k ∈ S,
          (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) * ‖(x (ψ n) i).coeff k‖ ^ 2) atTop
          (𝓝 (∑ i : Fin 3, ∑ k ∈ S, (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) * ‖coeffLim i k‖ ^ 2)) :=
        tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ =>
          ((hlim_all i k).norm.pow 2).const_mul _
      exact le_of_tendsto hlim_S (Eventually.of_forall fun n =>
        calc _ ≤ ∑ i : Fin 3, ‖x (ψ n) i‖ ^ 2 := Finset.sum_le_sum fun i _ => by
              rw [PeriodicSobolev.norm_sq_eq_tsum]
              exact (x (ψ n) i).summable_norm_sq.sum_le_tsum S (fun _ _ => by positivity)
          _ = ‖x (ψ n)‖ ^ 2 := (PiLp.norm_sq_eq_of_L2 _ _).symm
          _ ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hx _) 2)
    have hsum_i : ∀ i : Fin 3, Summable fun k : Fin 3 → ℤ =>
        (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) * ‖coeffLim i k‖ ^ 2 := fun i =>
      summable_of_sum_le (fun _ => by positivity) fun S =>
        (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i)).trans (hfin_bd S)
    let y : PeriodicSobolevVec 3 m := WithLp.toLp 2 fun i : Fin 3 =>
      PeriodicSobolev.ofCoeff (m : ℝ) (coeffLim i) ((PeriodicSobolev.memℓp_weighted_iff (m : ℝ) _).mpr (hsum_i i))
    have hy_bd : ‖y‖ ≤ M := by
      refine le_of_sq_le_sq ?_ hM
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ i : Fin 3, ‖y i‖ ^ 2
          = ∑' k : Fin 3 → ℤ, ∑ i : Fin 3, (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) * ‖coeffLim i k‖ ^ 2 := by
            dsimp only [y]
            simp_rw [PeriodicSobolev.norm_sq_eq_tsum, PeriodicSobolev.coeff_ofCoeff]
            exact (Summable.tsum_finsetSum fun i _ => hsum_i i).symm
        _ ≤ M ^ 2 := Real.tsum_le_of_sum_le (fun _ => Finset.sum_nonneg fun _ _ => by positivity) fun S => by
            rw [Finset.sum_comm]; exact hfin_bd S
    have hlim_L2 : Tendsto (fun n => inclusionVec h0m (x (ψ n))) atTop (𝓝 (inclusionVec h0m y)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      rw [Metric.tendsto_atTop]; intro ε hε
      let R : ℕ := ⌈4 * M / ε⌉₊ + 1
      have htail_bd : ∀ (z : PeriodicSobolevVec 3 m), ‖z‖ ≤ M →
          ∑ i : Fin 3, ∑' k : ↥((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ),
            ‖(z i).coeff (k : Fin 3 → ℤ)‖ ^ 2 ≤ (ε / 4) ^ 2 := fun z hz => by
        have h1 : (4 * M / ε) ≤ (R : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
        have hw_ge : ∀ k ∈ ((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ),
            (4 * M / ε) ^ 2 ≤ (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) := fun k hk => by
          simp only [mem_compl_iff, Finset.mem_coe, mem_freqCube_iff, not_forall, not_le] at hk
          obtain ⟨j, hj⟩ := hk
          have hR_le : (R : ℝ) ≤ |(k j : ℝ)| := by exact_mod_cast hj.le
          have htf : (R : ℝ) ^ 2 ≤ ‖torusFreq k‖ ^ 2 := by
            rw [norm_torusFreq_sq]
            have hsingle := Finset.single_le_sum (f := fun i => (torusFreq k i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
            simp only [torusFreq_apply] at hsingle
            have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
            have hkj : (R : ℝ) ≤ |2 * Real.pi * (k j : ℝ)| := by
              rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
              exact hR_le.trans (le_mul_of_one_le_left (abs_nonneg _) hpi)
            have hsqk : (R : ℝ) ^ 2 ≤ (2 * Real.pi * (k j : ℝ)) ^ 2 := by
              have := pow_le_pow_left₀ (by positivity) hkj 2
              rwa [sq_abs] at this
            exact hsqk.trans hsingle
          calc (4 * M / ε) ^ 2 ≤ (R : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
            _ ≤ 1 + ‖torusFreq k‖ ^ 2 := by linarith
            _ ≤ (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) := by
                have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
                simpa using Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm_torusFreq_sq k) hm1
        by_cases hM0 : M = 0
        · have hz0 : z = 0 := norm_eq_zero.mp (le_antisymm (hz.trans_eq hM0) (norm_nonneg _))
          simp [hz0]; positivity
        · have hM_pos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
          have hinv : (4 * M / ε) ^ 2 *
              ∑ i : Fin 3, ∑' k : ↥((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ),
                ‖(z i).coeff (k : Fin 3 → ℤ)‖ ^ 2 ≤ M ^ 2 := by
            rw [Finset.mul_sum]
            calc ∑ i : Fin 3, (4 * M / ε) ^ 2 * ∑' k : ↥((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ),
                    ‖(z i).coeff (k : Fin 3 → ℤ)‖ ^ 2
                ≤ ∑ i : Fin 3, ∑' k : ↥((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ),
                    (1 + ‖torusFreq (k : Fin 3 → ℤ)‖ ^ 2) ^ (m : ℝ) * ‖(z i).coeff (k : Fin 3 → ℤ)‖ ^ 2 := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  rw [← tsum_mul_left]
                  refine Summable.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_right (hw_ge k k.2) (sq_nonneg _))
                    ((inclusionVec h0m z i).summable_norm_sq.subtype _ |>.congr (fun k => by simp) |>.mul_left _)
                    ((z i).summable_norm_sq.subtype _)
              _ ≤ ∑ i : Fin 3, ‖z i‖ ^ 2 := Finset.sum_le_sum fun i _ => by
                  rw [PeriodicSobolev.norm_sq_eq_tsum]
                  have hsp := (z i).summable_norm_sq.sum_add_tsum_compl (s := freqCube 3 R)
                  have hnn : 0 ≤ ∑ k ∈ freqCube 3 R, (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) * ‖(z i).coeff k‖ ^ 2 :=
                    Finset.sum_nonneg fun k _ => mul_nonneg (Real.rpow_nonneg (one_add_norm_torusFreq_sq_pos k).le _) (sq_nonneg _)
                  linarith
              _ = ‖z‖ ^ 2 := (PiLp.norm_sq_eq_of_L2 _ _).symm
              _ ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
          have hpos : 0 < (4 * M / ε) ^ 2 := by positivity
          calc _ ≤ M ^ 2 / (4 * M / ε) ^ 2 := (le_div_iff₀' hpos).mpr hinv
            _ = (ε / 4) ^ 2 := by field_simp [hM_pos.ne', hε.ne']
      have hhead_lim : Tendsto (fun n => ∑ i : Fin 3, ∑ k ∈ freqCube 3 R,
          ‖(x (ψ n) i).coeff k - (y i).coeff k‖ ^ 2) atTop (𝓝 0) := by
        have h := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum (freqCube 3 R) fun k _ =>
          ((hlim_all i k).sub_const (coeffLim i k)).norm.pow 2
        simpa [PeriodicSobolev.coeff_ofCoeff, y] using h
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hhead_lim (ε ^ 2 / 4) (by positivity)
      refine ⟨N₀, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      have hsq : ‖inclusionVec h0m (x (ψ n)) - inclusionVec h0m y‖ ^ 2 < ε ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have hsplit : ∀ i : Fin 3,
            ‖inclusionVec h0m (x (ψ n)) i - inclusionVec h0m y i‖ ^ 2 ≤
              (∑ k ∈ freqCube 3 R, ‖(x (ψ n) i).coeff k - (y i).coeff k‖ ^ 2) +
              2 * (∑' k : ↥((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ), ‖(x (ψ n) i).coeff k‖ ^ 2) +
              2 * (∑' k : ↥((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ), ‖(y i).coeff k‖ ^ 2) := fun i => by
          rw [PeriodicSobolev.norm_sq_eq_tsum]
          simp only [Real.rpow_zero, one_mul, PeriodicSobolev.coeff_sub, coeff_inclusionVec]
          have hs : Summable fun k : Fin 3 → ℤ => ‖(x (ψ n) i).coeff k - (y i).coeff k‖ ^ 2 := by
            simpa [PeriodicSobolev.coeff_sub] using
              (inclusionVec h0m (x (ψ n)) i - inclusionVec h0m y i).summable_norm_sq
          rw [← hs.sum_add_tsum_compl (s := freqCube 3 R)]
          have htx : Summable fun k : ↥((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ) => ‖(x (ψ n) i).coeff k‖ ^ 2 :=
            ((inclusionVec h0m (x (ψ n)) i).summable_norm_sq.subtype _).congr fun k => by
              simp [Real.rpow_zero]
          have hty : Summable fun k : ↥((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ) => ‖(y i).coeff k‖ ^ 2 :=
            ((inclusionVec h0m y i).summable_norm_sq.subtype _).congr fun k => by
              simp [Real.rpow_zero]
          have ht : ∑' k : ↥((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ), ‖(x (ψ n) i).coeff k - (y i).coeff k‖ ^ 2 ≤
              2 * (∑' k : ↥((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ), ‖(x (ψ n) i).coeff k‖ ^ 2) +
              2 * (∑' k : ↥((freqCube 3 R : Set (Fin 3 → ℤ))ᶜ), ‖(y i).coeff k‖ ^ 2) := by
            rw [← tsum_mul_left, ← tsum_mul_left, ← (htx.mul_left 2).tsum_add (hty.mul_left 2)]
            refine (hs.subtype _).tsum_le_tsum (fun k => ?_) ((htx.mul_left 2).add (hty.mul_left 2))
            have htri := norm_sub_le ((x (ψ n) i).coeff k) ((y i).coeff k)
            nlinarith [norm_nonneg ((x (ψ n) i).coeff k), norm_nonneg ((y i).coeff k),
                       norm_nonneg ((x (ψ n) i).coeff k - (y i).coeff k),
                       sq_nonneg (‖(x (ψ n) i).coeff k‖ - ‖(y i).coeff k‖)]
          linarith
        have hhd := hN₀ n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hhd
        -- Adjust constant: use ε/4 for tail so 2*(ε/4)^2 + 2*(ε/4)^2 + ε^2/4 < ε^2.
        calc ∑ i : Fin 3, ‖inclusionVec h0m (x (ψ n)) i - inclusionVec h0m y i‖ ^ 2
            ≤ _ := Finset.sum_le_sum fun i _ => hsplit i
          _ < ε ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              nlinarith [hhd, htail_bd (x (ψ n)) (hx _), htail_bd y hy_bd]
      nlinarith [norm_nonneg (inclusionVec h0m (x (ψ n)) - inclusionVec h0m y), hε, hsq]
    exact ⟨ψ, y, hψ_mono, hy_bd, hlim_L2⟩
  -- Use `hcompact_seq` at `ε / 4` precision by simply applying Arzelà–Ascoli via finite `δ`-net!
  let _ := hcompact_seq
  -- Extract diagonal subsequence on the countable dense set `S = ℚ ∩ [0, T] ∪ {0, T}`!
  let qPt : ℕ → ℝ := fun k =>
    if k = 0 then 0 else if k = 1 then T
    else max 0 (min T ((Encodable.decode (α := ℚ) (k - 2)).getD 0 : ℝ))
  have hq_mem : ∀ k, qPt k ∈ Icc 0 T := fun k => by
    dsimp only [qPt]; split_ifs
    · exact ⟨le_rfl, hT⟩
    · exact ⟨hT, le_rfl⟩
    · exact ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hstep : ∀ (j : ℕ) (σ : ℕ → ℕ),
      ∃ (τ : ℕ → ℕ) (y : PeriodicSobolevVec 3 m), StrictMono τ ∧ ‖y‖ ≤ M ∧
        Tendsto (fun n => inclusionVec h0m (v (σ (τ n)) (qPt j))) atTop (𝓝 (inclusionVec h0m y)) :=
    fun j σ => hcompact_seq (fun n => v (σ n) (qPt j)) (fun n => hbd _ _ (hq_mem j))
  let recSeq : ℕ → ℕ → ℕ := Nat.rec id fun j prev => prev ∘ (hstep j prev).choose
  have hrec_succ : ∀ j, recSeq (j + 1) = recSeq j ∘ (hstep j (recSeq j)).choose := fun _ => rfl
  have hmono : ∀ j, StrictMono (recSeq j) := fun j => by
    induction j with
    | zero => exact strictMono_id
    | succ j ih => exact ih.comp (hstep j (recSeq j)).choose_spec.choose_spec.1
  let φ : ℕ → ℕ := fun n => recSeq n n
  have hφ_mono : StrictMono φ := fun a b hab => by
    have hsub : ∀ j k, j ≤ k → ∃ τ, StrictMono τ ∧ recSeq k = recSeq j ∘ τ := fun j k hjk => by
      induction hjk with
      | refl => exact ⟨id, strictMono_id, rfl⟩
      | step _ ih =>
        obtain ⟨τ, hτ, heq⟩ := ih
        exact ⟨τ ∘ (hstep _ _).choose, hτ.comp (hstep _ _).choose_spec.choose_spec.1,
          by rw [hrec_succ, heq, Function.comp_assoc]⟩
    obtain ⟨τ, hτ, heq⟩ := hsub a b hab.le
    calc recSeq a a < recSeq a b := hmono a hab
      _ ≤ recSeq a (τ b) := (hmono a).monotone (hτ.id_le b)
      _ = recSeq b b := by rw [heq]; rfl
  have hlim_q : ∀ j : ℕ, ∃ y : PeriodicSobolevVec 3 m, ‖y‖ ≤ M ∧
      Tendsto (fun n => inclusionVec h0m (v (φ n) (qPt j))) atTop (𝓝 (inclusionVec h0m y)) := by
    intro j
    let y := (hstep j (recSeq j)).choose_spec.choose
    refine ⟨y, (hstep j (recSeq j)).choose_spec.choose_spec.2.1, ?_⟩
    have hbase' : Tendsto (fun n => inclusionVec h0m (v (recSeq (j + 1) n) (qPt j))) atTop (𝓝 (inclusionVec h0m y)) :=
      (hstep j (recSeq j)).choose_spec.choose_spec.2.2
    have hsub : ∀ k', j + 1 ≤ k' → ∃ τ, StrictMono τ ∧ recSeq k' = recSeq (j + 1) ∘ τ := fun k' hk' => by
      induction hk' with
      | refl => exact ⟨id, strictMono_id, rfl⟩
      | step _ ih =>
        obtain ⟨τ, hτ, heq⟩ := ih
        exact ⟨τ ∘ (hstep _ _).choose, hτ.comp (hstep _ _).choose_spec.choose_spec.1,
          by rw [hrec_succ, heq, Function.comp_assoc]⟩
    rw [Metric.tendsto_atTop] at hbase' ⊢
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hbase' ε hε
    refine ⟨max N₀ (j + 1), fun n hn => ?_⟩
    obtain ⟨τ, hτ, heq⟩ := hsub n (le_of_max_le_right hn)
    have := hN₀ (τ n) ((le_of_max_le_left hn).trans (hτ.id_le n))
    simpa [φ, heq] using this
  -- Uniform Cauchy on `[0, T]` in `H^0` via equicontinuity + finite cover by `qPt`.
  have hunif_cauchy : ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k ≥ n₀, ∀ t ∈ Icc 0 T,
      ‖inclusionVec h0m (v (φ n) t) - inclusionVec h0m (v (φ k) t)‖ < ε := by
    intro ε hε
    let δ : ℝ := ε / (3 * (L + 1))
    have hδ : 0 < δ := by positivity
    have hcov : ∀ t ∈ Icc 0 T, ∃ j : ℕ, |t - qPt j| < δ := fun t ht => by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - δ < t + δ by linarith)
      by_cases h0 : (q : ℝ) < 0
      · exact ⟨0, by simp [qPt, abs_of_nonneg ht.1]; linarith⟩
      · by_cases h1 : T < (q : ℝ)
        · exact ⟨1, by simp [qPt, abs_of_nonpos (sub_nonpos.mpr ht.2)]; linarith⟩
        · refine ⟨Encodable.encode q + 2, ?_⟩
          have hqe : qPt (Encodable.encode q + 2) = (q : ℝ) := by
            simp [qPt, Encodable.encodek, min_eq_right (not_lt.mp h1), max_eq_right (not_lt.mp h0)]
          rw [hqe, abs_lt]; exact ⟨by linarith, by linarith⟩
    obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover
      (fun j : ℕ => Metric.ball (qPt j) δ) (fun _ => Metric.isOpen_ball)
      (fun t ht => by obtain ⟨j, hj⟩ := hcov t ht; exact mem_iUnion.mpr ⟨j, by simpa [Real.dist_eq] using hj⟩)
    have hc_fin : ∀ j ∈ F, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k ≥ n₀,
        ‖inclusionVec h0m (v (φ n) (qPt j)) - inclusionVec h0m (v (φ k) (qPt j))‖ < ε / 3 := by
      intro j _
      obtain ⟨y, _, hlim⟩ := hlim_q j
      obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp hlim (ε / 6) (by positivity)
      refine ⟨n₀, fun n hn k hk => ?_⟩
      have h1 := hn₀ n hn; have h2 := hn₀ k hk
      rw [dist_eq_norm] at h1 h2
      calc ‖inclusionVec h0m (v (φ n) (qPt j)) - inclusionVec h0m (v (φ k) (qPt j))‖
          ≤ ‖inclusionVec h0m (v (φ n) (qPt j)) - inclusionVec h0m y‖ +
              ‖inclusionVec h0m y - inclusionVec h0m (v (φ k) (qPt j))‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖inclusionVec h0m (v (φ n) (qPt j)) - inclusionVec h0m y‖ +
              ‖inclusionVec h0m (v (φ k) (qPt j)) - inclusionVec h0m y‖ := by rw [norm_sub_rev (inclusionVec h0m y)]
        _ < ε / 6 + ε / 6 := add_lt_add h1 h2
        _ = ε / 3 := by ring
    choose N_j hN_j using fun j : ↥F => hc_fin j.1 j.2
    refine ⟨F.attach.sup N_j, fun n hn k hk t ht => ?_⟩
    have hmem := hF ht
    simp only [mem_iUnion, Metric.mem_ball, Real.dist_eq] at hmem
    obtain ⟨j, hjF, hjδ⟩ := hmem
    have hnj : N_j ⟨j, hjF⟩ ≤ F.attach.sup N_j := Finset.le_sup (Finset.mem_attach F ⟨j, hjF⟩)
    have hmid := hN_j ⟨j, hjF⟩ n (hnj.trans hn) k (hnj.trans hk)
    have hl1 := (hlip (φ n) (qPt j) t (hq_mem j) ht).trans_lt
      (show L * |t - qPt j| < ε / 3 by
        calc L * |t - qPt j| ≤ (L + 1) * |t - qPt j| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ < (L + 1) * δ := mul_lt_mul_of_pos_left hjδ (by positivity)
          _ = ε / 3 := by dsimp only [δ]; field_simp [(by linarith : L + 1 ≠ 0)])
    have hl2 := (hlip (φ k) (qPt j) t (hq_mem j) ht).trans_lt
      (show L * |t - qPt j| < ε / 3 by
        calc L * |t - qPt j| ≤ (L + 1) * |t - qPt j| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ < (L + 1) * δ := mul_lt_mul_of_pos_left hjδ (by positivity)
          _ = ε / 3 := by dsimp only [δ]; field_simp [(by linarith : L + 1 ≠ 0)])
    calc ‖inclusionVec h0m (v (φ n) t) - inclusionVec h0m (v (φ k) t)‖
        ≤ ‖inclusionVec h0m (v (φ n) t) - inclusionVec h0m (v (φ n) (qPt j))‖ +
            ‖inclusionVec h0m (v (φ n) (qPt j)) - inclusionVec h0m (v (φ k) (qPt j))‖ +
            ‖inclusionVec h0m (v (φ k) (qPt j)) - inclusionVec h0m (v (φ k) t)‖ :=
          (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
            (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
      _ < ε / 3 + ε / 3 + ε / 3 := by
          rw [norm_sub_rev (inclusionVec h0m (v (φ k) (qPt j)))]
          exact add_lt_add (add_lt_add hl1 hmid) hl2
      _ = ε := by ring
  -- Pointwise limit in `H^0` and lift to `H^m` with `‖w t‖ ≤ M`.
  have hlim_ex : ∀ t ∈ Icc 0 T, ∃ w0 : PeriodicSobolevVec 3 0,
      Tendsto (fun n => inclusionVec h0m (v (φ n) t)) atTop (𝓝 w0) := fun t ht =>
    cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => by
      obtain ⟨n₀, hn₀⟩ := hunif_cauchy ε hε
      exact ⟨n₀, fun n hn k hk => by simpa [dist_eq_norm] using hn₀ n hn k hk t ht⟩)
  let w0 : ℝ → PeriodicSobolevVec 3 0 := fun t =>
    if ht : t ∈ Icc 0 T then (hlim_ex t ht).choose else 0
  have hw0_lim : ∀ t ∈ Icc 0 T, Tendsto (fun n => inclusionVec h0m (v (φ n) t)) atTop (𝓝 (w0 t)) :=
    fun t ht => by dsimp only [w0]; rw [dite_eq_left ht]; exact (hlim_ex t ht).choose_spec
  have hlift_ex : ∀ t ∈ Icc 0 T, ∃ wt : PeriodicSobolevVec 3 m,
      ‖wt‖ ≤ M ∧ inclusionVec h0m wt = w0 t := fun t ht => by
    have hcoeff_lim : ∀ i k, Tendsto (fun n => (v (φ n) t i).coeff k) atTop (𝓝 ((w0 t i).coeff k)) :=
      fun i k => by
        have h := ((sobolevCoeffCLM 0 k).continuous.comp
          (PiLp.continuous_apply 2 (fun _ : Fin 3 => PeriodicSobolev 3 0) i)).continuousAt.tendsto.comp
          (hw0_lim t ht)
        simpa only [Function.comp_def, sobolevCoeffCLM_apply, coeff_inclusionVec] using h
    have hfin_bd : ∀ S : Finset (Fin 3 → ℤ),
        ∑ i : Fin 3, ∑ k ∈ S, (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) * ‖(w0 t i).coeff k‖ ^ 2 ≤ M ^ 2 := fun S =>
      le_of_tendsto (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ =>
        ((hcoeff_lim i k).norm.pow 2).const_mul _)
        (Eventually.of_forall fun n =>
          calc _ ≤ ∑ i : Fin 3, ‖v (φ n) t i‖ ^ 2 := Finset.sum_le_sum fun i _ => by
                rw [PeriodicSobolev.norm_sq_eq_tsum]
                exact (v (φ n) t i).summable_norm_sq.sum_le_tsum S (fun _ _ => by positivity)
            _ = ‖v (φ n) t‖ ^ 2 := (PiLp.norm_sq_eq_of_L2 _ _).symm
            _ ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbd _ _ ht) 2)
    have hsum_i : ∀ i : Fin 3, Summable fun k : Fin 3 → ℤ =>
        (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) * ‖(w0 t i).coeff k‖ ^ 2 := fun i =>
      summable_of_sum_le (fun _ => by positivity) fun S =>
        (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i)).trans (hfin_bd S)
    let wt : PeriodicSobolevVec 3 m := WithLp.toLp 2 fun i : Fin 3 =>
      PeriodicSobolev.ofCoeff (m : ℝ) (fun k => (w0 t i).coeff k)
        ((PeriodicSobolev.memℓp_weighted_iff (m : ℝ) _).mpr (hsum_i i))
    refine ⟨wt, le_of_sq_le_sq ?_ hM,
      PiLp.ext fun i => PeriodicSobolev.ext_coeff fun k => by simp [wt, PeriodicSobolev.coeff_ofCoeff]⟩
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i : Fin 3, ‖wt i‖ ^ 2
        = ∑' k : Fin 3 → ℤ, ∑ i : Fin 3, (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) * ‖(w0 t i).coeff k‖ ^ 2 := by
          simp_rw [PeriodicSobolev.norm_sq_eq_tsum, wt, PeriodicSobolev.coeff_ofCoeff]
          exact (Summable.tsum_finsetSum fun i _ => hsum_i i).symm
      _ ≤ M ^ 2 := Real.tsum_le_of_sum_le (fun _ => Finset.sum_nonneg fun _ _ => by positivity) fun S => by
          rw [Finset.sum_comm]; exact hfin_bd S
  let w : ℝ → PeriodicSobolevVec 3 m := fun t =>
    if ht : t ∈ Icc 0 T then (hlift_ex t ht).choose else 0
  have hw_bd : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ M := fun t ht => by
    dsimp only [w]; rw [dite_eq_left ht]; exact (hlift_ex t ht).choose_spec.1
  have hw_eq : ∀ t ∈ Icc 0 T, inclusionVec h0m (w t) = w0 t := fun t ht => by
    dsimp only [w]; rw [dite_eq_left ht]; exact (hlift_ex t ht).choose_spec.2
  refine ⟨φ, w, hφ_mono, hw_bd, fun ε hε => ?_⟩
  obtain ⟨n₀, hn₀⟩ := hunif_cauchy (ε / 2) (by positivity)
  refine ⟨n₀, fun n hn t ht => ?_⟩
  rw [hw_eq t ht]
  have hlim_k : Tendsto (fun k => ‖inclusionVec h0m (v (φ n) t) - inclusionVec h0m (v (φ k) t)‖)
      atTop (𝓝 ‖inclusionVec h0m (v (φ n) t) - w0 t‖) :=
    (tendsto_const_nhds.sub (hw0_lim t ht)).norm
  exact (le_of_tendsto hlim_k (eventually_atTop.mpr ⟨n₀, fun k hk => (hn₀ n hn k hk t ht).le⟩)).trans_lt (by linarith)

/-- **Unconditional local existence of strong `H^m` solutions** on `[0, strongLifespan m ‖u₀‖]`
(independent of `ν > 0`), together with the higher-order `H^m` Grönwall bound controlled by
`∫₀ᵗ ‖∇ u(s)‖_{L^∞} ds`. -/
theorem exists_strong_solution_with_gronwall {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} (hm : 3 ≤ m) {u₀ : PeriodicSobolevVec 3 m}
    (hu₀_real : IsRealVec u₀) (hu₀_div : IsDivFree u₀) :
    let T₀ : ℝ := strongLifespan m ‖u₀‖
    let hm5 : 5 < 2 * (m : ℝ) := by exact_mod_cast (by omega : 5 < 2 * m)
    ∃ u : ℝ → PeriodicSobolevVec 3 m,
      IsStrongSolution ν u₀ hm T₀ u ∧
      ∀ t ∈ Icc 0 T₀,
        ‖u t‖ ^ 2 ≤ ‖u₀‖ ^ 2 *
          Real.exp (2 * commutatorConst m * ∫ s in (0 : ℝ)..t, gradInfNorm hm5 (u s)) := by
  intro T₀ hm5
  have hT₀_pos : 0 < T₀ := strongLifespan_pos m ‖u₀‖
  have h0m : (0 : ℝ) ≤ m := by positivity
  have h2m : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  have h3m_r : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h0m1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  have hm1_lt : (m : ℝ) - 1 / 4 < m := by linarith
  have h0_lt : (0 : ℝ) ≤ (m : ℝ) - 1 / 4 := by linarith
  have hr5 : (5 : ℝ) < 2 * ((m : ℝ) - 1 / 4) := by linarith
  let S : ∀ N : ℕ, GalerkinSolution ν N (inclusionVec h0m u₀) :=
    fun N => (exists_galerkin_solution hν N (isRealVec_inclusionVec h0m hu₀_real)).some
  let vN : ℕ → ℝ → PeriodicSobolevVec 3 m :=
    fun N t => galerkinLift N (s := 0) (t := m) ((S N).traj t).1
  set M₀ : ℝ := 2 * Real.sqrt (1 + ‖u₀‖ ^ 2)
  have hM₀_nn : 0 ≤ M₀ := by positivity
  have hvN_bd : ∀ N t, t ∈ Icc 0 T₀ → ‖vN N t‖ ≤ M₀ := fun N t ht => by
    have h := (galerkin_hm_local_bound hν hm hu₀_real (S N)).1 t ht
    refine le_of_sq_le_sq ?_ hM₀_nn
    dsimp only [M₀]; rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num; exact h
  have hvN_real : ∀ N t, IsRealVec (vN N t) := fun N t =>
    isRealVec_galerkinLift N ((S N).traj t).2.2
  have hvN_div : ∀ N t, IsDivFree (vN N t) := fun N t =>
    isDivFree_galerkinLift N ((S N).traj t).1
  -- Uniform `H⁰` Lipschitz bound on `vN`.
  set B_nl : ℝ := ‖lerayConvHm m hm‖ * M₀ ^ 2
  set L₀ : ℝ := ν * M₀ + B_nl
  have hvN_lip : ∀ N s t, s ∈ Icc 0 T₀ → t ∈ Icc 0 T₀ →
      ‖inclusionVec h0m (vN N t) - inclusionVec h0m (vN N s)‖ ≤ L₀ * |t - s| := by
    intro N s t hs ht
    have hvN_inc_eq : ∀ τ, inclusionVec h0m (vN N τ) = ((S N).traj τ).1 := fun τ =>
      PiLp.ext fun i => PeriodicSobolev.ext_coeff fun k => by
        rw [coeff_inclusionVec, coeff_galerkinLift]
        have hm' : ((S N).traj τ).1 ∈ GalerkinSpace N := ((S N).traj τ).2
        by_cases hk : k ∈ freqCube 3 N
        · rw [ite_eq_left hk]
          exact coeff_lerayProjCLM_eq_self (isDivFree_of_mem_galerkinSpace hm') i k
        · rw [ite_eq_right hk]; exact (coeff_eq_zero_of_mem_galerkinSpace hm' hk i).symm
    have hderiv_bd : ∀ τ ∈ Icc 0 T₀, ‖(galerkinRHS ν N ((S N).traj τ)).1‖ ≤ L₀ := fun τ hτ => by
      have hst : ‖galerkinStokesCLM N ((S N).traj τ).1‖ ≤ M₀ := by
        have hsq : ‖galerkinStokesCLM N ((S N).traj τ).1‖ ^ 2 ≤ ‖vN N τ‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [PeriodicSobolev.norm_sq_eq_tsum, PeriodicSobolev.norm_sq_eq_tsum]
          refine Summable.tsum_le_tsum (fun k => ?_)
            (galerkinStokesCLM N ((S N).traj τ).1 i).summable_norm_sq
            (vN N τ i).summable_norm_sq
          rw [Real.rpow_zero, one_mul, coeff_galerkinStokesCLM]
          by_cases hk : k ∈ freqCube 3 N
          · rw [ite_eq_left hk, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_pow]
            have h1 : (‖torusFreq k‖ ^ 2) ^ 2 ≤ (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) := by
              have h2 : (2 : ℝ) ≤ m := h2m
              calc (‖torusFreq k‖ ^ 2) ^ 2 ≤ (1 + ‖torusFreq k‖ ^ 2) ^ (2 : ℝ) := by
                    rw [Real.rpow_two]; exact pow_le_pow_left₀ (sq_nonneg _) (by linarith) 2
                _ ≤ (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm_torusFreq_sq k) h2
            rw [coeff_lerayProjCLM_eq_self (isDivFree_of_mem_galerkinSpace ((S N).traj τ).2) i k]
            have hc_eq : (((S N).traj τ).1 i).coeff k = (vN N τ i).coeff k := by
              rw [← hvN_inc_eq τ, coeff_inclusionVec]
            rw [hc_eq]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          · rw [ite_eq_right hk, mul_zero, norm_zero, zero_pow two_ne_zero]
            exact mul_nonneg (Real.rpow_nonneg (one_add_norm_torusFreq_sq_pos k).le _) (sq_nonneg _)
        exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans (hvN_bd N τ hτ)
      have hcnv : ‖galerkinConvCLM N ((S N).traj τ).1 ((S N).traj τ).1‖ ≤ B_nl := by
        have heq_c : galerkinConvCLM N ((S N).traj τ).1 ((S N).traj τ).1 =
            galerkinProj N 0 (inclusionVec h0m1 (lerayConvHm m hm (vN N τ) (vN N τ))) := by
          apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
          rw [coeff_galerkinConvCLM, coeff_galerkinProj]
          by_cases hk : k ∈ freqCube 3 N
          · rw [ite_eq_left hk, ite_eq_left hk]
            have hfun : (fun l => (((lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3) ((S N).traj τ).1 ((S N).traj τ).1) l).coeff k)) =
                (fun l => ((inclusionVec h0m1 (lerayConvHm m hm (vN N τ) (vN N τ)) l).coeff k)) := funext fun l => by
              have h1 := congrArg (fun x : PeriodicSobolevVec 3 (-3) => (x l).coeff k)
                (inclusionVec_lerayConvHm m hm (vN N τ) (vN N τ))
              simp only [coeff_inclusionVec, hvN_inc_eq τ] at h1
              rw [coeff_inclusionVec]; exact h1.symm
            rw [hfun]
          · rw [ite_eq_right hk, ite_eq_right hk]
        rw [heq_c]
        calc _ ≤ ‖inclusionVec h0m1 (lerayConvHm m hm (vN N τ) (vN N τ))‖ := norm_galerkinProj_le N 0 _
          _ ≤ ‖lerayConvHm m hm (vN N τ) (vN N τ)‖ := norm_inclusionVec_le h0m1 _
          _ ≤ ‖lerayConvHm m hm‖ * ‖vN N τ‖ * ‖vN N τ‖ :=
              ContinuousLinearMap.le_opNorm₂ (lerayConvHm m hm) _ _
          _ ≤ ‖lerayConvHm m hm‖ * M₀ * M₀ := by
              gcongr <;> exact hvN_bd N τ hτ
          _ = B_nl := by dsimp only [B_nl]; ring
      change ‖-ν • galerkinStokesCLM N ((S N).traj τ).1 -
          galerkinConvCLM N ((S N).traj τ).1 ((S N).traj τ).1‖ ≤ L₀
      calc _ ≤ ‖-ν • galerkinStokesCLM N ((S N).traj τ).1‖ +
              ‖galerkinConvCLM N ((S N).traj τ).1 ((S N).traj τ).1‖ := norm_sub_le _ _
        _ = ν * ‖galerkinStokesCLM N ((S N).traj τ).1‖ +
              ‖galerkinConvCLM N ((S N).traj τ).1 ((S N).traj τ).1‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hν]
        _ ≤ ν * M₀ + B_nl := add_le_add (mul_le_mul_of_nonneg_left hst hν.le) hcnv
    have hsub_le : ∀ a b : ℝ, a ∈ Icc 0 T₀ → b ∈ Icc 0 T₀ → a ≤ b →
        ‖((S N).traj b).1 - ((S N).traj a).1‖ ≤ L₀ * (b - a) := fun a b ha hb hab =>
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun τ => ((S N).traj τ).1) (f' := fun τ => (galerkinRHS ν N ((S N).traj τ)).1)
        (fun τ hτ => (GalerkinSpace N).subtypeL.hasFDerivAt.comp_hasDerivWithinAt τ
          (((S N).hasDerivWithinAt τ hτ.1).mono fun _ h => h.1))
        (fun τ hτ => hderiv_bd τ hτ)
        (convex_Icc 0 T₀) ha hb |>.trans_eq (by rw [Real.norm_of_nonneg (sub_nonneg.mpr hab)])
    rw [hvN_inc_eq t, hvN_inc_eq s]
    rcases le_total s t with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact hsub_le s t hs ht hst
    · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
      exact hsub_le t s ht hs hts
  -- Extract uniformly `H⁰`-convergent subsequence `φ` with limit `w : ℝ → H^m`.
  obtain ⟨φ, w, hφ_mono, hw_bd, hlim_L2⟩ := exists_subseq_tendsto_uniform_L2
    (by omega : 1 ≤ m) hT₀_pos.le hM₀_nn (by positivity) hvN_bd hvN_lip
  -- Upgrade to uniform convergence in `H^{m - 1/4}` (hence `gradInfNorm` converges uniformly!).
  have hlim_hr : ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t ∈ Icc 0 T₀,
      ‖inclusionVec hm1_lt.le (vN (φ n) t) - inclusionVec hm1_lt.le (w t)‖ < ε := by
    intro ε hε
    set θ : ℝ := ((m : ℝ) - 1 / 4) / (m : ℝ)
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hθ_pos : 0 < 1 - θ := by dsimp only [θ]; rw [sub_pos, div_lt_one hm_pos]; linarith
    have hK_pos : 0 < (2 * M₀ + 1) ^ θ := by positivity
    set δ : ℝ := (ε / (2 * M₀ + 1) ^ θ) ^ (1 / (1 - θ))
    have hδ : 0 < δ := by positivity
    obtain ⟨n₀, hn₀⟩ := hlim_L2 δ hδ
    refine ⟨n₀, fun n hn t ht => ?_⟩
    have hi := norm_inclusionVec_interp hm_pos h0_lt hm1_lt.le (vN (φ n) t - w t)
    have hsub0 : ‖inclusionVec h0m (vN (φ n) t - w t)‖ < δ := by
      simpa only [map_sub] using hn₀ n hn t ht
    have hsubm : ‖vN (φ n) t - w t‖ ≤ 2 * M₀ + 1 := by
      have := (norm_sub_le (vN (φ n) t) (w t)).trans (add_le_add (hvN_bd (φ n) t ht) (hw_bd t ht))
      linarith
    rw [← map_sub]
    calc ‖inclusionVec hm1_lt.le (vN (φ n) t - w t)‖
        ≤ ‖inclusionVec h0m (vN (φ n) t - w t)‖ ^ (1 - θ) * ‖vN (φ n) t - w t‖ ^ θ := hi
      _ < δ ^ (1 - θ) * (2 * M₀ + 1) ^ θ := by
          refine mul_lt_mul_of_pos_right (Real.rpow_lt_rpow (norm_nonneg _) hsub0 hθ_pos) hK_pos |>
            fun h => lt_of_le_of_lt (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg _) hsubm (by dsimp only [θ]; positivity))
              (Real.rpow_nonneg (norm_nonneg _) _)) h
      _ = ε := by
          dsimp only [δ]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ_pos.ne', Real.rpow_one,
              div_mul_cancel₀ _ hK_pos.ne']
  -- Properties of `w` on `[0, T₀]`.
  have hw_real : ∀ t ∈ Icc 0 T₀, IsRealVec (w t) := fun t ht i k => by
    have hlim_k : ∀ q : Fin 3 → ℤ,
        Tendsto (fun n => (vN (φ n) t i).coeff q) atTop (𝓝 ((w t i).coeff q)) := fun q => by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨n₀, hn₀⟩ := hlim_L2 ε hε
      refine ⟨n₀, fun n hn => ?_⟩
      rw [Complex.dist_eq]
      have h1 : ‖(vN (φ n) t i).coeff q - (w t i).coeff q‖ ≤
          ‖inclusionVec h0m (vN (φ n) t) - inclusionVec h0m (w t)‖ := by
        refine (le_of_sq_le_sq ?_ (norm_nonneg _)).trans (PiLp.norm_apply_le (inclusionVec h0m (vN (φ n) t) - inclusionVec h0m (w t)) i)
        rw [PeriodicSobolev.norm_sq_eq_tsum]
        simpa [PeriodicSobolev.coeff_sub, coeff_inclusionVec] using
          (inclusionVec h0m (vN (φ n) t) i - inclusionVec h0m (w t) i).summable_norm_sq.le_tsum q
            (fun _ _ => by positivity)
      exact h1.trans_lt (hn₀ n hn t ht)
    exact tendsto_nhds_unique (hlim_k (-k))
      ((Complex.continuous_conj.continuousAt.tendsto.comp (hlim_k k)).congr fun n => (hvN_real (φ n) t i k).symm)
  have hw_div : ∀ t ∈ Icc 0 T₀, IsDivFree (w t) := fun t ht k => by
    have hlim_k : ∀ i : Fin 3,
        Tendsto (fun n => (vN (φ n) t i).coeff k) atTop (𝓝 ((w t i).coeff k)) := fun i => by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨n₀, hn₀⟩ := hlim_L2 ε hε
      refine ⟨n₀, fun n hn => ?_⟩
      rw [Complex.dist_eq]
      have h1 : ‖(vN (φ n) t i).coeff k - (w t i).coeff k‖ ≤
          ‖inclusionVec h0m (vN (φ n) t) - inclusionVec h0m (w t)‖ := by
        refine (le_of_sq_le_sq ?_ (norm_nonneg _)).trans (PiLp.norm_apply_le (inclusionVec h0m (vN (φ n) t) - inclusionVec h0m (w t)) i)
        rw [PeriodicSobolev.norm_sq_eq_tsum]
        simpa [PeriodicSobolev.coeff_sub, coeff_inclusionVec] using
          (inclusionVec h0m (vN (φ n) t) i - inclusionVec h0m (w t) i).summable_norm_sq.le_tsum k
            (fun _ _ => by positivity)
      exact h1.trans_lt (hn₀ n hn t ht)
    exact tendsto_nhds_unique (tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (hlim_k i))
      (tendsto_const_nhds.congr fun n => (hvN_div (φ n) t k).symm)
  have hw_init : w 0 = u₀ := by
    have hlim0 : Tendsto (fun n => inclusionVec h0m (vN (φ n) 0)) atTop (𝓝 (inclusionVec h0m (w 0))) :=
      Metric.tendsto_atTop.mpr fun ε hε => by
        obtain ⟨n₀, hn₀⟩ := hlim_L2 ε hε
        exact ⟨n₀, fun n hn => by simpa [dist_eq_norm] using hn₀ n hn 0 ⟨le_rfl, hT₀_pos.le⟩⟩
    have hlim_u0 : Tendsto (fun n => inclusionVec h0m (vN (φ n) 0)) atTop (𝓝 (inclusionVec h0m u₀)) := by
      have heq0 : ∀ N, inclusionVec h0m (vN N 0) = galerkinProj N 0 (inclusionVec h0m u₀) := fun N =>
        PiLp.ext fun i => PeriodicSobolev.ext_coeff fun k => by
          simp [vN, coeff_galerkinLift, (S N).init_eq, coeff_galerkinProj]
          split_ifs with hk
          · exact congrFun (leraySymbol_idem k _) i
          · rfl
      simp_rw [heq0]
      exact (tendsto_galerkinProj (isDivFree_inclusionVec h0m hu₀_div)).comp hφ_mono.tendsto_atTop
    have heq := tendsto_nhds_unique hlim0 hlim_u0
    apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
    have := congrArg (fun x : PeriodicSobolevVec 3 0 => (x i).coeff k) heq
    simpa [coeff_inclusionVec] using this
  -- Limit `w` is continuous in `H^0` on `[0, T₀]`.
  have hw_cont0 : ContinuousOn (fun t => inclusionVec h0m (w t)) (Icc 0 T₀) := by
    intro t₀ ht₀
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨n₀, hn₀⟩ := hlim_L2 (ε / 3) (by positivity)
    refine ⟨ε / (3 * (L₀ + 1)), by positivity, fun t ht hdt => ?_⟩
    rw [Real.dist_eq] at hdt
    rw [dist_eq_norm]
    have h1 := hn₀ n₀ le_rfl t ht
    have h2 := hn₀ n₀ le_rfl t₀ ht₀
    have hL₀_nn : 0 ≤ L₀ := by positivity
    have h3 : ‖inclusionVec h0m (vN (φ n₀) t) - inclusionVec h0m (vN (φ n₀) t₀)‖ < ε / 3 :=
      (hvN_lip (φ n₀) t₀ t ht₀ ht).trans_lt (by
        calc L₀ * |t - t₀| ≤ (L₀ + 1) * |t - t₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ < (L₀ + 1) * (ε / (3 * (L₀ + 1))) := mul_lt_mul_of_pos_left hdt (by positivity)
          _ = ε / 3 := by field_simp [(by linarith : L₀ + 1 ≠ 0)])
    calc ‖inclusionVec h0m (w t) - inclusionVec h0m (w t₀)‖
        ≤ ‖inclusionVec h0m (w t) - inclusionVec h0m (vN (φ n₀) t)‖ +
            ‖inclusionVec h0m (vN (φ n₀) t) - inclusionVec h0m (vN (φ n₀) t₀)‖ +
            ‖inclusionVec h0m (vN (φ n₀) t₀) - inclusionVec h0m (w t₀)‖ :=
          (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
            (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
      _ < ε / 3 + ε / 3 + ε / 3 := by
          rw [norm_sub_rev (inclusionVec h0m (w t))]
          exact add_lt_add (add_lt_add h1 h3) h2
      _ = ε := by ring
  -- `s ↦ lerayConvHm m hm (w s) (w s)` is bounded by `B_nl` and `AEStronglyMeasurable` in `H^{m-1}`.
  let f : ℝ → PeriodicSobolevVec 3 ((m : ℝ) - 1) := fun s => lerayConvHm m hm (w s) (w s)
  have hf_bd : ∀ s ∈ Icc 0 T₀, ‖f s‖ ≤ B_nl := fun s hs => by
    calc ‖lerayConvHm m hm (w s) (w s)‖
        ≤ ‖lerayConvHm m hm‖ * ‖w s‖ * ‖w s‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ ‖lerayConvHm m hm‖ * M₀ * M₀ := by gcongr <;> exact hw_bd s hs
      _ = B_nl := by dsimp only [B_nl]; ring
  have hf_coeff_cont : ∀ (i : Fin 3) (k : Fin 3 → ℤ),
      ContinuousOn (fun s => (f s i).coeff k) (Icc 0 T₀) := fun i k => by
    have heq : EqOn (fun s => (f s i).coeff k)
        (fun s => (lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3)
          (inclusionVec h0m (w s)) (inclusionVec h0m (w s)) i).coeff k) (Icc 0 T₀) := fun s _ => by
      have h := congrArg (fun x : PeriodicSobolevVec 3 (-3) => (x i).coeff k)
        (inclusionVec_lerayConvHm m hm (w s) (w s))
      simpa only [f, coeff_inclusionVec, inclusionVec_comp] using h
    refine ContinuousOn.congr ?_ heq
    exact ((sobolevCoeffCLM (-3) k).continuous.comp
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => PeriodicSobolev 3 (-3)) i)).comp_continuousOn
      (((lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3)).continuous.comp_continuousOn hw_cont0).clm_apply hw_cont0)
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Icc 0 T₀)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun R s => freqCutoffVec ((m : ℝ) - 1) ((m : ℝ) - 1) R (f s))
      (fun R => by
        have heq : ∀ s, freqCutoffVec ((m : ℝ) - 1) ((m : ℝ) - 1) R (f s) =
            ∑ i : Fin 3, ∑ k ∈ freqCube 3 R, ((f s i).coeff k) • modeVec ((m : ℝ) - 1) i k :=
          fun s => PiLp.ext fun j => PeriodicSobolev.ext_coeff fun q => by
            change (freqCutoffCLM ((m : ℝ) - 1) ((m : ℝ) - 1) R (f s j)).coeff q = _
            rw [coeff_freqCutoffCLM]
            have hsum : (∑ i : Fin 3, ∑ k ∈ freqCube 3 R,
                ((f s i).coeff k) • modeVec ((m : ℝ) - 1) i k) j =
                ∑ i : Fin 3, ∑ k ∈ freqCube 3 R,
                  ((f s i).coeff k) • (modeVec ((m : ℝ) - 1) i k j) := by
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
        simp_rw [heq]
        refine Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
          Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
            ((hf_coeff_cont i k).aestronglyMeasurable measurableSet_Icc).smul_const _)
      (ae_of_all _ fun s => tendsto_freqCutoffVec (f s))
  -- Mode-by-mode Duhamel identity for `w` by passing to the limit from `vN (φ n)`.
  have hw_coeff_duhamel : ∀ t ∈ Icc 0 T₀, ∀ (i : Fin 3) (k : Fin 3 → ℤ),
      (w t i).coeff k = (heatKernel ν t k : ℂ) * (u₀ i).coeff k -
        ∫ s in (0 : ℝ)..t, (heatKernel ν (t - s) k : ℂ) * (f s i).coeff k := by
    intro t ht i k
    have hN_duh : ∀ N : ℕ, k ∈ freqCube 3 N →
        (vN N t i).coeff k = (heatKernel ν t k : ℂ) * (u₀ i).coeff k -
          ∫ s in (0 : ℝ)..t,
            (heatKernel ν (t - s) k : ℂ) * (lerayConvHm m hm (vN N s) (vN N s) i).coeff k := by
      intro N hk
      set lam : ℝ := ν * ‖torusFreq k‖ ^ 2
      have hinc_eq : ∀ τ, (vN N τ i).coeff k = (((S N).traj τ).1 i).coeff k := fun τ => by
        rw [coeff_galerkinLift, ite_eq_left hk]
        exact coeff_lerayProjCLM_eq_self (isDivFree_of_mem_galerkinSpace ((S N).traj τ).2) i k
      let gN : ℝ → ℂ := fun s => (Real.exp (lam * s) : ℂ) * (vN N s i).coeff k
      have hgN_d : ∀ s ∈ Icc 0 t, HasDerivWithinAt gN
          (-(Real.exp (lam * s) : ℂ) * (lerayConvHm m hm (vN N s) (vN N s) i).coeff k)
          (Icc 0 t) s := fun s hs => by
        have hc_d : HasDerivWithinAt (fun τ => (vN N τ i).coeff k)
            (((galerkinRHS ν N ((S N).traj s)).1 i).coeff k) (Icc 0 t) s := by
          let L : GalerkinSpace N →L[ℝ] ℂ :=
            (((sobolevCoeffCLM 0 k).comp
              (PiLp.proj 2 (fun _ : Fin 3 => PeriodicSobolev 3 0) i)).restrictScalars ℝ).comp
              (GalerkinSpace N).subtypeL
          exact (L.hasFDerivAt.comp_hasDerivWithinAt s
            (((S N).hasDerivWithinAt s hs.1).mono fun _ h => h.1)).congr_of_mem
            (fun τ _ => hinc_eq τ) hs
        have he_d : HasDerivWithinAt (fun τ : ℝ => (Real.exp (lam * τ) : ℂ))
            ((lam * Real.exp (lam * s) : ℝ) : ℂ) (Icc 0 t) s :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt s
            (((hasDerivAt_id s).const_mul lam).exp.hasDerivWithinAt)).congr_deriv
            (by simp; ring)
        refine (he_d.mul hc_d).congr_deriv ?_
        have hrhs : ((galerkinRHS ν N ((S N).traj s)).1 i).coeff k =
            -(lam : ℂ) * (vN N s i).coeff k - (lerayConvHm m hm (vN N s) (vN N s) i).coeff k := by
          change ((-ν • galerkinStokesCLM N ((S N).traj s).1).ofLp i -
            (galerkinConvCLM N ((S N).traj s).1 ((S N).traj s).1).ofLp i).coeff k = _
          rw [PeriodicSobolev.coeff_sub, PiLp.smul_apply, coeff_smul_real, coeff_galerkinStokesCLM,
              coeff_galerkinConvCLM, ite_eq_left hk, ite_eq_left hk,
              coeff_lerayProjCLM_eq_self (isDivFree_of_mem_galerkinSpace ((S N).traj s).2) i k,
              ← hinc_eq s]
          have hvn_eq : inclusionVec h0m (vN N s) = ((S N).traj s).1 :=
            PiLp.ext fun j => PeriodicSobolev.ext_coeff fun q => by
              rw [coeff_inclusionVec, coeff_galerkinLift]
              by_cases hq : q ∈ freqCube 3 N
              · rw [ite_eq_left hq]
                exact coeff_lerayProjCLM_eq_self (isDivFree_of_mem_galerkinSpace ((S N).traj s).2) j q
              · rw [ite_eq_right hq]; exact (coeff_eq_zero_of_mem_galerkinSpace ((S N).traj s).2 hq j).symm
          have hfun : (fun l => (lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3)
                ((S N).traj s).1 ((S N).traj s).1 l).coeff k) =
              fun l => (lerayConvHm m hm (vN N s) (vN N s) l).coeff k := funext fun l => by
            have h1 := congrArg (fun x : PeriodicSobolevVec 3 (-3) => (x l).coeff k)
              (inclusionVec_lerayConvHm m hm (vN N s) (vN N s))
            simp only [coeff_inclusionVec, hvn_eq] at h1
            exact h1.symm
          have hlr : leraySymbol k (fun l => (lerayConvHm m hm (vN N s) (vN N s) l).coeff k) i =
              (lerayConvHm m hm (vN N s) (vN N s) i).coeff k :=
            coeff_lerayProjCLM_eq_self (isDivFree_lerayProjCLM ((m : ℝ) - 1) _) i k
          rw [hfun, hlr]
          dsimp only [lam]; push_cast; ring
        rw [hrhs]; push_cast; ring
      have hc_cont : ContinuousOn (fun s =>
          -(Real.exp (lam * s) : ℂ) * (lerayConvHm m hm (vN N s) (vN N s) i).coeff k) (Icc 0 t) := by
        have hvc : ContinuousOn (fun s => vN N s) (Icc 0 t) :=
          (((galerkinLift N (s := 0) (t := m)).restrictScalars ℝ).comp
            (GalerkinSpace N).subtypeL).continuous.comp_continuousOn
            (fun s hs => ((S N).hasDerivWithinAt s hs.1).mono (fun _ h => h.1) |>.continuousWithinAt)
        exact ((Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).neg).continuousOn.mul
          (((sobolevCoeffCLM ((m : ℝ) - 1) k).continuous.comp
            (PiLp.continuous_apply 2 (fun _ : Fin 3 => PeriodicSobolev 3 ((m : ℝ) - 1)) i)).comp_continuousOn
            (((lerayConvHm m hm).continuous.comp_continuousOn hvc).clm_apply hvc))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (fun s hs => (hgN_d s hs).continuousWithinAt)
        (fun s hs => (hgN_d s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
        (hc_cont.intervalIntegrable_of_Icc ht.1)
      have hgN0 : gN 0 = (u₀ i).coeff k := by
        simp [gN, vN, (S N).init_eq, coeff_galerkinLift, coeff_galerkinProj, hk,
          leraySymbol_idem, coeff_lerayProjCLM_eq_self hu₀_div i k]
      rw [hgN0] at hftc
      have hmul := congrArg (fun z : ℂ => (Real.exp (-lam * t) : ℂ) * z) hftc
      have hcancel : (Real.exp (-lam * t) : ℂ) * (Real.exp (lam * t) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
      have hlhs_eq : (Real.exp (-lam * t) : ℂ) * (gN t - (u₀ i).coeff k) =
          (vN N t i).coeff k - (heatKernel ν t k : ℂ) * (u₀ i).coeff k := by
        dsimp only [gN, heatKernel, lam]
        rw [mul_sub, ← mul_assoc, hcancel, one_mul]; congr 2; ring
      rw [hlhs_eq, ← intervalIntegral.integral_const_mul] at hmul
      have hrew : ∫ s in (0 : ℝ)..t, (Real.exp (-lam * t) : ℂ) *
            (-(Real.exp (lam * s) : ℂ) * (lerayConvHm m hm (vN N s) (vN N s) i).coeff k) =
          -∫ s in (0 : ℝ)..t, (heatKernel ν (t - s) k : ℂ) *
            (lerayConvHm m hm (vN N s) (vN N s) i).coeff k := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun s _ => ?_
        have he : (Real.exp (-lam * t) : ℂ) * (Real.exp (lam * s) : ℂ) = (heatKernel ν (t - s) k : ℂ) := by
          rw [← Complex.ofReal_mul, ← Real.exp_add]; unfold heatKernel; dsimp only [lam]; congr 2; ring
        linear_combination -(lerayConvHm m hm (vN N s) (vN N s) i).coeff k * he
      rw [hrew] at hmul; linear_combination -hmul
    obtain ⟨Rk, hRk⟩ := exists_subset_freqCube {k}
    have hk_mem : ∀ n ≥ Rk, k ∈ freqCube 3 (φ n) := fun n hn => by
      have hk1 := mem_freqCube_iff.mp (hRk (Finset.mem_singleton_self k))
      rw [mem_freqCube_iff]; intro j
      exact (hk1 j).trans (by exact_mod_cast (hn.trans (hφ_mono.id_le n)))
    have hlim_L : Tendsto (fun n => (vN (φ n) t i).coeff k) atTop (𝓝 ((w t i).coeff k)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨n₀, hn₀⟩ := hlim_L2 ε hε
      refine ⟨n₀, fun n hn => ?_⟩
      rw [Complex.dist_eq]
      have h1 : ‖(vN (φ n) t i).coeff k - (w t i).coeff k‖ ≤
          ‖inclusionVec h0m (vN (φ n) t) - inclusionVec h0m (w t)‖ := by
        refine (le_of_sq_le_sq ?_ (norm_nonneg _)).trans (PiLp.norm_apply_le (inclusionVec h0m (vN (φ n) t) - inclusionVec h0m (w t)) i)
        rw [PeriodicSobolev.norm_sq_eq_tsum]
        simpa [PeriodicSobolev.coeff_sub, coeff_inclusionVec] using
          (inclusionVec h0m (vN (φ n) t) i - inclusionVec h0m (w t) i).summable_norm_sq.le_tsum k
            (fun _ _ => by positivity)
      exact h1.trans_lt (hn₀ n hn t ht)
    have hlim_I : Tendsto (fun n => ∫ s in (0 : ℝ)..t,
          (heatKernel ν (t - s) k : ℂ) * (lerayConvHm m hm (vN (φ n) s) (vN (φ n) s) i).coeff k)
        atTop (𝓝 (∫ s in (0 : ℝ)..t, (heatKernel ν (t - s) k : ℂ) * (f s i).coeff k)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B_nl) ?_ ?_
        intervalIntegrable_const ?_
      · exact Eventually.of_forall fun n => by
          rw [uIoc_of_le ht.1]
          have hvc : ContinuousOn (fun s => vN (φ n) s) (Icc 0 t) :=
            (((galerkinLift (φ n) (s := 0) (t := m)).restrictScalars ℝ).comp
              (GalerkinSpace (φ n)).subtypeL).continuous.comp_continuousOn
              (fun s hs => ((S (φ n)).hasDerivWithinAt s hs.1).mono (fun _ h => h.1) |>.continuousWithinAt)
          exact ((Complex.continuous_ofReal.comp
            (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))).continuousOn.mul
            (((sobolevCoeffCLM ((m : ℝ) - 1) k).continuous.comp
              (PiLp.continuous_apply 2 (fun _ : Fin 3 => PeriodicSobolev 3 ((m : ℝ) - 1)) i)).comp_continuousOn
              (((lerayConvHm m hm).continuous.comp_continuousOn hvc).clm_apply hvc))).aestronglyMeasurable
            measurableSet_Icc |>.mono_set Ioc_subset_Icc_self
      · exact Eventually.of_forall fun n => ae_of_all _ fun s hs => by
          rw [uIoc_of_le ht.1] at hs
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (heatKernel_pos _ _ _).le]
          refine (mul_le_of_le_one_left (norm_nonneg _)
            (heatKernel_le_one hν.le (sub_nonneg.mpr hs.2) k)).trans ?_
          have h1 : ‖(lerayConvHm m hm (vN (φ n) s) (vN (φ n) s) i).coeff k‖ ≤
              ‖lerayConvHm m hm (vN (φ n) s) (vN (φ n) s)‖ := by
            refine (le_of_sq_le_sq ?_ (norm_nonneg _)).trans (PiLp.norm_apply_le (lerayConvHm m hm (vN (φ n) s) (vN (φ n) s)) i)
            rw [PeriodicSobolev.norm_sq_eq_tsum]
            have hr1 : 1 ≤ (1 + ‖torusFreq k‖ ^ 2) ^ ((m : ℝ) - 1) :=
              Real.one_le_rpow (one_le_one_add_norm_torusFreq_sq k) h0m1
            calc _ ≤ (1 + ‖torusFreq k‖ ^ 2) ^ ((m : ℝ) - 1) * _ :=
                  le_mul_of_one_le_left (sq_nonneg _) hr1
              _ ≤ _ := (lerayConvHm m hm (vN (φ n) s) (vN (φ n) s) i).summable_norm_sq.le_tsum k
                  (fun _ _ => by positivity)
          refine h1.trans ((ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_)
          exact (mul_le_mul (mul_le_mul_of_nonneg_left (hvN_bd (φ n) s ⟨hs.1.le, hs.2.trans ht.2⟩)
            (norm_nonneg (lerayConvHm m hm))) (hvN_bd (φ n) s ⟨hs.1.le, hs.2.trans ht.2⟩)
            (norm_nonneg (vN (φ n) s)) (mul_nonneg (norm_nonneg (lerayConvHm m hm)) hM₀_nn)).trans_eq (by dsimp only [B_nl]; ring)
      · exact ae_of_all _ fun s hs => by
          rw [uIoc_of_le ht.1] at hs
          have hlim_v : Tendsto (fun n => inclusionVec h0m (vN (φ n) s)) atTop (𝓝 (inclusionVec h0m (w s))) :=
            Metric.tendsto_atTop.mpr fun ε hε => by
              obtain ⟨n₀, hn₀⟩ := hlim_L2 ε hε
              exact ⟨n₀, fun n hn => by simpa [dist_eq_norm] using hn₀ n hn s ⟨hs.1.le, hs.2.trans ht.2⟩⟩
          have hlim_B : Tendsto (fun n => (lerayConvHm m hm (vN (φ n) s) (vN (φ n) s) i).coeff k)
              atTop (𝓝 ((f s i).coeff k)) := by
            have heq_n : ∀ u : PeriodicSobolevVec 3 m,
                (lerayConvHm m hm u u i).coeff k =
                  (lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3)
                    (inclusionVec h0m u) (inclusionVec h0m u) i).coeff k := fun u => by
              have h := congrArg (fun x : PeriodicSobolevVec 3 (-3) => (x i).coeff k)
                (inclusionVec_lerayConvHm m hm u u)
              simpa only [coeff_inclusionVec, inclusionVec_comp] using h
            simp_rw [heq_n]
            have hB_t := ((sobolevCoeffCLM (-3) k).continuous.comp
              (PiLp.continuous_apply 2 (fun _ : Fin 3 => PeriodicSobolev 3 (-3)) i)).continuousAt.tendsto.comp
              ((lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3)).isBoundedBilinearMap.continuous.continuousAt.tendsto.comp
                (hlim_v.prodMk_nhds hlim_v))
            dsimp only [f]
            rw [heq_n (w s)]
            exact hB_t
          exact tendsto_const_nhds.mul hlim_B
    have hev : (fun n => (vN (φ n) t i).coeff k) =ᶠ[atTop]
        fun n => (heatKernel ν t k : ℂ) * (u₀ i).coeff k -
          ∫ s in (0 : ℝ)..t,
            (heatKernel ν (t - s) k : ℂ) * (lerayConvHm m hm (vN (φ n) s) (vN (φ n) s) i).coeff k :=
      eventually_atTop.mpr ⟨Rk, fun n hn => hN_duh (φ n) (hk_mem n hn)⟩
    exact tendsto_nhds_unique hlim_L ((tendsto_const_nhds.sub hlim_I).congr' (hev.mono fun _ h => h.symm))
  -- Exact `H^m` Duhamel formula for `w` and strong continuity in `H^m`!
  have hw_duhamel : ∀ t ∈ Icc 0 T₀,
      w t = heatSemigroup ν t m u₀ -
        ∫ s in (0 : ℝ)..t, heatSemigroupSmoothHm ν (t - s) m (f s) := by
    intro t ht
    apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
    let L : PeriodicSobolevVec 3 m →L[ℂ] ℂ :=
      (sobolevCoeffCLM (m : ℝ) k).comp
        (PiLp.proj 2 (fun _ : Fin 3 => PeriodicSobolev 3 m) i)
    change L (w t) = L (heatSemigroup ν t m u₀ -
      ∫ s in (0 : ℝ)..t, heatSemigroupSmoothHm ν (t - s) m (f s))
    rw [map_sub, ← L.intervalIntegral_comp_comm
      (intervalIntegrable_duhamel_of_bound hν ht.1 ht.2 hf_meas hf_bd)]
    have hL2 : L (heatSemigroup ν t m u₀) = (heatKernel ν t k : ℂ) * (u₀ i).coeff k :=
      coeff_heatSemigroup hν.le ht.1 u₀ i k
    rw [hL2]; change (w t i).coeff k = _; rw [hw_coeff_duhamel t ht i k]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ s : ℝ, s ≠ t by rw [ae_iff]; simp] with s hne hs
    rw [uIoc_of_le ht.1] at hs
    exact (coeff_heatSemigroupSmoothHm hν (sub_pos.mpr (lt_of_le_of_ne hs.2 hne)) m (f s) i k).symm
  have hw_cont : ContinuousOn w (Icc 0 T₀) :=
    ((continuousOn_heatSemigroup_apply hν.le u₀).mono Icc_subset_Ici_self |>.sub
      (continuousOn_duhamel_conv hν hT₀_pos.le hf_meas hf_bd)).congr hw_duhamel
  -- Higher-order `H^m` Grönwall bound passed to the limit from `galerkin_hm_gronwall`.
  have hw_gronwall : ∀ t ∈ Icc 0 T₀,
      ‖w t‖ ^ 2 ≤ ‖u₀‖ ^ 2 *
        Real.exp (2 * commutatorConst m * ∫ s in (0 : ℝ)..t, gradInfNorm hm5 (w s)) := by
    intro t ht
    have hgrad_unif : ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s ∈ Icc 0 T₀,
        |gradInfNorm hm5 (vN (φ n) s) - gradInfNorm hm5 (w s)| < ε := fun ε hε => by
      set Cg : ℝ := 9 * sobolevEmbedConst 3 (((m : ℝ) - 1 / 4) - 1) + 1
      have hCg : 0 < Cg := by
        have : 0 ≤ sobolevEmbedConst 3 (((m : ℝ) - 1 / 4) - 1) := sobolevEmbedConst_nonneg 3 _
        linarith
      obtain ⟨n₀, hn₀⟩ := hlim_hr (ε / Cg) (div_pos hε hCg)
      refine ⟨n₀, fun n hn s hs => ?_⟩
      have heq_g : ∀ u : PeriodicSobolevVec 3 m,
          gradInfNorm hm5 u = gradInfNorm hr5 (inclusionVec hm1_lt.le u) := fun u => by
        unfold gradInfNorm
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ℓ _ => ?_
        congr 1; ext y
        exact (hasSum_toContinuousMapCLM_apply (by linarith : (3 : ℝ) < 2 * ((m : ℝ) - 1)) _ y).tsum_eq.symm.trans
          ((tsum_congr fun k => by simp [coeff_partialDerivCLM]).trans
            (hasSum_toContinuousMapCLM_apply (by linarith : (3 : ℝ) < 2 * (((m : ℝ) - 1 / 4) - 1)) _ y).tsum_eq)
      have htri : |gradInfNorm hr5 (inclusionVec hm1_lt.le (vN (φ n) s)) -
            gradInfNorm hr5 (inclusionVec hm1_lt.le (w s))| ≤
          gradInfNorm hr5 (inclusionVec hm1_lt.le (vN (φ n) s) - inclusionVec hm1_lt.le (w s)) := by
        unfold gradInfNorm
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)
        refine (abs_norm_sub_norm_le _ _).trans_eq ?_
        simp [map_sub]
      rw [heq_g, heq_g]
      calc _ ≤ gradInfNorm hr5 (inclusionVec hm1_lt.le (vN (φ n) s) - inclusionVec hm1_lt.le (w s)) := htri
        _ ≤ 9 * sobolevEmbedConst 3 (((m : ℝ) - 1 / 4) - 1) *
              ‖inclusionVec hm1_lt.le (vN (φ n) s) - inclusionVec hm1_lt.le (w s)‖ :=
            gradInfNorm_le_sobolev hr5 _
        _ < Cg * (ε / Cg) := by
            have h1 := hn₀ n hn s hs
            have hcs : 0 ≤ sobolevEmbedConst 3 (((m : ℝ) - 1 / 4) - 1) := sobolevEmbedConst_nonneg 3 _
            dsimp only [Cg] at h1 ⊢
            nlinarith [norm_nonneg (inclusionVec hm1_lt.le (vN (φ n) s) - inclusionVec hm1_lt.le (w s)), hcs, h1]
        _ = ε := mul_div_cancel₀ ε hCg.ne'
    have hlim_rhs : Tendsto (fun n => ‖u₀‖ ^ 2 *
          Real.exp (2 * commutatorConst m * ∫ s in (0 : ℝ)..t, gradInfNorm hm5 (vN (φ n) s)))
        atTop (𝓝 (‖u₀‖ ^ 2 *
          Real.exp (2 * commutatorConst m * ∫ s in (0 : ℝ)..t, gradInfNorm hm5 (w s)))) := by
      refine tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul ?_))
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨n₀, hn₀⟩ := hgrad_unif (ε / (t + 1)) (div_pos hε (by linarith [ht.1]))
      refine ⟨n₀, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have hvc : ContinuousOn (fun s => vN (φ n) s) (Icc 0 t) :=
        (((galerkinLift (φ n) (s := 0) (t := m)).restrictScalars ℝ).comp
          (GalerkinSpace (φ n)).subtypeL).continuous.comp_continuousOn
          (fun s hs => ((S (φ n)).hasDerivWithinAt s hs.1).mono (fun _ h => h.1) |>.continuousWithinAt)
      have hi1 := ((continuous_gradInfNorm hm5).comp_continuousOn hvc).intervalIntegrable_of_Icc (μ := volume) ht.1
      have hi2 := ((continuous_gradInfNorm hm5).comp_continuousOn (hw_cont.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc (μ := volume) ht.1
      have hsub := intervalIntegral.integral_sub hi1 hi2
      dsimp only [Function.comp_apply] at hsub
      rw [← hsub]
      calc |∫ s in (0 : ℝ)..t, (gradInfNorm hm5 (vN (φ n) s) - gradInfNorm hm5 (w s))|
          ≤ ∫ s in (0 : ℝ)..t, |gradInfNorm hm5 (vN (φ n) s) - gradInfNorm hm5 (w s)| :=
            intervalIntegral.abs_integral_le_integral_abs ht.1
        _ ≤ ∫ _s in (0 : ℝ)..t, (ε / (t + 1)) :=
            intervalIntegral.integral_mono_on ht.1 (hi1.sub hi2).abs intervalIntegrable_const
              fun s hs => (hn₀ n hn s ⟨hs.1, hs.2.trans ht.2⟩).le
        _ = t * (ε / (t + 1)) := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        _ < ε := by
            have ht1 : 0 < t + 1 := by linarith [ht.1]
            rw [mul_div_assoc', div_lt_iff₀ ht1]; nlinarith [ht.1, hε]
    have hfin_bd : ∀ F : Finset (Fin 3 → ℤ),
        ∑ i : Fin 3, ∑ k ∈ F, (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) * ‖(w t i).coeff k‖ ^ 2 ≤
          ‖u₀‖ ^ 2 * Real.exp (2 * commutatorConst m * ∫ s in (0 : ℝ)..t, gradInfNorm hm5 (w s)) := fun F => by
      have hlim_S : Tendsto (fun n => ∑ i : Fin 3, ∑ k ∈ F,
          (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) * ‖(vN (φ n) t i).coeff k‖ ^ 2) atTop
          (𝓝 (∑ i : Fin 3, ∑ k ∈ F, (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) * ‖(w t i).coeff k‖ ^ 2)) :=
        tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ => by
          have hk_lim : Tendsto (fun n => (vN (φ n) t i).coeff k) atTop (𝓝 ((w t i).coeff k)) :=
            Metric.tendsto_atTop.mpr fun ε hε => by
              obtain ⟨n₀, hn₀⟩ := hlim_L2 ε hε
              refine ⟨n₀, fun n hn => ?_⟩
              rw [Complex.dist_eq]
              have h1 : ‖(vN (φ n) t i).coeff k - (w t i).coeff k‖ ≤
                  ‖inclusionVec h0m (vN (φ n) t) - inclusionVec h0m (w t)‖ := by
                refine (le_of_sq_le_sq ?_ (norm_nonneg _)).trans (PiLp.norm_apply_le (inclusionVec h0m (vN (φ n) t) - inclusionVec h0m (w t)) i)
                rw [PeriodicSobolev.norm_sq_eq_tsum]
                simpa [PeriodicSobolev.coeff_sub, coeff_inclusionVec] using
                  (inclusionVec h0m (vN (φ n) t) i - inclusionVec h0m (w t) i).summable_norm_sq.le_tsum k
                    (fun _ _ => by positivity)
              exact h1.trans_lt (hn₀ n hn t ht)
          exact (hk_lim.norm.pow 2).const_mul _
      exact le_of_tendsto_of_tendsto hlim_S hlim_rhs (Eventually.of_forall fun n => by
        have h1 : ∑ i : Fin 3, ∑ k ∈ F, (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) * ‖(vN (φ n) t i).coeff k‖ ^ 2 ≤
            ‖vN (φ n) t‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          exact Finset.sum_le_sum fun i _ => by
            rw [PeriodicSobolev.norm_sq_eq_tsum]
            exact (vN (φ n) t i).summable_norm_sq.sum_le_tsum F (fun _ _ => by positivity)
        have hg := galerkin_hm_gronwall hν hm (S (φ n)) hT₀_pos.le t ht
        have hinit : ‖vN (φ n) 0‖ ^ 2 ≤ ‖u₀‖ ^ 2 := by
          have hv0 : vN (φ n) 0 = galerkinProj (φ n) m u₀ :=
            PiLp.ext fun i => PeriodicSobolev.ext_coeff fun k => by
              simp only [vN, (S (φ n)).init_eq, coeff_galerkinLift, coeff_galerkinProj, coeff_inclusionVec]
              split_ifs with hk
              · exact congrFun (leraySymbol_idem k _) i
              · rfl
          rw [hv0]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_galerkinProj_le _ _ _) 2
        exact h1.trans (hg.trans (mul_le_mul_of_nonneg_right hinit (Real.exp_pos _).le)))
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i : Fin 3, ‖w t i‖ ^ 2
        = ∑' k : Fin 3 → ℤ, ∑ i : Fin 3, (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) * ‖(w t i).coeff k‖ ^ 2 := by
          simp_rw [PeriodicSobolev.norm_sq_eq_tsum]
          exact (Summable.tsum_finsetSum fun i _ => (w t i).summable_norm_sq).symm
      _ ≤ _ := Real.tsum_le_of_sum_le (fun _ => Finset.sum_nonneg fun _ _ => by positivity) fun S => by
          rw [Finset.sum_comm]; exact hfin_bd S
  exact ⟨w, ⟨hw_real, hw_div, hw_init, hw_cont, hw_duhamel⟩, hw_gronwall⟩

/-- Unconditional local strong well-posedness in `H^m(𝕋³)³` (`m ≥ 3`) with explicit positive
lifespan `strongLifespan m ‖u₀‖` independent of `ν > 0`. -/
theorem exists_strong_solution {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} (hm : 3 ≤ m) {u₀ : PeriodicSobolevVec 3 m}
    (hu₀_real : IsRealVec u₀) (hu₀_div : IsDivFree u₀) :
    ∃ u : ℝ → PeriodicSobolevVec 3 m,
      IsStrongSolution ν u₀ hm (strongLifespan m ‖u₀‖) u :=
  let ⟨u, hu, _⟩ := exists_strong_solution_with_gronwall hν hm hu₀_real hu₀_div
  ⟨u, hu⟩

/-! ## Gluing, `H^m` Grönwall for All Strong Solutions, Continuation, and Maximal Lifespan -/

/-- Time-shift of a strong solution on `[0, T]` starting at `t₀ ∈ [0, T]`. -/
theorem IsStrongSolution.shift {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → PeriodicSobolevVec 3 m} (hu : IsStrongSolution ν u₀ hm T u)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) :
    IsStrongSolution ν (u t₀) hm (T - t₀) (fun s => u (t₀ + s)) where
  isReal := fun s hs => hu.isReal (t₀ + s) ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩
  isDivFree := fun s hs => hu.isDivFree (t₀ + s) ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩
  init_eq := by simp
  continuousOn := hu.continuousOn.comp (continuousOn_const.add continuousOn_id)
    (fun s hs => ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩)
  duhamel := fun s hs => by
    have ht : t₀ + s ∈ Icc 0 T := ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩
    have hi_t := hu.intervalIntegrable_duhamel hν hT ht
    have hi_0 := hu.intervalIntegrable_duhamel hν hT ht₀
    have hsplit : ∫ τ in (0 : ℝ)..(t₀ + s),
          heatSemigroupSmoothHm ν (t₀ + s - τ) m (lerayConvHm m hm (u τ) (u τ)) =
        heatSemigroup ν s m
          (∫ τ in (0 : ℝ)..t₀, heatSemigroupSmoothHm ν (t₀ - τ) m (lerayConvHm m hm (u τ) (u τ))) +
        ∫ r in (0 : ℝ)..s,
          heatSemigroupSmoothHm ν (s - r) m (lerayConvHm m hm (u (t₀ + r)) (u (t₀ + r))) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hi_t.mono_set (by rw [uIcc_of_le ht₀.1, uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl (by linarith [hs.1])))
        (hi_t.mono_set (by rw [uIcc_of_le (by linarith [hs.1] : t₀ ≤ t₀ + s), uIcc_of_le ht.1]; exact Icc_subset_Icc ht₀.1 le_rfl))]
      congr 1
      · rw [← (heatSemigroup ν s m).intervalIntegral_comp_comm hi_0]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [show ∀ᵐ τ : ℝ, τ ≠ t₀ by rw [ae_iff]; simp] with τ hne hτ
        rw [uIoc_of_le ht₀.1] at hτ
        have := heatSemigroup_comp_smoothHm hν hs.1 (sub_pos.mpr (lt_of_le_of_ne hτ.2 hne)) m
          (lerayConvHm m hm (u τ) (u τ))
        simpa only [show s + (t₀ - τ) = t₀ + s - τ by ring] using this.symm
      · have h := intervalIntegral.integral_comp_add_left
          (fun τ => heatSemigroupSmoothHm ν (t₀ + s - τ) m (lerayConvHm m hm (u τ) (u τ)))
          t₀ (a := 0) (b := s)
        simp only [add_zero] at h
        rw [← h]
        exact intervalIntegral.integral_congr fun r _ => by congr 2; ring
    rw [hu.duhamel (t₀ + s) ht, hsplit, hu.duhamel t₀ ht₀, map_sub,
        ← heatSemigroup_add hν.le hs.1 ht₀.1 u₀, add_comm s t₀]
    abel

/-- Gluing two strong solutions on `[0, T₁]` and `[0, T₂]` where `u₂ 0 = u₁ T₁`. -/
theorem IsStrongSolution.glue {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m} {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    {u₁ u₂ : ℝ → PeriodicSobolevVec 3 m}
    (hu₁ : IsStrongSolution ν u₀ hm T₁ u₁)
    (hu₂ : IsStrongSolution ν (u₁ T₁) hm T₂ u₂) :
    IsStrongSolution ν u₀ hm (T₁ + T₂) (fun t => if t ≤ T₁ then u₁ t else u₂ (t - T₁)) := by
  let w : ℝ → PeriodicSobolevVec 3 m := fun t => if t ≤ T₁ then u₁ t else u₂ (t - T₁)
  have hw_eq1 : ∀ t ≤ T₁, w t = u₁ t := fun t ht => ite_eq_left ht
  have hw_eq2 : ∀ t, T₁ ≤ t → w t = u₂ (t - T₁) := fun t ht => by
    by_cases h : t ≤ T₁
    · have : t = T₁ := le_antisymm h ht; subst this; simp [w, hu₂.init_eq]
    · exact ite_eq_right h
  dsimp only [w] at hw_eq1 hw_eq2
  refine
    { isReal := fun t ht => by
        by_cases h : t ≤ T₁
        · rw [hw_eq1 t h]; exact hu₁.isReal t ⟨ht.1, h⟩
        · rw [hw_eq2 t (le_of_not_ge h)]; exact hu₂.isReal (t - T₁) ⟨by linarith, by linarith [ht.2]⟩
      isDivFree := fun t ht => by
        by_cases h : t ≤ T₁
        · rw [hw_eq1 t h]; exact hu₁.isDivFree t ⟨ht.1, h⟩
        · rw [hw_eq2 t (le_of_not_ge h)]; exact hu₂.isDivFree (t - T₁) ⟨by linarith, by linarith [ht.2]⟩
      init_eq := by simp [hT₁, hu₁.init_eq]
      continuousOn := by
        have h1 : ContinuousOn w (Icc 0 T₁) := hu₁.continuousOn.congr fun t ht => hw_eq1 t ht.2
        have h2 : ContinuousOn w (Icc T₁ (T₁ + T₂)) :=
          (hu₂.continuousOn.comp (continuousOn_id.sub continuousOn_const)
            (fun t ht => ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩)).congr fun t ht => hw_eq2 t ht.1
        have hunion : Icc 0 (T₁ + T₂) = Icc 0 T₁ ∪ Icc T₁ (T₁ + T₂) := by
          ext t; simp only [mem_Icc, mem_union]; constructor
          · intro ⟨a, b⟩; rcases le_total t T₁ with h | h; exact Or.inl ⟨a, h⟩; exact Or.inr ⟨h, b⟩
          · rintro (⟨a, b⟩ | ⟨a, b⟩); exact ⟨a, by linarith⟩; exact ⟨by linarith, b⟩
        rw [hunion]
        exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
      duhamel := fun t ht => by
        by_cases h : t ≤ T₁
        · rw [hw_eq1 t h, hu₁.duhamel t ⟨ht.1, h⟩]; congr 1
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le ht.1] at hs; rw [hw_eq1 s (hs.2.trans h)]
        · have hge : T₁ ≤ t := le_of_not_ge h
          have hs_mem : t - T₁ ∈ Icc 0 T₂ := ⟨by linarith, by linarith [ht.2]⟩
          rw [hw_eq2 t hge, hu₂.duhamel (t - T₁) hs_mem, hu₁.duhamel T₁ ⟨hT₁, le_rfl⟩,
              map_sub, ← heatSemigroup_add hν.le hs_mem.1 hT₁ u₀,
              show t - T₁ + T₁ = t by ring]
          have hhi : (heatSemigroup ν (t - T₁) m)
              (∫ s in (0 : ℝ)..T₁, heatSemigroupSmoothHm ν (T₁ - s) m (lerayConvHm m hm (u₁ s) (u₁ s))) =
              ∫ s in (0 : ℝ)..T₁, heatSemigroupSmoothHm ν (t - s) m (lerayConvHm m hm (w s) (w s)) := by
            change ((heatSemigroup ν (t - T₁) m).restrictScalars ℝ)
              (∫ s in (0 : ℝ)..T₁, heatSemigroupSmoothHm ν (T₁ - s) m (lerayConvHm m hm (u₁ s) (u₁ s))) = _
            rw [← ((heatSemigroup ν (t - T₁) m).restrictScalars ℝ).intervalIntegral_comp_comm
              (hu₁.intervalIntegrable_duhamel hν hT₁ ⟨hT₁, le_rfl⟩)]
            refine intervalIntegral.integral_congr_ae ?_
            filter_upwards [show ∀ᵐ s : ℝ, s ≠ T₁ by rw [ae_iff]; simp] with s hne hs
            rw [uIoc_of_le hT₁] at hs
            change (heatSemigroup ν (t - T₁) m) (heatSemigroupSmoothHm ν (T₁ - s) m (lerayConvHm m hm (u₁ s) (u₁ s))) =
              heatSemigroupSmoothHm ν (t - s) m (lerayConvHm m hm (if s ≤ T₁ then u₁ s else u₂ (s - T₁)) (if s ≤ T₁ then u₁ s else u₂ (s - T₁)))
            rw [hw_eq1 s hs.2]
            have := heatSemigroup_comp_smoothHm hν hs_mem.1 (sub_pos.mpr (lt_of_le_of_ne hs.2 hne)) m
              (lerayConvHm m hm (u₁ s) (u₁ s))
            simpa only [show t - T₁ + (T₁ - s) = t - s by ring] using this
          have hhi2 : ∫ r in (0 : ℝ)..(t - T₁),
                heatSemigroupSmoothHm ν (t - T₁ - r) m (lerayConvHm m hm (u₂ r) (u₂ r)) =
              ∫ s in T₁..t, heatSemigroupSmoothHm ν (t - s) m (lerayConvHm m hm (w s) (w s)) := by
            have hcomp := intervalIntegral.integral_comp_sub_right
              (fun r => heatSemigroupSmoothHm ν (t - T₁ - r) m (lerayConvHm m hm (u₂ r) (u₂ r)))
              T₁ (a := T₁) (b := t)
            simp only [sub_self] at hcomp
            rw [← hcomp]
            refine intervalIntegral.integral_congr fun s hs => ?_
            rw [uIcc_of_le hge] at hs
            dsimp only [w]
            rw [hw_eq2 s hs.1]; congr 2; ring
          have hint1 : IntervalIntegrable
              (fun s => heatSemigroupSmoothHm ν (t - s) m (lerayConvHm m hm (w s) (w s))) volume 0 T₁ := by
            have h0 := hu₁.intervalIntegrable_duhamel hν hT₁ ⟨hT₁, le_rfl⟩
            let L := (heatSemigroup ν (t - T₁) m).restrictScalars ℝ
            have h1 : IntervalIntegrable
                (fun s => L (heatSemigroupSmoothHm ν (T₁ - s) m (lerayConvHm m hm (u₁ s) (u₁ s))))
                volume 0 T₁ := ⟨L.integrable_comp h0.1, L.integrable_comp h0.2⟩
            refine h1.congr_ae ?_
            filter_upwards [ae_restrict_of_ae (show ∀ᵐ s : ℝ, s ≠ T₁ by rw [ae_iff]; simp),
              ae_restrict_mem measurableSet_uIoc] with s hne hs
            rw [uIoc_of_le hT₁] at hs
            dsimp only [w, Function.comp_apply]
            rw [hw_eq1 s hs.2]
            have hcs := heatSemigroup_comp_smoothHm hν hs_mem.1 (sub_pos.mpr (lt_of_le_of_ne hs.2 hne)) m
              (lerayConvHm m hm (u₁ s) (u₁ s))
            change (heatSemigroup ν (t - T₁) m)
              (heatSemigroupSmoothHm ν (T₁ - s) m (lerayConvHm m hm (u₁ s) (u₁ s))) = _
            simpa only [show t - T₁ + (T₁ - s) = t - s by ring] using hcs
          have hint2 : IntervalIntegrable
              (fun s => heatSemigroupSmoothHm ν (t - s) m (lerayConvHm m hm (w s) (w s))) volume T₁ t := by
            have h := (hu₂.intervalIntegrable_duhamel hν hT₂ hs_mem).comp_sub_right T₁
            rw [show 0 + T₁ = T₁ by ring, show t - T₁ + T₁ = t by ring] at h
            refine h.congr_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
            rw [uIoc_of_le hge] at hs
            dsimp only [w]
            rw [hw_eq2 s hs.1.le]; congr 2; ring
          rw [hhi, hhi2, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
          abel }

/-- **Higher-order `H^m` Grönwall inequality for *every* strong solution** on `[0, T]`
(proved by finite-step covering with `exists_strong_solution_with_gronwall` and `IsStrongSolution.unique`). -/
theorem IsStrongSolution.hm_gronwall {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → PeriodicSobolevVec 3 m} (hu : IsStrongSolution ν u₀ hm T u) :
    let hm5 : 5 < 2 * (m : ℝ) := by exact_mod_cast (by omega : 5 < 2 * m)
    ∀ t ∈ Icc 0 T,
      ‖u t‖ ^ 2 ≤ ‖u₀‖ ^ 2 *
        Real.exp (2 * commutatorConst m * ∫ s in (0 : ℝ)..t, gradInfNorm hm5 (u s)) := by
  intro hm5
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.continuousOn
  set R0 : ℝ := max R 0
  set δ : ℝ := strongLifespan m R0
  have hδ : 0 < δ := strongLifespan_pos m R0
  have hstep : ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b → b - a ≤ δ →
      ‖u b‖ ^ 2 ≤ ‖u a‖ ^ 2 *
        Real.exp (2 * commutatorConst m * ∫ s in a..b, gradInfNorm hm5 (u s)) := by
    intro a b ha hb hab hlen
    have ha_bd : ‖u a‖ ≤ R0 := (hR a ha).trans (le_max_left R 0)
    have hδ_le : δ ≤ strongLifespan m ‖u a‖ := by
      unfold δ strongLifespan
      have hc := localCubicConst_pos m
      have hsq : Real.sqrt (1 + ‖u a‖ ^ 2) ≤ Real.sqrt (1 + R0 ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (u a), ha_bd])
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [hc, hsq])
    obtain ⟨w, hw, hw_gr⟩ := exists_strong_solution_with_gronwall hν hm (hu.isReal a ha) (hu.isDivFree a ha)
    have hshift := (hu.shift hν hT ha).mono (by linarith [hb.2] : b - a ≤ T - a)
    have huniq := hshift.unique hν (sub_nonneg.mpr hab) (hw.mono (hlen.trans hδ_le))
    have hgr := hw_gr (b - a) ⟨sub_nonneg.mpr hab, hlen.trans hδ_le⟩
    have heq_b : u b = w (b - a) := by simpa only [add_sub_cancel] using huniq (b - a) ⟨sub_nonneg.mpr hab, le_rfl⟩
    rw [← heq_b] at hgr
    have hint_eq : ∫ r in (0 : ℝ)..(b - a), gradInfNorm hm5 (w r) =
        ∫ s in a..b, gradInfNorm hm5 (u s) := by
      calc ∫ r in (0 : ℝ)..(b - a), gradInfNorm hm5 (w r)
          = ∫ r in (0 : ℝ)..(b - a), gradInfNorm hm5 (u (a + r)) :=
            intervalIntegral.integral_congr fun r hr => by
              rw [uIcc_of_le (sub_nonneg.mpr hab)] at hr; rw [← huniq r hr]
        _ = ∫ s in a..b, gradInfNorm hm5 (u s) := by
            rw [intervalIntegral.integral_comp_add_left (fun s => gradInfNorm hm5 (u s)) a]
            simp
    rwa [hint_eq] at hgr
  intro t ht
  have hstep_n : ∀ (k : ℕ), (k : ℝ) * δ ≤ t →
      ‖u ((k : ℝ) * δ)‖ ^ 2 ≤ ‖u₀‖ ^ 2 *
        Real.exp (2 * commutatorConst m * ∫ s in (0 : ℝ)..((k : ℝ) * δ), gradInfNorm hm5 (u s)) := by
    intro k
    induction k with
    | zero => intro _; simp [hu.init_eq]
    | succ k ih =>
      intro hk
      have hk_le : (k : ℝ) * δ ≤ t := by push_cast at hk; linarith
      have ihk := ih hk_le
      have hs := hstep ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ)
        ⟨by positivity, hk_le.trans ht.2⟩ ⟨by positivity, hk.trans ht.2⟩
        (by push_cast; linarith) (by push_cast; linarith)
      have hc := (continuous_gradInfNorm hm5).comp_continuousOn (hu.continuousOn.mono (Icc_subset_Icc_right ht.2))
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hc.mono (Icc_subset_Icc le_rfl hk_le)).intervalIntegrable_of_Icc (μ := volume) (by positivity))
        ((hc.mono (Icc_subset_Icc (by positivity) hk)).intervalIntegrable_of_Icc (μ := volume) (by push_cast; linarith))
      calc ‖u (((k + 1 : ℕ) : ℝ) * δ)‖ ^ 2
          ≤ ‖u ((k : ℝ) * δ)‖ ^ 2 * Real.exp (2 * commutatorConst m *
              ∫ s in ((k : ℝ) * δ)..(((k + 1 : ℕ) : ℝ) * δ), gradInfNorm hm5 (u s)) := hs
        _ ≤ (‖u₀‖ ^ 2 * Real.exp (2 * commutatorConst m *
              ∫ s in (0 : ℝ)..((k : ℝ) * δ), gradInfNorm hm5 (u s))) *
              Real.exp (2 * commutatorConst m *
                ∫ s in ((k : ℝ) * δ)..(((k + 1 : ℕ) : ℝ) * δ), gradInfNorm hm5 (u s)) :=
            mul_le_mul_of_nonneg_right ihk (Real.exp_pos _).le
        _ = ‖u₀‖ ^ 2 * Real.exp (2 * commutatorConst m *
              ∫ s in (0 : ℝ)..(((k + 1 : ℕ) : ℝ) * δ), gradInfNorm hm5 (u s)) := by
            dsimp only [Function.comp_apply] at hsplit
            rw [mul_assoc, ← Real.exp_add, ← mul_add, hsplit]
  set k : ℕ := ⌊t / δ⌋₊
  have hk_le : (k : ℝ) * δ ≤ t := by
    have := Nat.floor_le (div_nonneg ht.1 hδ.le)
    exact (le_div_iff₀ hδ).mp this
  have hk_sub : t - (k : ℝ) * δ ≤ δ := by
    have := Nat.lt_floor_add_one (t / δ)
    have hlt := (div_lt_iff₀ hδ).mp this
    linarith
  have hs := hstep ((k : ℝ) * δ) t ⟨by positivity, hk_le.trans ht.2⟩ ht hk_le hk_sub
  have hc := (continuous_gradInfNorm hm5).comp_continuousOn (hu.continuousOn.mono (Icc_subset_Icc_right ht.2))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((hc.mono (Icc_subset_Icc le_rfl hk_le)).intervalIntegrable_of_Icc (μ := volume) (by positivity))
    ((hc.mono (Icc_subset_Icc (by positivity) le_rfl)).intervalIntegrable_of_Icc (μ := volume) hk_le)
  calc ‖u t‖ ^ 2
      ≤ ‖u ((k : ℝ) * δ)‖ ^ 2 * Real.exp (2 * commutatorConst m *
          ∫ s in ((k : ℝ) * δ)..t, gradInfNorm hm5 (u s)) := hs
    _ ≤ (‖u₀‖ ^ 2 * Real.exp (2 * commutatorConst m *
          ∫ s in (0 : ℝ)..((k : ℝ) * δ), gradInfNorm hm5 (u s))) *
          Real.exp (2 * commutatorConst m *
            ∫ s in ((k : ℝ) * δ)..t, gradInfNorm hm5 (u s)) :=
        mul_le_mul_of_nonneg_right (hstep_n k hk_le) (Real.exp_pos _).le
    _ = ‖u₀‖ ^ 2 * Real.exp (2 * commutatorConst m *
          ∫ s in (0 : ℝ)..t, gradInfNorm hm5 (u s)) := by
        dsimp only [Function.comp_apply] at hsplit
        rw [mul_assoc, ← Real.exp_add, ← mul_add, hsplit]

/-- **Continuation criterion**: if a strong solution `u` on `[0, T)` (`T > 0`) stays bounded in
`H^m(𝕋³)³`, then it extends strongly past `T` to `[0, T + δ]` for `δ = strongLifespan m M / 2 > 0`. -/
theorem exists_extension_of_bounded {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m} {T M : ℝ} (hT : 0 < T)
    {u : ℝ → PeriodicSobolevVec 3 m}
    (hu : IsStrongSolutionOnIco ν u₀ hm (ENNReal.ofReal T) u)
    (hbd : ∀ t ∈ Ico 0 T, ‖u t‖ ≤ M) :
    ∃ (δ : ℝ) (w : ℝ → PeriodicSobolevVec 3 m),
      0 < δ ∧ IsStrongSolution ν u₀ hm (T + δ) w ∧ ∀ t ∈ Ico 0 T, w t = u t := by
  have hM_nn : 0 ≤ M := (norm_nonneg (u 0)).trans (hbd 0 ⟨le_rfl, hT⟩)
  set δ₀ : ℝ := strongLifespan m M
  have hδ₀ : 0 < δ₀ := strongLifespan_pos m M
  set t₀ : ℝ := max 0 (T - δ₀ / 2)
  have ht₀_mem : t₀ ∈ Ico 0 T := ⟨le_max_left _ _, max_lt hT (by linarith)⟩
  have hT_sub : T - t₀ ≤ δ₀ / 2 := by
    have : T - δ₀ / 2 ≤ t₀ := le_max_right _ _
    linarith
  have hlt_T : ENNReal.ofReal t₀ < ENNReal.ofReal T :=
    (ENNReal.ofReal_lt_ofReal_iff hT).mpr ht₀_mem.2
  have hu_t₀ := hu.2 t₀ ht₀_mem.1 hlt_T
  obtain ⟨v, hv⟩ := exists_strong_solution hν hm (hu_t₀.isReal t₀ ⟨ht₀_mem.1, le_rfl⟩)
    (hu_t₀.isDivFree t₀ ⟨ht₀_mem.1, le_rfl⟩)
  have hspan : δ₀ ≤ strongLifespan m ‖u t₀‖ := by
    unfold δ₀ strongLifespan
    have hc := localCubicConst_pos m
    have hsq : Real.sqrt (1 + ‖u t₀‖ ^ 2) ≤ Real.sqrt (1 + M ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (u t₀), hbd t₀ ht₀_mem])
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [hc, hsq])
  have hv' : IsStrongSolution ν (u t₀) hm (T - t₀ + δ₀ / 2) v :=
    hv.mono (by linarith : T - t₀ + δ₀ / 2 ≤ strongLifespan m ‖u t₀‖)
  let w : ℝ → PeriodicSobolevVec 3 m := fun t => if t ≤ t₀ then u t else v (t - t₀)
  have hw : IsStrongSolution ν u₀ hm (T + δ₀ / 2) w := by
    simpa only [show t₀ + (T - t₀ + δ₀ / 2) = T + δ₀ / 2 by ring] using
      hu_t₀.glue hν ht₀_mem.1 (by linarith [ht₀_mem.2, hδ₀]) hv'
  refine ⟨δ₀ / 2, w, half_pos hδ₀, hw, fun t ht => ?_⟩
  by_cases h : t ≤ t₀
  · exact ite_eq_left h
  · have ht_lt : ENNReal.ofReal t < ENNReal.ofReal T := (ENNReal.ofReal_lt_ofReal_iff hT).mpr ht.2
    have hu_t := hu.2 t ht.1 ht_lt
    have hshift := (hu_t.shift hν ht.1 ⟨ht₀_mem.1, le_of_not_ge h⟩)
    have huniq := hshift.unique hν (by linarith : 0 ≤ t - t₀)
      (hv'.mono (by linarith [ht.2] : t - t₀ ≤ T - t₀ + δ₀ / 2))
    rw [show w t = v (t - t₀) from ite_eq_right h]
    simpa only [add_sub_cancel] using (huniq (t - t₀) ⟨by linarith, le_rfl⟩).symm

/-- Maximal strong existence time `T* ∈ (0, ∞]` for `u₀ ∈ H^m(𝕋³)³` (`m ≥ 3`) and `ν > 0`. -/
def maximalStrongTime (ν : ℝ) {m : ℕ} (u₀ : PeriodicSobolevVec 3 m) (hm : 3 ≤ m) : ℝ≥0∞ :=
  sSup {T : ℝ≥0∞ | ∃ u, IsStrongSolutionOnIco ν u₀ hm T u}

theorem strongLifespan_le_maximalStrongTime {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} (hm : 3 ≤ m) {u₀ : PeriodicSobolevVec 3 m}
    (hu₀_real : IsRealVec u₀) (hu₀_div : IsDivFree u₀) :
    ENNReal.ofReal (strongLifespan m ‖u₀‖) ≤ maximalStrongTime ν u₀ hm := by
  refine le_sSup ?_
  obtain ⟨u, hu⟩ := exists_strong_solution hν hm hu₀_real hu₀_div
  refine ⟨u, ENNReal.ofReal_pos.mpr (strongLifespan_pos m ‖u₀‖), fun t ht hlt => ?_⟩
  exact hu.mono ((ENNReal.ofReal_lt_ofReal_iff (strongLifespan_pos m ‖u₀‖)).mp hlt).le

theorem maximalStrongTime_pos {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} (hm : 3 ≤ m) {u₀ : PeriodicSobolevVec 3 m}
    (hu₀_real : IsRealVec u₀) (hu₀_div : IsDivFree u₀) :
    0 < maximalStrongTime ν u₀ hm :=
  (ENNReal.ofReal_pos.mpr (strongLifespan_pos m ‖u₀‖)).trans_le
    (strongLifespan_le_maximalStrongTime hν hm hu₀_real hu₀_div)

/-- **Existence of the unique maximal strong solution** on `[0, T*)`, with genuine finite-time
blow-up `Tendsto (fun t => ‖u t‖) (𝓝[<] T*.toReal) atTop` whenever `T* < ⊤`. -/
theorem exists_maximal_strong_solution {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} (hm : 3 ≤ m) {u₀ : PeriodicSobolevVec 3 m}
    (hu₀_real : IsRealVec u₀) (hu₀_div : IsDivFree u₀) :
    let Tstar : ℝ≥0∞ := maximalStrongTime ν u₀ hm
    ∃ u : ℝ → PeriodicSobolevVec 3 m,
      IsStrongSolutionOnIco ν u₀ hm Tstar u ∧
      (∀ v, IsStrongSolutionOnIco ν u₀ hm Tstar v →
        ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tstar → v t = u t) ∧
      (Tstar < ⊤ → Tendsto (fun t => ‖u t‖) (𝓝[<] Tstar.toReal) atTop) := by
  intro Tstar
  have hT_pos : 0 < Tstar := maximalStrongTime_pos hν hm hu₀_real hu₀_div
  have hex_at : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tstar →
      ∃ u, IsStrongSolution ν u₀ hm t u := fun t ht hlt => by
    obtain ⟨T, ⟨u, hu⟩, hltT⟩ := lt_sSup_iff.mp hlt
    exact ⟨u, hu.2 t ht hltT⟩
  let u : ℝ → PeriodicSobolevVec 3 m := fun t =>
    if h : 0 ≤ t ∧ ENNReal.ofReal t < Tstar then (hex_at t h.1 h.2).choose t else u₀
  have hu_sol : IsStrongSolutionOnIco ν u₀ hm Tstar u := by
    refine ⟨hT_pos, fun t ht hlt => ?_⟩
    obtain ⟨w, hw⟩ := hex_at t ht hlt
    refine hw.congr ht fun s hs => ?_
    have hs_lt : ENNReal.ofReal s < Tstar :=
      (ENNReal.ofReal_le_ofReal hs.2).trans_lt hlt
    have heq_u : u s = (hex_at s hs.1 hs_lt).choose s := by
      dsimp only [u]; rw [dite_eq_left ⟨hs.1, hs_lt⟩]
    rw [heq_u]
    exact (hex_at s hs.1 hs_lt).choose_spec.unique hν hs.1 (hw.mono hs.2) s ⟨hs.1, le_rfl⟩
  have hu_uniq : ∀ v, IsStrongSolutionOnIco ν u₀ hm Tstar v →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tstar → v t = u t := fun v hv t ht hlt =>
    (hv.2 t ht hlt).unique hν ht (hu_sol.2 t ht hlt) t ⟨ht, le_rfl⟩
  have hblow : Tstar < ⊤ → Tendsto (fun t => ‖u t‖) (𝓝[<] Tstar.toReal) atTop := fun hfin => by
    set Ts : ℝ := Tstar.toReal
    have hTs_pos : 0 < Ts := ENNReal.toReal_pos hT_pos.ne' hfin.ne
    have hTs_eq : ENNReal.ofReal Ts = Tstar := ENNReal.ofReal_toReal hfin.ne
    rw [tendsto_atTop]
    intro M
    set M0 : ℝ := max M 0
    set δ : ℝ := strongLifespan m M0
    have hδ : 0 < δ := strongLifespan_pos m M0
    filter_upwards [Ioo_mem_nhdsLT (show max 0 (Ts - δ / 2) < Ts from max_lt hTs_pos (by linarith))]
      with t ht
    have ht0 : 0 ≤ t := (le_max_left 0 (Ts - δ / 2)).trans ht.1.le
    have ht_lt : ENNReal.ofReal t < Tstar := by
      rw [← hTs_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hTs_pos).mpr ht.2
    by_contra hle
    push Not at hle
    have hu_t := hu_sol.2 t ht0 ht_lt
    obtain ⟨v, hv⟩ := exists_strong_solution hν hm (hu_t.isReal t ⟨ht0, le_rfl⟩)
      (hu_t.isDivFree t ⟨ht0, le_rfl⟩)
    have hspan : δ ≤ strongLifespan m ‖u t‖ := by
      unfold δ strongLifespan
      have hc := localCubicConst_pos m
      have hsq : Real.sqrt (1 + ‖u t‖ ^ 2) ≤ Real.sqrt (1 + M0 ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (u t), hle.le.trans (le_max_left M 0)])
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [hc, hsq])
    have hw := hu_t.glue hν ht0 (strongLifespan_pos m ‖u t‖).le hv
    have hgt : Tstar < ENNReal.ofReal (t + strongLifespan m ‖u t‖) := by
      rw [← hTs_eq]; refine (ENNReal.ofReal_lt_ofReal_iff (by linarith [hδ])).mpr ?_
      have : Ts - δ / 2 < t := (le_max_right 0 (Ts - δ / 2)).trans_lt ht.1
      linarith
    have hmem : ENNReal.ofReal (t + strongLifespan m ‖u t‖) ∈
        {T : ℝ≥0∞ | ∃ w, IsStrongSolutionOnIco ν u₀ hm T w} :=
      ⟨_, ENNReal.ofReal_pos.mpr (by linarith [strongLifespan_pos m ‖u t‖]), fun r hr hrl =>
        hw.mono ((ENNReal.ofReal_lt_ofReal_iff (by linarith [strongLifespan_pos m ‖u t‖])).mp hrl).le⟩
    exact not_lt_of_ge (le_sSup hmem) hgt
  exact ⟨u, hu_sol, hu_uniq, hblow⟩

/-! ## Beale–Kato–Majda (BKM) Continuation and Blow-Up Criterion (1984) -/

/-- **Beale–Kato–Majda a priori `H^m` bound**: if a strong solution `u` on `[0, T)` (`T > 0`,
`m ≥ 3`) satisfies `∫₀^T ‖curl u(t)‖_{L^∞} dt < ∞`, then `‖u(t)‖_{H^m}` is uniformly bounded on
`[0, T)`. -/
theorem bkm_bound_of_integrable_vorticity {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m} {T : ℝ} (hT : 0 < T)
    {u : ℝ → PeriodicSobolevVec 3 m}
    (hu : IsStrongSolutionOnIco ν u₀ hm (ENNReal.ofReal T) u)
    (hω : IntegrableOn (fun t =>
      curlInfNorm (by exact_mod_cast (by omega : 5 < 2 * m) : (5 : ℝ) < 2 * m) (u t))
      (Ico 0 T) volume) :
    ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖u t‖ ≤ M := by
  have hm5 : (5 : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : 5 < 2 * m)
  set Cm : ℝ := commutatorConst m
  set Cb : ℝ := bkmLogSobolevConst (m : ℝ)
  have hCm : 0 < Cm := commutatorConst_pos m
  have hCb : 0 < Cb := bkmLogSobolevConst_pos (m : ℝ)
  set Iω : ℝ := ∫ s in Ico 0 T, curlInfNorm hm5 (u s)
  have hIω_nn : 0 ≤ Iω := setIntegral_nonneg measurableSet_Ico fun _ _ => curlInfNorm_nonneg hm5 _
  set y0 : ℝ := Real.log (1 + ‖u₀‖ ^ 2) + 2 * Cm * Cb * (T + (1 + Real.log 2) * Iω)
  have hy0_nn : 0 ≤ y0 := by
    have h1 : 0 ≤ Real.log (1 + ‖u₀‖ ^ 2) := Real.log_nonneg (by linarith [sq_nonneg ‖u₀‖])
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  set M : ℝ := Real.sqrt (Real.exp (y0 * Real.exp (Cm * Cb * Iω)))
  refine ⟨M, fun t ht => ?_⟩
  have hlt : ENNReal.ofReal t < ENNReal.ofReal T := (ENNReal.ofReal_lt_ofReal_iff hT).mpr ht.2
  have hut := hu.2 t ht.1 hlt
  let y : ℝ → ℝ := fun s => Real.log (1 + ‖u s‖ ^ 2)
  let g : ℝ → ℝ := fun s => Cm * Cb * curlInfNorm hm5 (u s)
  have hy_cont : ContinuousOn y (Icc 0 t) :=
    ContinuousOn.log (continuousOn_const.add (hut.continuousOn.norm.pow 2))
      (fun s _ => by positivity)
  have hω_cont : ContinuousOn (fun s => curlInfNorm hm5 (u s)) (Icc 0 t) :=
    (continuous_curlInfNorm hm5).comp_continuousOn hut.continuousOn
  have hg_cont : ContinuousOn g (Icc 0 t) := continuousOn_const.mul hω_cont
  have hIω_le : ∀ r ∈ Icc 0 t, ∫ s in (0 : ℝ)..r, curlInfNorm hm5 (u s) ≤ Iω := fun r hr => by
    rw [intervalIntegral.integral_of_le hr.1]
    have hsub : Ioc 0 r ⊆ Ico 0 T := fun s hs => ⟨hs.1.le, hs.2.trans_lt (hr.2.trans_lt ht.2)⟩
    exact setIntegral_mono_set hω (ae_of_all _ fun _ => curlInfNorm_nonneg hm5 _)
      (Eventually.of_forall hsub)
  have hineq : ∀ r ∈ Icc 0 t, y r ≤ y0 + ∫ s in (0 : ℝ)..r, g s * y s := fun r hr => by
    have hgr := hut.hm_gronwall hν ht.1 r hr
    have h1 : 1 + ‖u r‖ ^ 2 ≤ (1 + ‖u₀‖ ^ 2) *
        Real.exp (2 * Cm * ∫ s in (0 : ℝ)..r, gradInfNorm hm5 (u s)) := by
      have hexp1 : 1 ≤ Real.exp (2 * Cm * ∫ s in (0 : ℝ)..r, gradInfNorm hm5 (u s)) :=
        Real.one_le_exp (mul_nonneg (by positivity)
          (intervalIntegral.integral_nonneg hr.1 fun _ _ => gradInfNorm_nonneg hm5 _))
      linarith [hgr, hexp1]
    have hlog := Real.log_le_log (by positivity : 0 < 1 + ‖u r‖ ^ 2) h1
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hgrad_le : ∫ s in (0 : ℝ)..r, gradInfNorm hm5 (u s) ≤
        Cb * ∫ s in (0 : ℝ)..r,
          (1 + curlInfNorm hm5 (u s) * (1 + Real.log 2 + (1 / 2 : ℝ) * y s)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hr.1
        (((continuous_gradInfNorm hm5).comp_continuousOn (hut.continuousOn.mono (Icc_subset_Icc_right hr.2))).intervalIntegrable_of_Icc hr.1)
        ((continuousOn_const.mul (continuousOn_const.add
          ((hω_cont.mono (Icc_subset_Icc_right hr.2)).mul
            (continuousOn_const.add (continuousOn_const.mul (hy_cont.mono (Icc_subset_Icc_right hr.2))))))).intervalIntegrable_of_Icc hr.1)
        fun s hs => by
          have hbkm := bkm_log_sobolev hm5 (hut.isDivFree s ⟨hs.1, hs.2.trans hr.2⟩)
          have hlog_u : Real.log (1 + ‖u s‖) ≤ Real.log 2 + (1 / 2 : ℝ) * y s := by
            have hle : 1 + ‖u s‖ ≤ 2 * Real.sqrt (1 + ‖u s‖ ^ 2) := by
              have hsq : (1 + ‖u s‖) ^ 2 ≤ (2 * Real.sqrt (1 + ‖u s‖ ^ 2)) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg (‖u s‖ - 1)]
              exact le_of_sq_le_sq hsq (by positivity)
            calc Real.log (1 + ‖u s‖)
                ≤ Real.log (2 * Real.sqrt (1 + ‖u s‖ ^ 2)) := Real.log_le_log (by positivity) hle
              _ = Real.log 2 + Real.log (Real.sqrt (1 + ‖u s‖ ^ 2)) :=
                  Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (by positivity)).ne'
              _ = Real.log 2 + (1 / 2 : ℝ) * y s := by
                  rw [Real.sqrt_eq_rpow, Real.log_rpow (by positivity)]
          have hstep1 : 1 + Real.log (1 + ‖u s‖) ≤ 1 + Real.log 2 + (1 / 2 : ℝ) * y s := by
            linarith [hlog_u]
          have hstep2 : 1 + curlInfNorm hm5 (u s) * (1 + Real.log (1 + ‖u s‖)) ≤
              1 + curlInfNorm hm5 (u s) * (1 + Real.log 2 + (1 / 2 : ℝ) * y s) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hstep1 (curlInfNorm_nonneg hm5 _))
          exact hbkm.trans (mul_le_mul_of_nonneg_left hstep2 hCb.le)
    have hi_ω := (hω_cont.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc (μ := volume) hr.1
    have hi_ωy := ((hω_cont.mono (Icc_subset_Icc_right hr.2)).mul
      (hy_cont.mono (Icc_subset_Icc_right hr.2))).intervalIntegrable_of_Icc (μ := volume) hr.1
    have hsplit : ∫ s in (0 : ℝ)..r,
          (1 + curlInfNorm hm5 (u s) * (1 + Real.log 2 + (1 / 2 : ℝ) * y s)) =
        r + (1 + Real.log 2) * (∫ s in (0 : ℝ)..r, curlInfNorm hm5 (u s)) +
          (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..r, curlInfNorm hm5 (u s) * y s) := by
      have heq_f : ∀ s, 1 + curlInfNorm hm5 (u s) * (1 + Real.log 2 + (1 / 2 : ℝ) * y s) =
          (1 + (1 + Real.log 2) * curlInfNorm hm5 (u s)) +
            (1 / 2 : ℝ) * (curlInfNorm hm5 (u s) * y s) := fun s => by ring
      simp_rw [heq_f]
      have h1_i : IntervalIntegrable (fun s => 1 + (1 + Real.log 2) * curlInfNorm hm5 (u s)) volume 0 r :=
        intervalIntegrable_const.add (hi_ω.const_mul (1 + Real.log 2))
      have h2_i : IntervalIntegrable (fun s => (1 / 2 : ℝ) * (curlInfNorm hm5 (u s) * y s)) volume 0 r :=
        hi_ωy.const_mul (1 / 2 : ℝ)
      rw [intervalIntegral.integral_add h1_i h2_i,
          intervalIntegral.integral_add intervalIntegrable_const (hi_ω.const_mul (1 + Real.log 2)),
          intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hg_eq : 2 * Cm * Cb * ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..r, curlInfNorm hm5 (u s) * y s) =
        ∫ s in (0 : ℝ)..r, g s * y s := by
      rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ => by dsimp only [g]; ring
    have hlog2_nn : 0 ≤ 1 + Real.log 2 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    have hr_le : r ≤ T := (hr.2.trans_lt ht.2).le
    have hIω_r : ∫ s in (0 : ℝ)..r, curlInfNorm hm5 (u s) ≤ Iω := hIω_le r hr
    have hpart1 : r + (1 + Real.log 2) * ∫ s in (0 : ℝ)..r, curlInfNorm hm5 (u s) ≤
        T + (1 + Real.log 2) * Iω := by
      linarith [hr_le, mul_le_mul_of_nonneg_left hIω_r hlog2_nn]
    have hpart2 : 2 * Cm * ∫ s in (0 : ℝ)..r, gradInfNorm hm5 (u s) ≤
        2 * Cm * Cb * (T + (1 + Real.log 2) * Iω) + ∫ s in (0 : ℝ)..r, g s * y s := by
      calc 2 * Cm * ∫ s in (0 : ℝ)..r, gradInfNorm hm5 (u s)
          ≤ 2 * Cm * (Cb * ∫ s in (0 : ℝ)..r,
              (1 + curlInfNorm hm5 (u s) * (1 + Real.log 2 + (1 / 2 : ℝ) * y s))) :=
            mul_le_mul_of_nonneg_left hgrad_le (by positivity)
        _ = 2 * Cm * Cb * (r + (1 + Real.log 2) * ∫ s in (0 : ℝ)..r, curlInfNorm hm5 (u s)) +
            2 * Cm * Cb * ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..r, curlInfNorm hm5 (u s) * y s) := by
            rw [hsplit]; ring
        _ ≤ 2 * Cm * Cb * (T + (1 + Real.log 2) * Iω) + ∫ s in (0 : ℝ)..r, g s * y s := by
            rw [hg_eq]
            exact add_le_add (mul_le_mul_of_nonneg_left hpart1 (by positivity)) le_rfl
    dsimp only [y, y0] at hlog hpart2 ⊢
    linarith [hlog, hpart2]
  have hgr := gronwall_continuous_le ht.1 hy_cont hg_cont
    (fun s _ => mul_nonneg (mul_nonneg hCm.le hCb.le) (curlInfNorm_nonneg hm5 _)) hineq t ⟨ht.1, le_rfl⟩
  have hIg : ∫ s in (0 : ℝ)..t, g s ≤ Cm * Cb * Iω := by
    dsimp only [g]; rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hIω_le t ⟨ht.1, le_rfl⟩) (mul_nonneg hCm.le hCb.le)
  have hy_bd : y t ≤ y0 * Real.exp (Cm * Cb * Iω) :=
    hgr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hIg) hy0_nn)
  have hsq_bd : ‖u t‖ ^ 2 ≤ Real.exp (y0 * Real.exp (Cm * Cb * Iω)) := by
    have := Real.exp_le_exp.mpr hy_bd
    rw [Real.exp_log (by positivity : 0 < 1 + ‖u t‖ ^ 2)] at this
    linarith
  exact le_of_sq_le_sq (by dsimp only [M]; rwa [Real.sq_sqrt (Real.exp_pos _).le]) (Real.sqrt_nonneg _)

/-- **Beale–Kato–Majda Continuation Theorem (1984)**: if a strong `H^m` solution (`m ≥ 3`) on
`[0, T)` (`T > 0`) satisfies `∫₀^T ‖curl u(t)‖_{L^∞} dt < ∞`, then it extends strongly past `T`. -/
theorem bkm_continuation {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m} {T : ℝ} (hT : 0 < T)
    {u : ℝ → PeriodicSobolevVec 3 m}
    (hu : IsStrongSolutionOnIco ν u₀ hm (ENNReal.ofReal T) u)
    (hω : IntegrableOn (fun t =>
      curlInfNorm (by exact_mod_cast (by omega : 5 < 2 * m) : (5 : ℝ) < 2 * m) (u t))
      (Ico 0 T) volume) :
    ∃ (δ : ℝ) (w : ℝ → PeriodicSobolevVec 3 m),
      0 < δ ∧ IsStrongSolution ν u₀ hm (T + δ) w ∧ ∀ t ∈ Ico 0 T, w t = u t := by
  obtain ⟨M, hM⟩ := bkm_bound_of_integrable_vorticity hν hT hu hω
  exact exists_extension_of_bounded hν hT hu hM

/-- **Beale–Kato–Majda Blow-Up Criterion (1984)**: if the maximal strong existence time
`T* = maximalStrongTime ν u₀ hm` is finite (`T* < ⊤`), then the vorticity supremum fails to be
integrable on `[0, T*)` and `∫⁻₀^{T*} ‖curl u(t)‖_{L^∞} dt = ⊤`. -/
theorem bkm_blowup {ν : ℝ} (hν : 0 < ν)
    {m : ℕ} (hm : 3 ≤ m) {u₀ : PeriodicSobolevVec 3 m}
    (hu₀_real : IsRealVec u₀) (hu₀_div : IsDivFree u₀)
    {u : ℝ → PeriodicSobolevVec 3 m}
    (hu : IsStrongSolutionOnIco ν u₀ hm (maximalStrongTime ν u₀ hm) u)
    (hfin : maximalStrongTime ν u₀ hm < ⊤) :
    let hm5 : (5 : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : 5 < 2 * m)
    ¬ IntegrableOn (fun t => curlInfNorm hm5 (u t)) (Ico 0 (maximalStrongTime ν u₀ hm).toReal) volume ∧
    ∫⁻ t in Ico (0 : ℝ) (maximalStrongTime ν u₀ hm).toReal,
      ENNReal.ofReal (curlInfNorm hm5 (u t)) = ⊤ := by
  intro hm5
  set Ts : ℝ := (maximalStrongTime ν u₀ hm).toReal
  have hT_pos : 0 < maximalStrongTime ν u₀ hm := maximalStrongTime_pos hν hm hu₀_real hu₀_div
  have hTs_pos : 0 < Ts := ENNReal.toReal_pos hT_pos.ne' hfin.ne
  have hTs_eq : ENNReal.ofReal Ts = maximalStrongTime ν u₀ hm := ENNReal.ofReal_toReal hfin.ne
  have hnot_int : ¬ IntegrableOn (fun t => curlInfNorm hm5 (u t)) (Ico 0 Ts) volume := by
    intro hω
    have hu' : IsStrongSolutionOnIco ν u₀ hm (ENNReal.ofReal Ts) u := hTs_eq ▸ hu
    obtain ⟨δ, w, hδ, hw, _⟩ := bkm_continuation hν hTs_pos hu' hω
    have hmem : ENNReal.ofReal (Ts + δ) ∈
        {T : ℝ≥0∞ | ∃ v, IsStrongSolutionOnIco ν u₀ hm T v} :=
      ⟨w, ENNReal.ofReal_pos.mpr (by linarith), fun t ht hlt =>
        hw.mono ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hlt).le⟩
    have hgt : maximalStrongTime ν u₀ hm < ENNReal.ofReal (Ts + δ) := by
      rw [← hTs_eq]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    exact not_lt_of_ge (le_sSup hmem) hgt
  refine ⟨hnot_int, ?_⟩
  by_contra hne_top
  have hmeas : AEStronglyMeasurable (fun t => curlInfNorm hm5 (u t)) (volume.restrict (Ico 0 Ts)) := by
    have hcont : ContinuousOn (fun t => curlInfNorm hm5 (u t)) (Ico 0 Ts) := fun t ht =>
      (((continuous_curlInfNorm hm5).comp_continuousOn
        (hu.2 ((t + Ts) / 2) (by linarith [ht.1])
          (by rw [← hTs_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hTs_pos).mpr (by linarith [ht.2]))).continuousOn).continuousWithinAt
        ⟨ht.1, by linarith [ht.2]⟩).mono_of_mem_nhdsWithin (by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith [ht.2] : t < (t + Ts) / 2)),
            self_mem_nhdsWithin] with s hs1 hs2
          exact ⟨hs2.1, hs1.le⟩)
    exact hcont.aestronglyMeasurable measurableSet_Ico
  have hfin_int : HasFiniteIntegral (fun t => curlInfNorm hm5 (u t)) (volume.restrict (Ico 0 Ts)) := by
    unfold HasFiniteIntegral
    have heq : (fun t => ‖curlInfNorm hm5 (u t)‖ₑ) = fun t => ENNReal.ofReal (curlInfNorm hm5 (u t)) :=
      funext fun t => Real.enorm_eq_ofReal (curlInfNorm_nonneg hm5 _)
    rw [heq]; exact lt_top_iff_ne_top.mpr hne_top
  exact hnot_int ⟨hmeas, hfin_int⟩

/-! ## Non-Vacuous Concrete Witnesses -/

/-- Exact divergence-free real shear-mode initial datum `2 cos(2π x₁) e₂` in `H^m(𝕋³)³`. -/
def singleModeInitHm (m : ℕ) : PeriodicSobolevVec 3 m :=
  modeVec (m : ℝ) 1 ![1, 0, 0] + modeVec (m : ℝ) 1 (-(![1, 0, 0] : Fin 3 → ℤ))

theorem inclusionVec_singleModeInitHm (m : ℕ) :
    inclusionVec (by positivity : (0 : ℝ) ≤ m) (singleModeInitHm m) = singleModeInit :=
  PiLp.ext fun i => PeriodicSobolev.ext_coeff fun k => by
    simp only [singleModeInitHm, singleModeInit, modeVec, coeff_inclusionVec, PiLp.add_apply,
      PeriodicSobolev.coeff_add]
    split_ifs <;> simp [PeriodicSobolev.coeff_mode]

theorem singleModeInitHm_ne_zero (m : ℕ) : singleModeInitHm m ≠ 0 := fun h => by
  have h0 : singleModeInit = 0 := by rw [← inclusionVec_singleModeInitHm m, h, map_zero]
  have := norm_sq_singleModeInit; rw [h0, norm_zero] at this; norm_num at this

theorem isRealVec_singleModeInitHm (m : ℕ) : IsRealVec (singleModeInitHm m) := fun i k => by
  have := isRealVec_singleModeInit i k
  rwa [← inclusionVec_singleModeInitHm m, coeff_inclusionVec, coeff_inclusionVec] at this

theorem isDivFree_singleModeInitHm (m : ℕ) : IsDivFree (singleModeInitHm m) := fun k => by
  have := isDivFree_singleModeInit k
  simpa only [← inclusionVec_singleModeInitHm m, coeff_inclusionVec] using this

/-- Explicit global strong solution `e^{-ν (2π)² t} singleModeInitHm m` in `H^m(𝕋³)³`. -/
def singleModeSolutionHm (ν : ℝ) (m : ℕ) (t : ℝ) : PeriodicSobolevVec 3 m :=
  Real.exp (-ν * (2 * Real.pi) ^ 2 * t) • singleModeInitHm m

theorem isGlobalStrongSolution_singleMode {ν : ℝ} (hν : 0 < ν) {m : ℕ} (hm : 3 ≤ m) :
    IsGlobalStrongSolution ν (singleModeInitHm m) hm (singleModeSolutionHm ν m) := by
  have hconv_zero : lerayConvHm m hm (singleModeInitHm m) (singleModeInitHm m) = 0 := by
    apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
    have h1 := congrArg (fun x : PeriodicSobolevVec 3 (-3) => (x i).coeff k)
      (inclusionVec_lerayConvHm m hm (singleModeInitHm m) (singleModeInitHm m))
    simp only [coeff_inclusionVec, inclusionVec_singleModeInitHm] at h1
    rw [h1, PiLp.zero_apply, PeriodicSobolev.coeff_zero]
    rw [coeff_lerayConvCLM]
    -- In `singleModeInit`, only component `i = 1` is nonzero and only `k₁ = ±(1,0,0)` occur;
    -- hence `q 1 = 0` for all active modes, so `divConvectiveCoeff = 0`.
    have hdiv0 : ∀ l : Fin 3, divConvectiveCoeff singleModeInit singleModeInit l k = 0 := fun l => by
      unfold divConvectiveCoeff
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j = 1
      · subst hj
        by_cases hk1 : k 1 = 0
        · simp [torusFreq_apply, hk1]
        · apply mul_eq_zero_of_right
          refine (tsum_congr fun q => ?_).trans tsum_zero
          simp only [singleModeInit, modeVec, PiLp.add_apply, PeriodicSobolev.coeff_add]
          have hneg : -![1, 0, 0] = (![-1, 0, 0] : Fin 3 → ℤ) := by ext idx; fin_cases idx <;> rfl
          rw [hneg]
          by_cases hq : q = ![1, 0, 0] ∨ q = ![-1, 0, 0]
          · have hksub : k - q ≠ ![1, 0, 0] ∧ k - q ≠ ![-1, 0, 0] := by
              rcases hq with rfl | rfl <;> constructor <;> intro h <;>
                have h1 := congrFun h 1 <;> simp at h1 <;> exact hk1 h1
            have hkq_zero : (if l = 1 then PeriodicSobolev.mode 0 ![1, 0, 0] else 0).coeff (k - q) +
                (if l = 1 then PeriodicSobolev.mode 0 ![-1, 0, 0] else 0).coeff (k - q) = 0 := by
              by_cases hl : l = 1
              · subst hl; simp [PeriodicSobolev.coeff_mode, hksub.1, hksub.2]
              · simp [hl]
            rw [hkq_zero, mul_zero]
          · simp only [not_or] at hq
            have hq_zero : (PeriodicSobolev.mode 0 ![1, 0, 0]).coeff q +
                (PeriodicSobolev.mode 0 ![-1, 0, 0]).coeff q = 0 := by
              simp [PeriodicSobolev.coeff_mode, hq.1, hq.2]
            simp only [ite_true, hq_zero, zero_mul]
      · apply mul_eq_zero_of_right
        refine (tsum_congr fun q => ?_).trans tsum_zero
        simp [singleModeInit, modeVec, PiLp.add_apply, PeriodicSobolev.coeff_add, hj]
    simp [leraySymbol, hdiv0]
  intro T hT
  refine
    { isReal := fun t _ => isRealVec_smul_real _ (isRealVec_singleModeInitHm m)
      isDivFree := fun t _ => isDivFree_smul_real _ (isDivFree_singleModeInitHm m)
      init_eq := by simp [singleModeSolutionHm]
      continuousOn := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul continuousOn_const
      duhamel := fun t ht => by
        have hzero_int : ∫ s in (0 : ℝ)..t,
            heatSemigroupSmoothHm ν (t - s) m
              (lerayConvHm m hm (singleModeSolutionHm ν m s) (singleModeSolutionHm ν m s)) = 0 := by
          have : ∀ s, lerayConvHm m hm (singleModeSolutionHm ν m s) (singleModeSolutionHm ν m s) = 0 :=
            fun s => by
              change lerayConvHm m hm ((Real.exp (-ν * (2 * Real.pi) ^ 2 * s) : ℂ) • singleModeInitHm m)
                ((Real.exp (-ν * (2 * Real.pi) ^ 2 * s) : ℂ) • singleModeInitHm m) = 0
              simp [map_smul, hconv_zero]
          simp [this]
        rw [hzero_int, sub_zero]
        apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
        rw [coeff_heatSemigroup hν.le ht.1]
        change (Real.exp (-ν * (2 * Real.pi) ^ 2 * t) • singleModeInitHm m i).coeff k = _
        rw [coeff_smul_real]
        by_cases hk : k = ![1, 0, 0] ∨ k = -![1, 0, 0]
        · have htf : ‖torusFreq k‖ ^ 2 = (2 * Real.pi) ^ 2 := by
            rcases hk with rfl | rfl <;>
              (rw [norm_torusFreq_sq, Fin.sum_univ_three]; simp)
          simp [heatKernel, htf]
        · have hc0 : (singleModeInitHm m i).coeff k = 0 := by
            have := congrArg (fun x : PeriodicSobolevVec 3 0 => (x i).coeff k)
              (inclusionVec_singleModeInitHm m)
            simp only [coeff_inclusionVec] at this
            rw [this]
            simp only [singleModeInit, modeVec, PiLp.add_apply, PeriodicSobolev.coeff_add]
            have hneg : -![1, 0, 0] = (![-1, 0, 0] : Fin 3 → ℤ) := by ext idx; fin_cases idx <;> rfl
            simp only [not_or] at hk
            rw [hneg] at hk
            by_cases hi : i = 1
            · subst hi; simp [PeriodicSobolev.coeff_mode, hk.1, hk.2]
            · simp [hi]
          simp [hc0] }

theorem maximalStrongTime_singleMode_eq_top {ν : ℝ} (hν : 0 < ν) {m : ℕ} (hm : 3 ≤ m) :
    maximalStrongTime ν (singleModeInitHm m) hm = ⊤ :=
  eq_top_iff.mpr <| le_sSup ⟨singleModeSolutionHm ν m, ENNReal.zero_lt_top, fun t ht _ =>
    isGlobalStrongSolution_singleMode hν hm t ht⟩

/-- Two-mode divergence-free real initial datum `2 cos(2π x₁) e₂ + 2 cos(2π x₂) e₃` in `H^m(𝕋³)³`
with provably nonzero Leray–convective nonlinearity `B(u₀, u₀) ≠ 0`. -/
def crossModeInitHm (m : ℕ) : PeriodicSobolevVec 3 m :=
  singleModeInitHm m + (modeVec (m : ℝ) 2 ![0, 1, 0] + modeVec (m : ℝ) 2 (-(![0, 1, 0] : Fin 3 → ℤ)))

theorem inclusionVec_crossModeInitHm (m : ℕ) :
    inclusionVec (by positivity : (0 : ℝ) ≤ m) (crossModeInitHm m) = crossModeInit :=
  PiLp.ext fun i => PeriodicSobolev.ext_coeff fun k => by
    simp only [crossModeInitHm, crossModeInit, ← inclusionVec_singleModeInitHm m, modeVec,
      coeff_inclusionVec, PiLp.add_apply, PeriodicSobolev.coeff_add]
    split_ifs <;> simp [PeriodicSobolev.coeff_mode]

theorem isRealVec_crossModeInitHm (m : ℕ) : IsRealVec (crossModeInitHm m) := fun i k => by
  have := isRealVec_crossModeInit i k
  rwa [← inclusionVec_crossModeInitHm m, coeff_inclusionVec, coeff_inclusionVec] at this

theorem isDivFree_crossModeInitHm (m : ℕ) : IsDivFree (crossModeInitHm m) := fun k => by
  have := isDivFree_crossModeInit k
  simpa only [← inclusionVec_crossModeInitHm m, coeff_inclusionVec] using this

theorem lerayConvHm_crossModeInitHm_ne_zero {m : ℕ} (hm : 3 ≤ m) :
    lerayConvHm m hm (crossModeInitHm m) (crossModeInitHm m) ≠ 0 := fun h => by
  have h1 := inclusionVec_lerayConvHm m hm (crossModeInitHm m) (crossModeInitHm m)
  rw [h, map_zero, inclusionVec_crossModeInitHm] at h1
  exact lerayConvCLM_crossModeInit_ne_zero h1.symm

/-- Non-vacuous local strong solution on `[0, strongLifespan m ‖crossModeInitHm m‖]` with
provably nonzero initial convective nonlinearity. -/
theorem exists_strong_solution_crossMode {ν : ℝ} (hν : 0 < ν) {m : ℕ} (hm : 3 ≤ m) :
    ∃ u : ℝ → PeriodicSobolevVec 3 m,
      IsStrongSolution ν (crossModeInitHm m) hm (strongLifespan m ‖crossModeInitHm m‖) u ∧
      lerayConvHm m hm (u 0) (u 0) ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_strong_solution hν hm (isRealVec_crossModeInitHm m) (isDivFree_crossModeInitHm m)
  exact ⟨u, hu, by rw [hu.init_eq]; exact lerayConvHm_crossModeInitHm_ne_zero hm⟩

end

end TruthMines.Core.Analysis.FluidKinetic.NavierStokes
