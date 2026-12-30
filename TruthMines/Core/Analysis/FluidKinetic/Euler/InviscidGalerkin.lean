module

public import TruthMines.Core.Analysis.FluidKinetic.NavierStokes.Commutator

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Real.Pi.Bounds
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
# 3D Periodic Incompressible Euler: Inviscid Galerkin Limit and Local `H^m` Bounds

This module constructs global inviscid (`ν = 0`) Fourier–Leray Galerkin solutions for the
3D unforced incompressible Euler equations on `𝕋³ = (ℝ/ℤ)³`, proves exact kinetic-energy
conservation and uniform `N`-independent local `H^m` (`m ≥ 3`) bounds on
`[0, strongLifespan m ‖u₀‖]`, establishes a quantitative `L²` Cauchy estimate and passes to
the limit as `N → ∞`, and proves `L²` uniqueness for bounded `H^m` Euler solutions.

All proofs reuse `GalerkinSpace`, `galerkinRHS 0 N`, `GalerkinSolution 0 N`,
`galerkin_energy_eq_on`, `galerkin_unique`, `commutator_bound_galerkin`,
`strongLifespan`, `gronwall_continuous_le`, `lerayConvHm`, and `norm_inclusionVec_interp`
directly from `TruthMines.Core.Analysis.FluidKinetic.NavierStokes`.
-/

@[expose] public section

namespace TruthMines.Core.Analysis.FluidKinetic.Euler

open MeasureTheory Set Filter Topology ComplexConjugate
open scoped InnerProductSpace NNReal ENNReal TruthMines.Core.Geometry.EuclideanPeriodization
open TruthMines.Core.Analysis.FluidKinetic
open TruthMines.Core.Analysis.FluidKinetic.NavierStokes

noncomputable section

/-! ## Shared Helpers -/

theorem isRealVec_sub {s : ℝ} {u v : PeriodicSobolevVec 3 s}
    (hu : IsRealVec u) (hv : IsRealVec v) : IsRealVec (u - v) := fun i k => by
  rw [PiLp.sub_apply, PeriodicSobolev.coeff_sub, PeriodicSobolev.coeff_sub,
      map_sub, hu i k, hv i k]

theorem isRealVec_neg {s : ℝ} {u : PeriodicSobolevVec 3 s}
    (hu : IsRealVec u) : IsRealVec (-u) := fun i k => by
  rw [PiLp.neg_apply, PeriodicSobolev.coeff_neg, PeriodicSobolev.coeff_neg,
      map_neg, hu i k]

theorem isRealVec_inclusionVec {s t : ℝ} (hst : t ≤ s) {u : PeriodicSobolevVec 3 s}
    (hu : IsRealVec u) : IsRealVec (inclusionVec hst u) := fun i k => by
  simp only [coeff_inclusionVec]; exact hu i k

theorem isDivFree_add {s : ℝ} {u v : PeriodicSobolevVec 3 s}
    (hu : IsDivFree u) (hv : IsDivFree v) : IsDivFree (u + v) :=
  (isDivFree_iff_lerayProjCLM_eq_self (u + v)).mpr (by
    rw [map_add, (isDivFree_iff_lerayProjCLM_eq_self u).mp hu,
        (isDivFree_iff_lerayProjCLM_eq_self v).mp hv])

theorem isDivFree_sub {s : ℝ} {u v : PeriodicSobolevVec 3 s}
    (hu : IsDivFree u) (hv : IsDivFree v) : IsDivFree (u - v) :=
  (isDivFree_iff_lerayProjCLM_eq_self (u - v)).mpr (by
    rw [map_sub, (isDivFree_iff_lerayProjCLM_eq_self u).mp hu,
        (isDivFree_iff_lerayProjCLM_eq_self v).mp hv])

theorem isDivFree_neg {s : ℝ} {u : PeriodicSobolevVec 3 s}
    (hu : IsDivFree u) : IsDivFree (-u) :=
  (isDivFree_iff_lerayProjCLM_eq_self (-u)).mpr (by
    rw [map_neg, (isDivFree_iff_lerayProjCLM_eq_self u).mp hu])

theorem continuous_coeff_l2 (i : Fin 3) (k : Fin 3 → ℤ) :
    Continuous (fun u : PeriodicSobolevVec 3 0 => (u i).coeff k) := by
  have hlip : LipschitzWith 1 (fun u : PeriodicSobolevVec 3 0 => (u i).coeff k) :=
    LipschitzWith.of_dist_le_mul fun u v => by
      simp only [NNReal.coe_one, one_mul, dist_eq_norm]
      have hsq : ‖((u - v) i).coeff k‖ ^ 2 ≤ ‖(u - v) i‖ ^ 2 := by
        rw [PeriodicSobolev.norm_sq_eq_tsum]
        have hle := ((u - v) i).summable_norm_sq.le_tsum k (fun _ _ => by positivity)
        simpa only [Real.rpow_zero, one_mul] using hle
      have h1 : ‖(u i).coeff k - (v i).coeff k‖ ≤ ‖(u - v) i‖ := by
        have := le_of_sq_le_sq hsq (norm_nonneg _)
        simpa only [PiLp.sub_apply, PeriodicSobolev.coeff_sub] using this
      exact h1.trans (PiLp.norm_apply_le (u - v) i)
  exact hlip.continuous

theorem isDivFree_of_mem_galerkinSpace {N : ℕ} {u : PeriodicSobolevVec 3 0}
    (hu : u ∈ GalerkinSpace N) : IsDivFree u := by
  have := isDivFree_galerkinProj N 0 u
  rwa [hu.1] at this

theorem coeff_eq_zero_of_mem_galerkinSpace {N : ℕ} {u : PeriodicSobolevVec 3 0}
    (hu : u ∈ GalerkinSpace N) {k : Fin 3 → ℤ} (hk : k ∉ freqCube 3 N) (i : Fin 3) :
    (u i).coeff k = 0 := by
  rw [← hu.1, coeff_galerkinProj, ite_eq_right hk]

theorem coeff_lerayProjCLM_eq_self {s : ℝ} {u : PeriodicSobolevVec 3 s}
    (hdiv : IsDivFree u) (i : Fin 3) (k : Fin 3 → ℤ) :
    leraySymbol k (fun l => (u l).coeff k) i = (u i).coeff k := by
  have := congrArg (fun v : PeriodicSobolevVec 3 s => (v i).coeff k)
    ((isDivFree_iff_lerayProjCLM_eq_self u).mp hdiv)
  simpa only [coeff_lerayProjCLM] using this

theorem re_inner_lerayConvHm_eq_convectiveTrilinDiv {m : ℕ} (hm : 3 ≤ m)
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

theorem galerkinProj_inner_eq_right {N : ℕ} (u v : PeriodicSobolevVec 3 0) :
    ⟪galerkinProj N 0 u, v⟫_ℂ = ⟪u, galerkinProj N 0 v⟫_ℂ := by
  have hsum_of : ∀ (a b : PeriodicSobolev 3 0),
      Summable fun k : Fin 3 → ℤ => conj (a.coeff k) * b.coeff k := fun a b => by
    have ha : Summable fun k : Fin 3 → ℤ => ‖a.coeff k‖ ^ 2 := by
      simpa only [Real.rpow_zero, one_mul] using a.summable_norm_sq
    have hb : Summable fun k : Fin 3 → ℤ => ‖b.coeff k‖ ^ 2 := by
      simpa only [Real.rpow_zero, one_mul] using b.summable_norm_sq
    refine Summable.of_norm_bounded ((ha.add hb).div_const 2) fun k => ?_
    rw [norm_mul, Complex.norm_conj]
    nlinarith [sq_nonneg (‖a.coeff k‖ - ‖b.coeff k‖)]
  have hsumL : ∀ i : Fin 3,
      Summable fun k : Fin 3 → ℤ => conj ((galerkinProj N 0 u i).coeff k) * (v i).coeff k :=
    fun i => hsum_of (galerkinProj N 0 u i) (v i)
  have hsumR : ∀ i : Fin 3,
      Summable fun k : Fin 3 → ℤ => conj ((u i).coeff k) * (galerkinProj N 0 v i).coeff k :=
    fun i => hsum_of (u i) (galerkinProj N 0 v i)
  have hL : ⟪galerkinProj N 0 u, v⟫_ℂ =
      ∑' k : Fin 3 → ℤ, ∑ i : Fin 3, conj ((galerkinProj N 0 u i).coeff k) * (v i).coeff k := by
    rw [PiLp.inner_apply]
    simp_rw [PeriodicSobolev.inner_eq_tsum, Real.rpow_zero, Complex.ofReal_one, one_mul]
    exact (Summable.tsum_finsetSum fun i _ => hsumL i).symm
  have hR : ⟪u, galerkinProj N 0 v⟫_ℂ =
      ∑' k : Fin 3 → ℤ, ∑ i : Fin 3, conj ((u i).coeff k) * (galerkinProj N 0 v i).coeff k := by
    rw [PiLp.inner_apply]
    simp_rw [PeriodicSobolev.inner_eq_tsum, Real.rpow_zero, Complex.ofReal_one, one_mul]
    exact (Summable.tsum_finsetSum fun i _ => hsumR i).symm
  rw [hL, hR]
  refine tsum_congr fun k => ?_
  simp only [coeff_galerkinProj]
  by_cases hk : k ∈ freqCube 3 N
  · simp only [hk, ↓reduceIte]
    exact leraySymbol_inner_eq k (fun l => (u l).coeff k) (fun l => (v l).coeff k)
  · simp [hk]

theorem norm_tail_l2_le {N : ℕ} {s : ℝ} (hs : 1 ≤ s) {u : PeriodicSobolevVec 3 s}
    (hdiv : IsDivFree u) :
    ‖inclusionVec (by linarith : (0 : ℝ) ≤ s) u -
      galerkinProj N 0 (inclusionVec (by linarith : (0 : ℝ) ≤ s) u)‖ ≤
    ‖u‖ / ((N : ℝ) + 1) := by
  have h0s : (0 : ℝ) ≤ s := by linarith
  have hsq : ((N : ℝ) + 1) ^ 2 *
      ‖inclusionVec h0s u - galerkinProj N 0 (inclusionVec h0s u)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [PeriodicSobolev.norm_sq_eq_tsum, PeriodicSobolev.norm_sq_eq_tsum, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k => ?_)
      ((PeriodicSobolev.summable_norm_sq _).mul_left _) (PeriodicSobolev.summable_norm_sq _)
    simp only [Real.rpow_zero, one_mul, PiLp.sub_apply, PeriodicSobolev.coeff_sub,
      coeff_galerkinProj, coeff_inclusionVec]
    by_cases hk : k ∈ freqCube 3 N
    · rw [ite_eq_left hk, coeff_lerayProjCLM_eq_self hdiv i k, sub_self, norm_zero,
          zero_pow (by norm_num), mul_zero]
      positivity
    · rw [ite_eq_right hk, sub_zero]
      have hge : (2 * Real.pi * ((N : ℝ) + 1)) ^ 2 ≤ ‖torusFreq k‖ ^ 2 := by
        simpa only [Nat.cast_add, Nat.cast_one] using norm_torusFreq_sq_ge_of_not_mem_freqCube hk
      have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      have h1 : ((N : ℝ) + 1) ^ 2 ≤ 1 + ‖torusFreq k‖ ^ 2 := by
        have hsq_pi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [hpi]
        have : ((N : ℝ) + 1) ^ 2 ≤ (2 * Real.pi * ((N : ℝ) + 1)) ^ 2 := by
          rw [mul_pow]; exact le_mul_of_one_le_left (sq_nonneg _) hsq_pi
        linarith
      have h2 : 1 + ‖torusFreq k‖ ^ 2 ≤ (1 + ‖torusFreq k‖ ^ 2) ^ s := by
        calc 1 + ‖torusFreq k‖ ^ 2 = (1 + ‖torusFreq k‖ ^ 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 + ‖torusFreq k‖ ^ 2) ^ s :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖torusFreq k‖]) hs
      exact mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg _)
  have hsq' : ‖inclusionVec h0s u - galerkinProj N 0 (inclusionVec h0s u)‖ ^ 2 ≤
      (‖u‖ / ((N : ℝ) + 1)) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith
  exact le_of_sq_le_sq hsq' (by positivity)

theorem galerkinConvCLM_eq_proj_lerayConvHm {m N : ℕ} (hm : 3 ≤ m)
    {u : PeriodicSobolevVec 3 0} (hu : u ∈ GalerkinSpace N) :
    galerkinConvCLM N u u =
      galerkinProj N 0
        (inclusionVec (by linarith [show (3 : ℝ) ≤ m by exact_mod_cast hm] : (0 : ℝ) ≤ (m : ℝ) - 1)
          (lerayConvHm m hm (galerkinLift N (s := 0) (t := (m : ℝ)) u)
            (galerkinLift N (s := 0) (t := (m : ℝ)) u))) := by
  have h0m : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have h3m : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h0m1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  have hinc_u : inclusionVec h0m (galerkinLift N (s := 0) (t := (m : ℝ)) u) = u := by
    rw [inclusionVec_galerkinLift, hu.1]
  have hconv_eq := inclusionVec_lerayConvHm m hm
    (galerkinLift N (s := 0) (t := (m : ℝ)) u) (galerkinLift N (s := 0) (t := (m : ℝ)) u)
  rw [hinc_u] at hconv_eq
  apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
  rw [galerkinConvCLM_apply, coeff_galerkinLift, coeff_galerkinProj]
  by_cases hk : k ∈ freqCube 3 N
  · simp only [hk, ↓reduceIte]
    have hfun : (fun l => (lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3) u u l).coeff k) =
        fun l => (inclusionVec h0m1 (lerayConvHm m hm (galerkinLift N (s := 0) (t := (m : ℝ)) u)
          (galerkinLift N (s := 0) (t := (m : ℝ)) u)) l).coeff k := funext fun l => by
      have hl := congrArg (fun x : PeriodicSobolevVec 3 (-3) => (x l).coeff k) hconv_eq
      simpa only [coeff_inclusionVec] using hl.symm
    rw [hfun]
  · simp [hk]

/-- Pointwise `L^∞`-of-gradient bound for the convective trilinear form:
`|b_div(w, w, u)| ≤ 3 ‖∇ u‖_{L^∞} ‖w‖_{L²}²`. -/
theorem abs_convectiveTrilinDiv_self_gradInfNorm_le {w : PeriodicSobolevVec 3 0}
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
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3,
            ‖toL2VecEquiv 3 w j x‖ * ‖toL2VecEquiv 3 w i x‖ * gradInfNorm hm5 u := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          have h1 : |(toL2VecEquiv 3 w j x).re| ≤ ‖toL2VecEquiv 3 w j x‖ :=
            Complex.abs_re_le_norm _
          have h2' : |(toL2VecEquiv 3 w i x).re| ≤ ‖toL2VecEquiv 3 w i x‖ :=
            Complex.abs_re_le_norm _
          have h3 : |(toContinuousMapCLM h2 (partialDerivH3 j (u i)) x).re| ≤
              gradInfNorm hm5 u := by
            refine (Complex.abs_re_le_norm _).trans ?_
            have heq : toContinuousMapCLM h2 (partialDerivH3 j (u i)) x =
                toContinuousMapCLM (by linarith : (3 : ℝ) < 2 * (3 - 1))
                  (partialDerivCLM j (3 - 1)
                    (inclusionVec (by linarith : (3 : ℝ) - 1 + 1 ≤ 3) u i)) x := by
              rw [← (hasSum_toContinuousMapCLM_apply h2 _ x).tsum_eq,
                  ← (hasSum_toContinuousMapCLM_apply
                    (by linarith : (3 : ℝ) < 2 * (3 - 1)) _ x).tsum_eq]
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
    (Complex.reCLM.integrable_comp
      (L2.integrable_inner (toL2VecEquiv 3 w i) (toL2VecEquiv 3 w i))).congr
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

/-- Fundamental theorem of calculus on `[0, T]` with one-sided derivatives at endpoints. -/
theorem continuousOn_integral_hasDerivWithinAt_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : ℝ} (_hT : 0 ≤ T) {f : ℝ → E}
    (hf : ContinuousOn f (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => ∫ τ in (0 : ℝ)..s, f τ) (f t) (Icc 0 T) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousWithinAt_iff.mp (hf t ht) (ε / 2) (half_pos hε)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds t hδ] with s hst hs
  have hne : s - t ≠ 0 := sub_ne_zero.mpr hs.2
  have h0t : IntervalIntegrable f volume 0 t :=
    (hf.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hts_int : IntervalIntegrable f volume t s := by
    rcases le_total t s with hts | hst'
    · exact (hf.mono (Icc_subset_Icc ht.1 hs.1.2)).intervalIntegrable_of_Icc hts
    · exact ((hf.mono (Icc_subset_Icc hs.1.1 ht.2)).intervalIntegrable_of_Icc hst').symm
  have hsplit : (∫ τ in (0 : ℝ)..s, f τ) - (∫ τ in (0 : ℝ)..t, f τ) = ∫ τ in t..s, f τ := by
    have := intervalIntegral.integral_add_adjacent_intervals h0t hts_int
    exact eq_sub_of_add_eq' this |>.symm |> fun h => by rw [← this]; abel
  have hconst : (s - t) • f t = ∫ _τ in t..s, f t := by simp [intervalIntegral.integral_const]
  rw [dist_eq_norm, slope_def_module]
  have hrew : (s - t)⁻¹ • ((∫ τ in (0 : ℝ)..s, f τ) - (∫ τ in (0 : ℝ)..t, f τ)) - f t =
      (s - t)⁻¹ • ∫ τ in t..s, (f τ - f t) := by
    rw [hsplit, intervalIntegral.integral_sub hts_int intervalIntegrable_const,
        ← hconst, smul_sub, inv_smul_smul₀ hne]
  rw [hrew, norm_smul, norm_inv, Real.norm_eq_abs]
  have hbd : ‖∫ τ in t..s, (f τ - f t)‖ ≤ (ε / 2) * |s - t| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => ?_
    have hτ_mem : τ ∈ Icc 0 T := by
      rcases le_total t s with hts | hst'
      · rw [uIoc_of_le hts] at hτ; exact ⟨ht.1.trans hτ.1.le, hτ.2.trans hs.1.2⟩
      · rw [uIoc_of_ge hst'] at hτ; exact ⟨hs.1.1.trans hτ.1.le, hτ.2.trans ht.2⟩
    have hτ_dist : dist τ t < δ := by
      rw [Metric.mem_ball, Real.dist_eq] at hst
      rw [Real.dist_eq]
      rcases le_total t s with hts | hst'
      · rw [uIoc_of_le hts] at hτ
        rw [abs_of_pos (sub_pos.mpr hτ.1)]
        rw [abs_of_nonneg (sub_nonneg.mpr hts)] at hst
        linarith [hτ.2]
      · rw [uIoc_of_ge hst'] at hτ
        rw [abs_of_nonpos (sub_nonpos.mpr hτ.2)]
        rw [abs_of_nonpos (sub_nonpos.mpr hst')] at hst
        linarith [hτ.1]
    exact (by rw [← dist_eq_norm]; exact (hdist hτ_mem hτ_dist).le)
  calc |s - t|⁻¹ * ‖∫ τ in t..s, (f τ - f t)‖
      ≤ |s - t|⁻¹ * ((ε / 2) * |s - t|) := mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = ε / 2 := by field_simp [abs_ne_zero.mpr hne]
    _ < ε := half_lt_self hε

/-- Bounded bilinear convective operator `B : H²(𝕋³)³ × H²(𝕋³)³ → H¹(𝕋³)³`
(used to establish `L²` continuity of the convective term from `H²` continuity). -/
def lerayConvH2 :
    PeriodicSobolevVec 3 2 →L[ℂ] PeriodicSobolevVec 3 2 →L[ℂ] PeriodicSobolevVec 3 1 :=
  have h2_alg : (3 : ℝ) < 2 * (2 : ℝ) := by norm_num
  let divOp : PeriodicSobolevVec 3 2 →L[ℂ] PeriodicSobolevVec 3 2 →L[ℂ] PeriodicSobolevVec 3 1 :=
    LinearMap.mkContinuous₂
      { toFun := fun u =>
          { toFun := fun v => WithLp.toLp 2 fun i : Fin 3 =>
              ∑ j : Fin 3, partialDerivCLM j 1
                (PeriodicSobolev.inclusionCLM (by norm_num : (1 : ℝ) + 1 ≤ 2)
                  (mulCLM h2_alg (u j) (v i)))
            map_add' := fun v₁ v₂ => PiLp.ext fun i => by simp [map_add, Finset.sum_add_distrib]
            map_smul' := fun c v => PiLp.ext fun i => by simp [map_smul, Finset.smul_sum] }
        map_add' := fun u₁ u₂ => LinearMap.ext fun v => PiLp.ext fun i => by
          simp [map_add, Finset.sum_add_distrib]
        map_smul' := fun c u => LinearMap.ext fun v => PiLp.ext fun i => by
          simp [map_smul, Finset.smul_sum] }
      (3 * sobolevAlgebraConst 3 2)
      (fun u v => by
        have halg_nn : 0 ≤ sobolevAlgebraConst 3 2 := by
          unfold sobolevAlgebraConst
          exact mul_nonneg (mul_nonneg (by norm_num) (sobolevSubaddConst_pos _).le)
            (sobolevEmbedConst_nonneg 3 2)
        have hsq : ‖WithLp.toLp 2 (fun i : Fin 3 =>
              ∑ j : Fin 3, partialDerivCLM j 1
                (PeriodicSobolev.inclusionCLM (by norm_num : (1 : ℝ) + 1 ≤ 2)
                  (mulCLM h2_alg (u j) (v i))))‖ ^ 2 ≤
            (3 * sobolevAlgebraConst 3 2 * ‖u‖ * ‖v‖) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          calc ∑ i : Fin 3, ‖∑ j : Fin 3, partialDerivCLM j 1
                  (PeriodicSobolev.inclusionCLM (by norm_num : (1 : ℝ) + 1 ≤ 2)
                    (mulCLM h2_alg (u j) (v i)))‖ ^ 2
              ≤ ∑ i : Fin 3, (3 * sobolevAlgebraConst 3 2 * ‖u‖ * ‖v i‖) ^ 2 := by
                refine Finset.sum_le_sum fun i _ => ?_
                have h1 : ‖∑ j : Fin 3, partialDerivCLM j 1
                      (PeriodicSobolev.inclusionCLM (by norm_num : (1 : ℝ) + 1 ≤ 2)
                        (mulCLM h2_alg (u j) (v i)))‖ ≤
                    3 * sobolevAlgebraConst 3 2 * ‖u‖ * ‖v i‖ := by
                  calc _ ≤ ∑ j : Fin 3, ‖partialDerivCLM j 1
                            (PeriodicSobolev.inclusionCLM (by norm_num : (1 : ℝ) + 1 ≤ 2)
                              (mulCLM h2_alg (u j) (v i)))‖ := norm_sum_le _ _
                    _ ≤ ∑ _j : Fin 3, sobolevAlgebraConst 3 2 * ‖u‖ * ‖v i‖ := by
                        refine Finset.sum_le_sum fun j _ => ?_
                        calc _ ≤ ‖mulCLM h2_alg (u j) (v i)‖ :=
                                (norm_partialDerivCLM_le j _ _).trans
                                  (PeriodicSobolev.norm_inclusionCLM_le _ _)
                          _ ≤ sobolevAlgebraConst 3 2 * ‖u j‖ * ‖v i‖ := by
                              rw [mulCLM_apply]
                              exact FluidKinetic.norm_mul_le h2_alg (u j) (v i)
                          _ ≤ sobolevAlgebraConst 3 2 * ‖u‖ * ‖v i‖ :=
                              mul_le_mul_of_nonneg_right
                                (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u j) halg_nn)
                                (norm_nonneg (v i))
                    _ = 3 * sobolevAlgebraConst 3 2 * ‖u‖ * ‖v i‖ := by simp; ring
                exact pow_le_pow_left₀ (norm_nonneg _) h1 2
            _ = (3 * sobolevAlgebraConst 3 2 * ‖u‖ * ‖v‖) ^ 2 := by
                simp_rw [mul_pow, ← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2]
        exact le_of_sq_le_sq hsq
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) halg_nn) (norm_nonneg u))
            (norm_nonneg v)))
  (ContinuousLinearMap.compL ℂ (PeriodicSobolevVec 3 2)
    (PeriodicSobolevVec 3 1) (PeriodicSobolevVec 3 1)
    (lerayProjCLM 3 1)).comp divOp

theorem inclusionVec_lerayConvH2_eq {m : ℕ} (hm : 3 ≤ m)
    (u v : PeriodicSobolevVec 3 m) :
    inclusionVec (by linarith [show (3 : ℝ) ≤ m by exact_mod_cast hm] : (0 : ℝ) ≤ (m : ℝ) - 1)
      (lerayConvHm m hm u v) =
    inclusionVec (by norm_num : (0 : ℝ) ≤ 1)
      (lerayConvH2
        (inclusionVec (by exact_mod_cast (by omega : 2 ≤ m) : (2 : ℝ) ≤ m) u)
        (inclusionVec (by exact_mod_cast (by omega : 2 ≤ m) : (2 : ℝ) ≤ m) v)) := by
  have hm_alg : (3 : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : 3 < 2 * m)
  have h2_alg : (3 : ℝ) < 2 * (2 : ℝ) := by norm_num
  have h2m : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
  have h0m : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hconv_m := inclusionVec_lerayConvHm m hm u v
  apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
  have h1 := congrArg (fun x : PeriodicSobolevVec 3 (-3) => (x i).coeff k) hconv_m
  simp only [coeff_inclusionVec] at h1 ⊢
  rw [h1, coeff_lerayConvCLM]
  unfold lerayConvH2
  simp only [ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
    LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk, coeff_lerayProjCLM]
  congr 1; funext l
  rw [PeriodicSobolev.coeff_sum]
  unfold divConvectiveCoeff
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_partialDerivCLM, PeriodicSobolev.coeff_inclusionCLM, mulCLM_apply,
      coeff_mul h2_alg]
  simp only [coeff_inclusionVec]

theorem continuousOn_inclusionVec_of_bounded {m : ℕ} (hm : 3 ≤ m) {T r : ℝ}
    (hr0 : 0 ≤ r) (hrm : r < m) {u : ℝ → PeriodicSobolevVec 3 m}
    {M : ℝ} (hbd : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ M)
    (hcont : ContinuousOn (fun t => inclusionVec (Nat.cast_nonneg m) (u t)) (Icc 0 T)) :
    ContinuousOn (fun t => inclusionVec hrm.le (u t)) (Icc 0 T) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hM_nn : 0 ≤ max M 0 := le_max_right M 0
  have hM_ge : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ max M 0 := fun t ht => (hbd t ht).trans (le_max_left M 0)
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  have hθ_pos : 0 < 1 - r / m := by rw [sub_pos, div_lt_one hm_pos]; exact hrm
  let K : ℝ := (2 * max M 0 + 1) ^ (r / m)
  have hK_pos : 0 < K := Real.rpow_pos_of_pos (by linarith) _
  let δ0 : ℝ := (ε / (2 * K)) ^ (1 / (1 - r / m))
  have hδ0_pos : 0 < δ0 := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousOn_iff.mp hcont t ht δ0 hδ0_pos
  refine ⟨δ, hδ, fun s hs hst => ?_⟩
  rw [dist_eq_norm]
  have hint := norm_inclusionVec_interp hm_pos hr0 hrm.le (u s - u t)
  rw [map_sub, map_sub] at hint
  have hsub_hm : ‖u s - u t‖ ≤ 2 * max M 0 + 1 := by
    calc ‖u s - u t‖ ≤ ‖u s‖ + ‖u t‖ := norm_sub_le _ _
      _ ≤ max M 0 + max M 0 := add_le_add (hM_ge s hs) (hM_ge t ht)
      _ ≤ 2 * max M 0 + 1 := by linarith
  have hsub_l2 : ‖inclusionVec (Nat.cast_nonneg m) (u s) -
      inclusionVec (Nat.cast_nonneg m) (u t)‖ ≤ δ0 := by
    rw [← dist_eq_norm]; exact (hdist s hs hst).le
  have hpow1 : ‖inclusionVec (Nat.cast_nonneg m) (u s) -
      inclusionVec (Nat.cast_nonneg m) (u t)‖ ^ (1 - r / m) ≤ ε / (2 * K) := by
    calc _ ≤ δ0 ^ (1 - r / m) := Real.rpow_le_rpow (norm_nonneg _) hsub_l2 hθ_pos.le
      _ = ε / (2 * K) := by
          dsimp only [δ0]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ_pos.ne', Real.rpow_one]
  have hpow2 : ‖u s - u t‖ ^ (r / m) ≤ K :=
    Real.rpow_le_rpow (norm_nonneg _) hsub_hm (div_nonneg hr0 hm_pos.le)
  calc ‖inclusionVec hrm.le (u s) - inclusionVec hrm.le (u t)‖
      ≤ ‖inclusionVec (Nat.cast_nonneg m) (u s) -
          inclusionVec (Nat.cast_nonneg m) (u t)‖ ^ (1 - r / m) *
          ‖u s - u t‖ ^ (r / m) := hint
    _ ≤ (ε / (2 * K)) * K := mul_le_mul hpow1 hpow2 (by positivity) (by positivity)
    _ = ε / 2 := by field_simp [hK_pos.ne']
    _ < ε := half_lt_self hε

theorem continuousOn_lerayConvHm_l2_of_bounded {m : ℕ} (hm : 3 ≤ m) {T : ℝ}
    {u : ℝ → PeriodicSobolevVec 3 m} {M : ℝ} (hbd : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ M)
    (hcont : ContinuousOn (fun t => inclusionVec (Nat.cast_nonneg m) (u t)) (Icc 0 T)) :
    ContinuousOn (fun t =>
      inclusionVec (by linarith [show (3 : ℝ) ≤ m by exact_mod_cast hm] : (0 : ℝ) ≤ (m : ℝ) - 1)
        (lerayConvHm m hm (u t) (u t))) (Icc 0 T) := by
  have h2m_lt : (2 : ℝ) < m := by exact_mod_cast (by omega : 2 < m)
  have hu2 : ContinuousOn (fun t => inclusionVec h2m_lt.le (u t)) (Icc 0 T) :=
    continuousOn_inclusionVec_of_bounded hm (by norm_num) h2m_lt hbd hcont
  refine ContinuousOn.congr
    ((inclusionVec (by norm_num : (0 : ℝ) ≤ 1)).continuous.comp_continuousOn
      ((lerayConvH2.continuous.comp_continuousOn hu2).clm_apply hu2))
    fun t _ => inclusionVec_lerayConvH2_eq hm (u t) (u t)

theorem gradInfNorm_inclusionVec {s t : ℝ} (hs : 5 < 2 * s) (ht : 5 < 2 * t)
    (hts : t ≤ s) (u : PeriodicSobolevVec 3 s) :
    gradInfNorm hs u = gradInfNorm ht (inclusionVec hts u) := by
  unfold gradInfNorm
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  refine congrArg (fun f : C(UnitAddTorus (Fin 3), ℂ) => ‖f‖) ?_
  ext x
  rw [← (hasSum_toContinuousMapCLM_apply (by linarith : (3 : ℝ) < 2 * (s - 1)) _ x).tsum_eq,
      ← (hasSum_toContinuousMapCLM_apply (by linarith : (3 : ℝ) < 2 * (t - 1)) _ x).tsum_eq]
  exact tsum_congr fun k => by simp [coeff_partialDerivCLM]

theorem continuousOn_gradInfNorm_of_bounded {m : ℕ} (hm : 3 ≤ m) {T : ℝ}
    {u : ℝ → PeriodicSobolevVec 3 m} {M : ℝ} (hbd : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ M)
    (hcont : ContinuousOn (fun t => inclusionVec (Nat.cast_nonneg m) (u t)) (Icc 0 T)) :
    let hm5 : (5 : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : 5 < 2 * m)
    ContinuousOn (fun t => gradInfNorm hm5 (u t)) (Icc 0 T) := by
  intro hm5
  have h3m : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hr_lt : (11 / 4 : ℝ) < m := by linarith
  have hr5 : (5 : ℝ) < 2 * (11 / 4 : ℝ) := by norm_num
  have hur : ContinuousOn (fun t => inclusionVec hr_lt.le (u t)) (Icc 0 T) :=
    continuousOn_inclusionVec_of_bounded hm (by norm_num) hr_lt hbd hcont
  exact ((continuous_gradInfNorm hr5).comp_continuousOn hur).congr fun t _ =>
    gradInfNorm_inclusionVec hm5 hr5 hr_lt.le (u t)

/-! ## Inviscid (`ν = 0`) Galerkin Global Existence and Exact Energy Conservation -/

private theorem norm_galerkinRHS_zero_sub_le (N : ℕ) {M : ℝ}
    {x y : GalerkinSpace N} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    ‖galerkinRHS 0 N x - galerkinRHS 0 N y‖ ≤ 2 * ‖galerkinConvCLM N‖ * M * ‖x - y‖ := by
  have hdiff : (galerkinRHS 0 N x - galerkinRHS 0 N y).1 =
      -(galerkinConvCLM N (x.1 - y.1) x.1 + galerkinConvCLM N y.1 (x.1 - y.1)) := by
    change (-(0 : ℝ) • galerkinStokesCLM N x.1 - galerkinConvCLM N x.1 x.1) -
        (-(0 : ℝ) • galerkinStokesCLM N y.1 - galerkinConvCLM N y.1 y.1) = _
    simp only [neg_zero, zero_smul, zero_sub]
    rw [map_sub (galerkinConvCLM N), sub_apply, map_sub (galerkinConvCLM N y.1)]
    abel
  change ‖(galerkinRHS 0 N x - galerkinRHS 0 N y).1‖ ≤ _
  rw [hdiff, norm_neg]
  have h2 : ‖galerkinConvCLM N (x.1 - y.1) x.1‖ ≤ ‖galerkinConvCLM N‖ * M * ‖x - y‖ := by
    calc ‖galerkinConvCLM N (x.1 - y.1) x.1‖
        ≤ ‖galerkinConvCLM N‖ * ‖x.1 - y.1‖ * ‖x.1‖ := (galerkinConvCLM N).le_opNorm₂ _ _
      _ ≤ ‖galerkinConvCLM N‖ * ‖x - y‖ * M := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = ‖galerkinConvCLM N‖ * M * ‖x - y‖ := by ring
  have h3 : ‖galerkinConvCLM N y.1 (x.1 - y.1)‖ ≤ ‖galerkinConvCLM N‖ * M * ‖x - y‖ := by
    calc ‖galerkinConvCLM N y.1 (x.1 - y.1)‖
        ≤ ‖galerkinConvCLM N‖ * ‖y.1‖ * ‖x.1 - y.1‖ := (galerkinConvCLM N).le_opNorm₂ _ _
      _ ≤ ‖galerkinConvCLM N‖ * M * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hy (norm_nonneg (galerkinConvCLM N))) (norm_nonneg _)
  exact (norm_add_le _ _).trans (by linarith)

private theorem exists_euler_galerkin_step {N : ℕ} (M : ℝ) (hM : 0 ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (t₀ : ℝ) (x : GalerkinSpace N), ‖x‖ ≤ M →
      ∃ f : ℝ → GalerkinSpace N, f t₀ = x ∧
        ∀ t ∈ Icc t₀ (t₀ + δ), HasDerivWithinAt f (galerkinRHS 0 N (f t)) (Icc t₀ (t₀ + δ)) t := by
  let R : ℝ := M + 1
  have hR : 0 ≤ R := by linarith
  let L : ℝ := ‖galerkinConvCLM N‖ * R ^ 2
  let Kval : ℝ := 2 * ‖galerkinConvCLM N‖ * R
  let δ : ℝ := 1 / (L + 1)
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun t₀ x hx => ?_⟩
  let K : NNReal := ⟨Kval, by positivity⟩
  let Lnn : NNReal := ⟨L, by positivity⟩
  let tmin : Icc t₀ (t₀ + δ) := ⟨t₀, le_rfl, by linarith⟩
  have hpl : IsPicardLindelof (fun _ : ℝ => galerkinRHS 0 N) tmin x 1 0 Lnn K :=
    { lipschitzOnWith := fun _ _ =>
        LipschitzOnWith.of_dist_le_mul fun y hy z hz => by
          rw [dist_eq_norm, dist_eq_norm]
          have hyR : ‖y‖ ≤ R := (norm_le_insert' y x).trans (by
            have hd : ‖y - x‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_eq_norm] at hy
            linarith)
          have hzR : ‖z‖ ≤ R := (norm_le_insert' z x).trans (by
            have hd : ‖z - x‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_eq_norm] at hz
            linarith)
          exact norm_galerkinRHS_zero_sub_le N hyR hzR
      continuousOn := fun _ _ => continuousOn_const
      norm_le := fun _ _ y hy => by
        have hyR : ‖y‖ ≤ R := (norm_le_insert' y x).trans (by
          have hd : ‖y - x‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_eq_norm] at hy
          linarith)
        change ‖-(0 : ℝ) • galerkinStokesCLM N y.1 - galerkinConvCLM N y.1 y.1‖ ≤ L
        simp only [neg_zero, zero_smul, zero_sub, norm_neg]
        calc ‖galerkinConvCLM N y.1 y.1‖
            ≤ ‖galerkinConvCLM N‖ * ‖y.1‖ * ‖y.1‖ := (galerkinConvCLM N).le_opNorm₂ _ _
          _ ≤ ‖galerkinConvCLM N‖ * R * R :=
              mul_le_mul (mul_le_mul_of_nonneg_left hyR (norm_nonneg (galerkinConvCLM N)))
                hyR (norm_nonneg _) (by positivity)
          _ = L := by dsimp only [L]; ring
      mul_max_le := by
        have hsub : max (t₀ + δ - t₀) (t₀ - t₀) = δ := by simp [max_eq_left hδ.le]
        change L * max (t₀ + δ - t₀) (t₀ - t₀) ≤ 1 - 0
        rw [hsub, sub_zero]
        dsimp only [δ]
        rw [mul_one_div, div_le_one (by positivity)]
        linarith }
  have hxmem : x ∈ Metric.closedBall x 0 := Metric.mem_closedBall_self le_rfl
  obtain ⟨β, hβ⟩ := ODE.FunSpace.exists_isFixedPt_next hpl hxmem
  let f : ℝ → GalerkinSpace N := β.compProj
  have hf0 : f t₀ = x := by
    change β.compProj t₀ = x
    rw [ODE.FunSpace.compProj_val (t := tmin), ← hβ]
    exact ODE.FunSpace.next_apply₀ hpl hxmem β
  refine ⟨f, hf0, fun t ht => ?_⟩
  have hdw := ODE.hasDerivWithinAt_picard_Icc
    (⟨le_rfl, by linarith⟩ : t₀ ∈ Icc t₀ (t₀ + δ))
    hpl.continuousOn_uncurry
    β.continuous_compProj.continuousOn
    (fun _ _ => β.compProj_mem_closedBall hpl.mul_max_le)
    x ht
  refine hdw.congr_of_mem (fun t' ht' => ?_) ht
  change β.compProj t' = _
  nth_rw 1 [← hβ]
  rw [ODE.FunSpace.compProj_of_mem ht']
  exact ODE.FunSpace.next_apply hpl hxmem β

/-- **Global existence of inviscid (`ν = 0`) Galerkin solutions** on `[0, ∞)` for every
truncation level `N : ℕ` and real-valued initial datum `u₀ ∈ L²(𝕋³)³`. -/
theorem exists_euler_galerkin_solution (N : ℕ)
    {u₀ : PeriodicSobolevVec 3 0} (hu₀ : IsRealVec u₀) :
    Nonempty (GalerkinSolution 0 N u₀) := by
  let x₀ : GalerkinSpace N :=
    ⟨galerkinProj N 0 u₀, galerkinProj_idem N 0 u₀, isRealVec_galerkinProj N hu₀⟩
  obtain ⟨δ, hδ, hstep⟩ := exists_euler_galerkin_step (N := N) ‖x₀‖ (norm_nonneg x₀)
  have hind : ∀ n : ℕ, ∃ f : ℝ → GalerkinSpace N, f 0 = x₀ ∧
      (∀ t ∈ Icc (0 : ℝ) (n * δ), HasDerivWithinAt f (galerkinRHS 0 N (f t)) (Icc 0 (n * δ)) t) ∧
      (∀ t ∈ Icc (0 : ℝ) (n * δ), ‖f t‖ ≤ ‖x₀‖) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ => x₀, rfl, ?_, fun _ _ => le_rfl⟩
      intro t ht
      have hset : Icc (0 : ℝ) ((0 : ℕ) * δ) = {0} := by simp
      rw [hset] at ht ⊢
      rw [mem_singleton_iff.mp ht, hasDerivWithinAt_iff_tendsto_slope]
      simp
    | succ n ih =>
      obtain ⟨f, hf0, hf, hfnorm⟩ := ih
      have hend : (n : ℝ) * δ ∈ Icc (0 : ℝ) (n * δ) := ⟨by positivity, le_rfl⟩
      obtain ⟨g, hg0, hg⟩ := hstep ((n : ℝ) * δ) (f (n * δ)) (hfnorm _ hend)
      let h : ℝ → GalerkinSpace N := fun t => if t ≤ n * δ then f t else g t
      have hh0 : h 0 = x₀ := by simp [h, show (0 : ℝ) ≤ n * δ by positivity, hf0]
      have hderiv : ∀ t ∈ Icc (0 : ℝ) (((n + 1 : ℕ) : ℝ) * δ),
          HasDerivWithinAt h (galerkinRHS 0 N (h t)) (Icc 0 (((n + 1 : ℕ) : ℝ) * δ)) t := by
        intro t ht
        push_cast at ht ⊢
        rw [add_mul, one_mul] at ht ⊢
        by_cases hlt : t < n * δ
        · have h1 := hf t ⟨ht.1, hlt.le⟩
          have hmem : Icc (0 : ℝ) (n * δ) ∈ 𝓝[Icc (0 : ℝ) (n * δ + δ)] t := by
            rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
            exact ⟨Iio (n * δ), Iio_mem_nhds hlt, fun s hs => ⟨hs.2.1, hs.1.le⟩⟩
          have heq : EqOn h f (Icc 0 (n * δ)) := fun s hs => by simp [h, hs.2]
          have h2 : HasDerivWithinAt h (galerkinRHS 0 N (h t)) (Icc 0 (n * δ)) t := by
            simpa only [heq ⟨ht.1, hlt.le⟩] using h1.congr heq (heq ⟨ht.1, hlt.le⟩)
          exact h2.mono_of_mem_nhdsWithin hmem
        · by_cases hgt : (n : ℝ) * δ < t
          · have h1 := hg t ⟨hgt.le, ht.2⟩
            have hmem : Icc ((n : ℝ) * δ) (n * δ + δ) ∈ 𝓝[Icc (0 : ℝ) (n * δ + δ)] t := by
              rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
              exact ⟨Ioi (n * δ), Ioi_mem_nhds hgt, fun s hs => ⟨hs.1.le, hs.2.2⟩⟩
            have heq : EqOn h g (Icc (n * δ) (n * δ + δ)) := fun s hs => by
              dsimp only [h]
              split_ifs with hle
              · rw [le_antisymm hle hs.1, hg0]
              · rfl
            have h2 : HasDerivWithinAt h (galerkinRHS 0 N (h t)) (Icc (n * δ) (n * δ + δ)) t := by
              simpa only [heq ⟨hgt.le, ht.2⟩] using h1.congr heq (heq ⟨hgt.le, ht.2⟩)
            exact h2.mono_of_mem_nhdsWithin hmem
          · have hteq : t = n * δ := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
            subst hteq
            have hleft : HasDerivWithinAt h (galerkinRHS 0 N (h (n * δ)))
                (Icc 0 (n * δ)) (n * δ) := by
              have heq : EqOn h f (Icc 0 (n * δ)) := fun s hs => by simp [h, hs.2]
              simpa only [heq hend] using (hf (n * δ) hend).congr heq (heq hend)
            have hright : HasDerivWithinAt h (galerkinRHS 0 N (h (n * δ)))
                (Icc (n * δ) (n * δ + δ)) (n * δ) := by
              have heq : EqOn h g (Icc (n * δ) (n * δ + δ)) := fun s hs => by
                dsimp only [h]
                split_ifs with hle
                · rw [le_antisymm hle hs.1, hg0]
                · rfl
              have htend : (n : ℝ) * δ ∈ Icc (n * δ) (n * δ + δ) := ⟨le_rfl, by linarith⟩
              simpa only [heq htend] using (hg (n * δ) htend).congr heq (heq htend)
            have hunion : Icc (0 : ℝ) (n * δ) ∪ Icc (n * δ) (n * δ + δ) = Icc 0 (n * δ + δ) :=
              Icc_union_Icc_eq_Icc (by positivity) (by linarith)
            rw [← hunion]
            exact hleft.union hright
      have hnorm : ∀ t ∈ Icc (0 : ℝ) (((n + 1 : ℕ) : ℝ) * δ), ‖h t‖ ≤ ‖x₀‖ := fun t ht => by
        have hen := galerkin_energy_eq_on (hab := ht.1)
          (fun s hs => (hderiv s ⟨hs.1, hs.2.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2))
        have hsq : ‖(h t).1‖ ^ 2 ≤ ‖x₀.1‖ ^ 2 := by rw [← hh0]; linarith
        exact le_of_sq_le_sq hsq (norm_nonneg x₀)
      exact ⟨h, hh0, hderiv, hnorm⟩
  choose F hF0 hFderiv _hFnorm using hind
  have hF_agree : ∀ {m n : ℕ} {t : ℝ}, m ≤ n → t ∈ Icc (0 : ℝ) (m * δ) → F m t = F n t := by
    intro m n t hmn ht
    have hmn_δ : (m : ℝ) * δ ≤ (n : ℝ) * δ := by gcongr
    exact galerkin_unique (T := (m : ℝ) * δ) (by rw [hF0 m, hF0 n]) (hFderiv m)
      (fun s hs => (hFderiv n s ⟨hs.1, hs.2.trans hmn_δ⟩).mono (Icc_subset_Icc_right hmn_δ)) ht
  let idx : ℝ → ℕ := fun t => Nat.floor (t / δ) + 1
  let u : ℝ → GalerkinSpace N := fun t => F (idx t) t
  have hu_eq : ∀ (n : ℕ) {t : ℝ}, t ∈ Icc (0 : ℝ) (n * δ) → u t = F n t := by
    intro n t ht
    dsimp only [u]
    have htid : t < (idx t : ℝ) * δ := by
      have h1 : t / δ < (idx t : ℝ) := by
        dsimp only [idx]; push_cast; exact Nat.lt_floor_add_one (t / δ)
      rwa [div_lt_iff₀ hδ] at h1
    rcases le_total (idx t) n with hle | hge
    · exact hF_agree hle ⟨ht.1, htid.le⟩
    · exact (hF_agree hge ht).symm
  refine ⟨⟨u, ?_, ?_⟩⟩
  · rw [hu_eq 0 ⟨le_rfl, by simp⟩, hF0 0]
  · intro t ht
    let n : ℕ := idx t
    have hlt : t < (n : ℝ) * δ := by
      have h1 : t / δ < (n : ℝ) := by
        dsimp only [n, idx]; push_cast; exact Nat.lt_floor_add_one (t / δ)
      rwa [div_lt_iff₀ hδ] at h1
    have hmem : Icc (0 : ℝ) (n * δ) ∈ 𝓝[Ici (0 : ℝ)] t := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Iio (n * δ), Iio_mem_nhds hlt, fun s hs => ⟨hs.2, hs.1.le⟩⟩
    have heq : EqOn u (F n) (Icc 0 (n * δ)) := fun s hs => hu_eq n hs
    have hder : HasDerivWithinAt u (galerkinRHS 0 N (u t)) (Icc 0 (n * δ)) t := by
      simpa only [heq ⟨ht, hlt.le⟩] using (hFderiv n t ⟨ht, hlt.le⟩).congr heq (heq ⟨ht, hlt.le⟩)
    exact hder.mono_of_mem_nhdsWithin hmem

/-- Exact kinetic-energy conservation for inviscid Galerkin solutions. -/
theorem euler_galerkin_energy_eq {N : ℕ} {u₀ : PeriodicSobolevVec 3 0}
    (S : GalerkinSolution 0 N u₀) {t : ℝ} (ht : 0 ≤ t) :
    ‖(S.traj t).1‖ ^ 2 = ‖galerkinProj N 0 u₀‖ ^ 2 := by
  have h := galerkin_energy_eq S ht
  linarith

/-! ## Higher-Order (`H^m`) Inviscid Galerkin Energy, Grönwall, and Local Bounds -/

/-- Higher-order `H^m` energy inequality for inviscid Galerkin solutions (`m ≥ 3`). -/
theorem euler_galerkin_hm_energy_ineq {m : ℕ} (hm : 3 ≤ m) {N : ℕ}
    {u₀ : PeriodicSobolevVec 3 0} (S : GalerkinSolution 0 N u₀)
    {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) :
    let hm5 : 5 < 2 * (m : ℝ) := by exact_mod_cast (by omega : 5 < 2 * m)
    let v : ℝ → PeriodicSobolevVec 3 m := fun t => galerkinLift N (s := 0) (t := m) (S.traj t).1
    (1 / 2 : ℝ) * ‖v b‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖v a‖ ^ 2 +
        commutatorConst m * ∫ t in a..b, gradInfNorm hm5 (v t) * ‖v t‖ ^ 2 := by
  intro hm5 v
  let L : GalerkinSpace N →L[ℝ] PeriodicSobolevVec 3 m :=
    ((galerkinLift N (s := 0) (t := m)).restrictScalars ℝ).comp (GalerkinSpace N).subtypeL
  let _inst : InnerProductSpace ℝ (PeriodicSobolevVec 3 m) := InnerProductSpace.rclikeToReal ℂ _
  have hderiv : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s => (1 / 2 : ℝ) * ‖v s‖ ^ 2)
        (-(⟪galerkinLift N (s := 0) (t := m) (galerkinConvCLM N (S.traj t).1 (S.traj t).1),
            v t⟫_ℂ).re)
        (Icc a b) t := fun t ht => by
    have hv_d : HasDerivWithinAt v (L (galerkinRHS 0 N (S.traj t))) (Icc a b) t :=
      L.hasFDerivAt.comp_hasDerivWithinAt t
        ((S.hasDerivWithinAt t (ha.trans ht.1)).mono (fun _ hs => ha.trans hs.1))
    have hnorm := hv_d.inner ℝ hv_d
    have hreal : HasDerivWithinAt (fun s => ‖v s‖ ^ 2)
        (2 * (⟪L (galerkinRHS 0 N (S.traj t)), v t⟫_ℂ).re) (Icc a b) t := by
      refine (hnorm.congr_of_mem (fun s _ =>
        (@real_inner_self_eq_norm_sq (PeriodicSobolevVec 3 m) _ _ (v s)).symm) ht).congr_deriv ?_
      change (⟪v t, L (galerkinRHS 0 N (S.traj t))⟫_ℂ).re +
          (⟪L (galerkinRHS 0 N (S.traj t)), v t⟫_ℂ).re = _
      rw [← inner_conj_symm (v t) (L (galerkinRHS 0 N (S.traj t))), Complex.conj_re]; ring
    refine (hreal.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    have hLval : L (galerkinRHS 0 N (S.traj t)) =
        -galerkinLift N (s := 0) (t := m) (galerkinConvCLM N (S.traj t).1 (S.traj t).1) := by
      change galerkinLift N (s := 0) (t := m)
        (-(0 : ℝ) • galerkinStokesCLM N (S.traj t).1 -
          galerkinConvCLM N (S.traj t).1 (S.traj t).1) = _
      simp only [neg_zero, zero_smul, zero_sub, map_neg]
    rw [hLval, inner_neg_left, Complex.neg_re]; ring
  have hv_cont : ContinuousOn v (Icc a b) :=
    L.continuous.comp_continuousOn fun t ht =>
      ((S.hasDerivWithinAt t (ha.trans ht.1)).mono (fun _ hs => ha.trans hs.1)).continuousWithinAt
  have hconv_cont : ContinuousOn (fun t =>
      (⟪galerkinLift N (s := 0) (t := m) (galerkinConvCLM N (S.traj t).1 (S.traj t).1),
        v t⟫_ℂ).re) (Icc a b) := by
    have hu_cont : ContinuousOn (fun t => (S.traj t).1) (Icc a b) :=
      (GalerkinSpace N).subtypeL.continuous.comp_continuousOn fun t ht =>
        ((S.hasDerivWithinAt t (ha.trans ht.1)).mono (fun _ hs => ha.trans hs.1)).continuousWithinAt
    exact Complex.continuous_re.comp_continuousOn
      (((galerkinLift N (s := 0) (t := m)).continuous.comp_continuousOn
        (((galerkinConvCLM N).continuous.comp_continuousOn hu_cont).clm_apply hu_cont)).inner hv_cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun t ht => (hderiv t ht).continuousWithinAt)
    (fun t ht => (hderiv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (hconv_cont.neg.intervalIntegrable_of_Icc hab)
  have hbd : ∫ t in a..b,
        -(⟪galerkinLift N (s := 0) (t := m) (galerkinConvCLM N (S.traj t).1 (S.traj t).1),
            v t⟫_ℂ).re ≤
      commutatorConst m * ∫ t in a..b, gradInfNorm hm5 (v t) * ‖v t‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab
      (hconv_cont.neg.intervalIntegrable_of_Icc hab)
      ((continuousOn_const.mul (((continuous_gradInfNorm hm5).comp_continuousOn hv_cont).mul
        (hv_cont.norm.pow 2))).intervalIntegrable_of_Icc hab)
      fun t _ => ?_
    exact (neg_le_abs _).trans
      ((commutator_bound_galerkin hm N (S.traj t).2).trans_eq (mul_assoc _ _ _))
  linarith

/-- **Inviscid Galerkin `H^m` Grönwall bound** controlled purely by `∫₀ᵗ ‖∇ v_N(s)‖_{L^∞} ds`. -/
theorem euler_galerkin_hm_gronwall {m : ℕ} (hm : 3 ≤ m) {N : ℕ}
    {u₀ : PeriodicSobolevVec 3 0} (S : GalerkinSolution 0 N u₀) {T : ℝ} (hT : 0 ≤ T) :
    let hm5 : 5 < 2 * (m : ℝ) := by exact_mod_cast (by omega : 5 < 2 * m)
    let v : ℝ → PeriodicSobolevVec 3 m := fun t => galerkinLift N (s := 0) (t := m) (S.traj t).1
    ∀ t ∈ Icc (0 : ℝ) T,
      ‖v t‖ ^ 2 ≤ ‖v 0‖ ^ 2 *
        Real.exp (2 * commutatorConst m * ∫ s in (0 : ℝ)..t, gradInfNorm hm5 (v s)) := by
  intro hm5 v
  let L : GalerkinSpace N →L[ℝ] PeriodicSobolevVec 3 m :=
    ((galerkinLift N (s := 0) (t := m)).restrictScalars ℝ).comp (GalerkinSpace N).subtypeL
  have hv_cont : ContinuousOn v (Icc 0 T) :=
    L.continuous.comp_continuousOn fun t ht =>
      ((S.hasDerivWithinAt t ht.1).mono Icc_subset_Ici_self).continuousWithinAt
  have h := gronwall_continuous_le hT (y := fun t => ‖v t‖ ^ 2)
    (g := fun t => 2 * commutatorConst m * gradInfNorm hm5 (v t)) (y0 := ‖v 0‖ ^ 2)
    (hv_cont.norm.pow 2)
    (continuousOn_const.mul ((continuous_gradInfNorm hm5).comp_continuousOn hv_cont))
    (fun t _ => mul_nonneg (mul_nonneg (by norm_num) (commutatorConst_pos m).le)
      (gradInfNorm_nonneg hm5 (v t)))
    (fun t ht => by
      have hen := euler_galerkin_hm_energy_ineq hm S ht.1 le_rfl
      have hr : (2 * commutatorConst m) * ∫ s in (0 : ℝ)..t, gradInfNorm hm5 (v s) * ‖v s‖ ^ 2 =
          ∫ s in (0 : ℝ)..t, (2 * commutatorConst m * gradInfNorm hm5 (v s)) * ‖v s‖ ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ => by ring
      nlinarith [hen, hr])
  intro t ht
  simpa only [intervalIntegral.integral_const_mul] using h t ht

/-- **Uniform `N`-independent local `H^m` bound** for inviscid Galerkin solutions on
`[0, strongLifespan m ‖u₀‖]`. -/
theorem euler_galerkin_hm_local_bound {m : ℕ} (hm : 3 ≤ m) {N : ℕ}
    {u₀ : PeriodicSobolevVec 3 m}
    (S : GalerkinSolution 0 N (inclusionVec (Nat.cast_nonneg m) u₀)) :
    let v : ℝ → PeriodicSobolevVec 3 m := fun t => galerkinLift N (s := 0) (t := m) (S.traj t).1
    let T₀ : ℝ := strongLifespan m ‖u₀‖
    ∀ t ∈ Icc (0 : ℝ) T₀, ‖v t‖ ^ 2 ≤ 4 * (1 + ‖u₀‖ ^ 2) := by
  intro v T₀
  have hm5 : 5 < 2 * (m : ℝ) := by exact_mod_cast (by omega : 5 < 2 * m)
  have hT₀_pos : 0 < T₀ := strongLifespan_pos m ‖u₀‖
  have hinit : ‖v 0‖ ^ 2 ≤ ‖u₀‖ ^ 2 := by
    have hv0 : v 0 = galerkinProj N m u₀ := by
      dsimp only [v]; rw [S.init_eq]
      apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
      simp only [coeff_galerkinLift, coeff_galerkinProj, coeff_inclusionVec]
      by_cases hk : k ∈ freqCube 3 N
      · simp only [hk, ↓reduceIte, leraySymbol_idem]
      · simp [hk]
    rw [hv0]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_galerkinProj_le N m u₀) 2
  let A : ℝ := localCubicConst m
  have hA : 0 < A := localCubicConst_pos m
  have hA_eq : A = 9 * sobolevEmbedConst 3 ((m : ℝ) - 1) * commutatorConst m := by
    dsimp only [A, localCubicConst]; exact ite_eq_left hm
  let R0 : ℝ := Real.sqrt (1 + ‖u₀‖ ^ 2)
  have hR0_pos : 0 < R0 := by positivity
  have hR0_sq : R0 ^ 2 = 1 + ‖u₀‖ ^ 2 := Real.sq_sqrt (by positivity)
  let L : GalerkinSpace N →L[ℝ] PeriodicSobolevVec 3 m :=
    ((galerkinLift N (s := 0) (t := m)).restrictScalars ℝ).comp (GalerkinSpace N).subtypeL
  have hv_cont : ContinuousOn v (Icc 0 T₀) :=
    L.continuous.comp_continuousOn fun t ht =>
      ((S.hasDerivWithinAt t ht.1).mono Icc_subset_Ici_self).continuousWithinAt
  let y : ℝ → ℝ := fun t => Real.sqrt (1 + ‖v t‖ ^ 2)
  have hy_cont : ContinuousOn y (Icc 0 T₀) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add (hv_cont.norm.pow 2))
  have hy_pos : ∀ t, 0 < y t := fun t => Real.sqrt_pos.mpr (by positivity)
  have hcubic_pt : ∀ s : ℝ,
      commutatorConst m * (gradInfNorm hm5 (v s) * ‖v s‖ ^ 2) ≤ A * (y s) ^ 3 := fun s => by
    have h1 := gradInfNorm_le_sobolev hm5 (v s)
    have h2 : ‖v s‖ ≤ y s := Real.le_sqrt_of_sq_le (by linarith)
    rw [hA_eq]
    calc commutatorConst m * (gradInfNorm hm5 (v s) * ‖v s‖ ^ 2)
        ≤ commutatorConst m * ((9 * sobolevEmbedConst 3 ((m : ℝ) - 1) * ‖v s‖) * ‖v s‖ ^ 2) := by
          gcongr; exact (commutatorConst_pos m).le
      _ = 9 * sobolevEmbedConst 3 ((m : ℝ) - 1) * commutatorConst m * ‖v s‖ ^ 3 := by ring
      _ ≤ 9 * sobolevEmbedConst 3 ((m : ℝ) - 1) * commutatorConst m * (y s) ^ 3 := by
          have hnn : 0 ≤ 9 * sobolevEmbedConst 3 ((m : ℝ) - 1) * commutatorConst m := by
            rw [← hA_eq]; exact hA.le
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 3) hnn
  let Z : ℝ → ℝ := fun t => R0 ^ 2 + 2 * A * ∫ s in (0 : ℝ)..t, (y s) ^ 3
  have hZ_ge : ∀ t ∈ Icc (0 : ℝ) T₀, (y t) ^ 2 ≤ Z t := fun t ht => by
    have hen := euler_galerkin_hm_energy_ineq hm S ht.1 le_rfl
    have hcb : commutatorConst m * ∫ s in (0 : ℝ)..t, gradInfNorm hm5 (v s) * ‖v s‖ ^ 2 ≤
        A * ∫ s in (0 : ℝ)..t, (y s) ^ 3 := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht.1
        ((continuousOn_const.mul (((continuous_gradInfNorm hm5).comp_continuousOn
          (hv_cont.mono (Icc_subset_Icc_right ht.2))).mul
          ((hv_cont.mono (Icc_subset_Icc_right ht.2)).norm.pow 2))).intervalIntegrable_of_Icc ht.1)
        ((continuousOn_const.mul ((hy_cont.mono (Icc_subset_Icc_right ht.2)).pow 3)).intervalIntegrable_of_Icc ht.1)
        fun s _ => hcubic_pt s
    dsimp only [y, Z]
    rw [Real.sq_sqrt (by positivity), hR0_sq]
    nlinarith [hen, hcb, hinit]
  have hZ_pos : ∀ t ∈ Icc (0 : ℝ) T₀, 0 < Z t := fun t ht => by
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, (y s) ^ 3 :=
      intervalIntegral.integral_nonneg ht.1 fun s _ => pow_nonneg (hy_pos s).le 3
    dsimp only [Z]; positivity
  let W : ℝ → ℝ := fun t => (Z t) ^ (-(1 / 2 : ℝ))
  have hy3 : ContinuousOn (fun s => (y s) ^ 3) (Icc 0 T₀) := hy_cont.pow 3
  have hZ_deriv : ∀ t ∈ Icc (0 : ℝ) T₀,
      HasDerivWithinAt Z (2 * A * (y t) ^ 3) (Icc 0 T₀) t := fun t ht =>
    ((continuousOn_integral_hasDerivWithinAt_right hT₀_pos.le hy3 ht).const_mul (2 * A)).const_add
      (R0 ^ 2) |>.congr_deriv (by ring)
  have hW_deriv : ∀ t ∈ Icc (0 : ℝ) T₀,
      HasDerivWithinAt W (-A * (y t) ^ 3 * (Z t) ^ (-(3 / 2 : ℝ))) (Icc 0 T₀) t := fun t ht => by
    have hd := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ))
      (Or.inl (hZ_pos t ht).ne')).comp_hasDerivWithinAt t (hZ_deriv t ht)
    refine hd.congr_deriv ?_
    have : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    rw [this]; ring
  have hW_ge : ∀ t ∈ Icc (0 : ℝ) T₀, W 0 - A * t ≤ W t := fun t ht => by
    have hmono : ∀ s ∈ Icc (0 : ℝ) t,
        -A ≤ -A * (y s) ^ 3 * (Z s) ^ (-(3 / 2 : ℝ)) := fun s hs => by
      have hsT : s ∈ Icc (0 : ℝ) T₀ := ⟨hs.1, hs.2.trans ht.2⟩
      have hysq : (y s) ^ 2 ≤ Z s := hZ_ge s hsT
      have hyle : y s ≤ (Z s) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.le_sqrt_of_sq_le hysq
      have hy3_le : (y s) ^ 3 ≤ (Z s) ^ (3 / 2 : ℝ) := by
        calc (y s) ^ 3 ≤ ((Z s) ^ (1 / 2 : ℝ)) ^ (3 : ℕ) :=
              pow_le_pow_left₀ (hy_pos s).le hyle 3
          _ = (Z s) ^ (3 / 2 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (hZ_pos s hsT).le]; norm_num
      have hprod_le : (y s) ^ 3 * (Z s) ^ (-(3 / 2 : ℝ)) ≤ 1 := by
        calc (y s) ^ 3 * (Z s) ^ (-(3 / 2 : ℝ))
            ≤ (Z s) ^ (3 / 2 : ℝ) * (Z s) ^ (-(3 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right hy3_le (Real.rpow_pos_of_pos (hZ_pos s hsT) _).le
          _ = 1 := by rw [← Real.rpow_add (hZ_pos s hsT)]; norm_num
      nlinarith [hA]
    have hderiv_phi : ∀ s ∈ Icc (0 : ℝ) t,
        HasDerivWithinAt (fun τ => W τ + A * τ)
          (-A * (y s) ^ 3 * (Z s) ^ (-(3 / 2 : ℝ)) + A) (Icc 0 t) s := fun s hs =>
      ((hW_deriv s ⟨hs.1, hs.2.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2)).add
        (((hasDerivAt_id s).const_mul A).hasDerivWithinAt.congr_deriv (by ring))
    have hge0 := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s hs => (hderiv_phi s hs).continuousWithinAt)
      (fun s hs => by
        have hio : s ∈ Ioo 0 t := by rwa [interior_Icc] at hs
        exact ((hderiv_phi s (Ioo_subset_Icc_self hio)).hasDerivAt
          (Icc_mem_nhds hio.1 hio.2)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        have hda := (hderiv_phi s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
        rw [hda.deriv]; linarith [hmono s (Ioo_subset_Icc_self hs)])
      ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    simp only [mul_zero, add_zero] at hge0
    linarith
  intro t ht
  have hW0 : W 0 = R0⁻¹ := by
    dsimp only [W, Z]
    simp only [intervalIntegral.integral_same, mul_zero, add_zero]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR0_pos.le]
    norm_num [Real.rpow_neg_one]
  have hAt : A * t ≤ (2 * R0)⁻¹ := by
    calc A * t ≤ A * T₀ := mul_le_mul_of_nonneg_left ht.2 hA.le
      _ = (2 * R0)⁻¹ := by
          dsimp only [T₀, strongLifespan, A, R0]
          have hA' : localCubicConst m ≠ 0 := hA.ne'
          have hR' : Real.sqrt (1 + ‖u₀‖ ^ 2) ≠ 0 := hR0_pos.ne'
          field_simp [hA', hR']
  have hinv_ge : (2 * R0)⁻¹ ≤ (Z t) ^ (-(1 / 2 : ℝ)) := by
    have hWt := hW_ge t ht; rw [hW0] at hWt
    have hhalf : R0⁻¹ - (2 * R0)⁻¹ = (2 * R0)⁻¹ := by field_simp [hR0_pos.ne']; ring
    linarith
  have hsqrt_le : Real.sqrt (Z t) ≤ 2 * R0 := by
    have hinv_eq : (Z t) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (Z t))⁻¹ := by
      rw [Real.rpow_neg (hZ_pos t ht).le, Real.sqrt_eq_rpow]
    rw [hinv_eq] at hinv_ge
    have := (inv_le_inv₀ (by positivity) (Real.sqrt_pos.mpr (hZ_pos t ht))).mp hinv_ge
    linarith
  have hZ_bound : Z t ≤ 4 * R0 ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rw [Real.sq_sqrt (hZ_pos t ht).le, mul_pow] at hsq
    linarith
  have hy_bound : (y t) ^ 2 ≤ 4 * (1 + ‖u₀‖ ^ 2) := (hZ_ge t ht).trans (by rwa [hR0_sq] at hZ_bound)
  dsimp only [y] at hy_bound
  rw [Real.sq_sqrt (by positivity)] at hy_bound
  linarith

/-! ## Bounded `H^m` Euler Solutions: `L²` Uniqueness and Inviscid Galerkin Limit -/

/-- A bounded `H^m` Euler solution on `[0, T]` with `L²`-continuous trajectory and `L²`
Bochner-integral equation. This intermediate class simplifies uniqueness, time-shifting,
and time-reversal arguments used to establish strong `C([0, T]; H^m)` regularity. -/
structure IsEulerBoundedSolution {m : ℕ} (u₀ : PeriodicSobolevVec 3 m)
    (hm : 3 ≤ m) (T : ℝ) (u : ℝ → PeriodicSobolevVec 3 m) : Prop where
  isReal : ∀ t ∈ Icc 0 T, IsRealVec (u t)
  isDivFree : ∀ t ∈ Icc 0 T, IsDivFree (u t)
  init_eq : u 0 = u₀
  bounded : ∃ M : ℝ, ∀ t ∈ Icc 0 T, ‖u t‖ ≤ M
  continuousOn_l2 : ContinuousOn (fun t => inclusionVec (Nat.cast_nonneg m) (u t)) (Icc 0 T)
  integral_eq_l2 : ∀ t ∈ Icc 0 T,
    inclusionVec (Nat.cast_nonneg m) (u t) =
      inclusionVec (Nat.cast_nonneg m) u₀ -
        ∫ s in (0 : ℝ)..t,
          inclusionVec (by linarith [show (3 : ℝ) ≤ m by exact_mod_cast hm] :
            (0 : ℝ) ≤ (m : ℝ) - 1) (lerayConvHm m hm (u s) (u s))

/-- **`L²` uniqueness for bounded `H^m` solutions of 3D incompressible Euler** (`m ≥ 3`). -/
theorem euler_bounded_unique {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m} {T : ℝ}
    (hT : 0 ≤ T) {u₁ u₂ : ℝ → PeriodicSobolevVec 3 m}
    (hu₁ : IsEulerBoundedSolution u₀ hm T u₁)
    (hu₂ : IsEulerBoundedSolution u₀ hm T u₂) :
    ∀ t ∈ Icc 0 T, u₁ t = u₂ t := by
  have h0m : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3m : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h0m1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  have hm5 : (5 : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : 5 < 2 * m)
  obtain ⟨M₁, hM₁⟩ := hu₁.bounded
  obtain ⟨M₂, hM₂⟩ := hu₂.bounded
  let rhs₁ : ℝ → PeriodicSobolevVec 3 0 := fun s =>
    -inclusionVec h0m1 (lerayConvHm m hm (u₁ s) (u₁ s))
  let rhs₂ : ℝ → PeriodicSobolevVec 3 0 := fun s =>
    -inclusionVec h0m1 (lerayConvHm m hm (u₂ s) (u₂ s))
  have hrhs₁_cont : ContinuousOn rhs₁ (Icc 0 T) :=
    (continuousOn_lerayConvHm_l2_of_bounded hm hM₁ hu₁.continuousOn_l2).neg
  have hrhs₂_cont : ContinuousOn rhs₂ (Icc 0 T) :=
    (continuousOn_lerayConvHm_l2_of_bounded hm hM₂ hu₂.continuousOn_l2).neg
  let w : ℝ → PeriodicSobolevVec 3 0 := fun s =>
    inclusionVec h0m (u₁ s) - inclusionVec h0m (u₂ s)
  have hw_cont : ContinuousOn w (Icc 0 T) := hu₁.continuousOn_l2.sub hu₂.continuousOn_l2
  have hg_cont : ContinuousOn (fun s => gradInfNorm hm5 (u₂ s)) (Icc 0 T) :=
    continuousOn_gradInfNorm_of_bounded hm hM₂ hu₂.continuousOn_l2
  let _inst : InnerProductSpace ℝ (PeriodicSobolevVec 3 0) := InnerProductSpace.rclikeToReal ℂ _
  have hderiv : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun τ => ‖w τ‖ ^ 2)
        (2 * (⟪rhs₁ s - rhs₂ s, w s⟫_ℂ).re) (Icc 0 T) s := fun s hs => by
    have h1 : HasDerivWithinAt (fun τ => inclusionVec h0m (u₁ τ)) (rhs₁ s) (Icc 0 T) s := by
      have hi := continuousOn_integral_hasDerivWithinAt_right hT
        (continuousOn_lerayConvHm_l2_of_bounded hm hM₁ hu₁.continuousOn_l2) hs
      exact (hi.neg.const_add (inclusionVec h0m u₀)).congr_of_mem
        (fun τ hτ => by
          rw [hu₁.integral_eq_l2 τ hτ]; simp only [Pi.neg_apply, sub_eq_add_neg]) hs |>.congr_deriv rfl
    have h2 : HasDerivWithinAt (fun τ => inclusionVec h0m (u₂ τ)) (rhs₂ s) (Icc 0 T) s := by
      have hi := continuousOn_integral_hasDerivWithinAt_right hT
        (continuousOn_lerayConvHm_l2_of_bounded hm hM₂ hu₂.continuousOn_l2) hs
      exact (hi.neg.const_add (inclusionVec h0m u₀)).congr_of_mem
        (fun τ hτ => by
          rw [hu₂.integral_eq_l2 τ hτ]; simp only [Pi.neg_apply, sub_eq_add_neg]) hs |>.congr_deriv rfl
    have hwd : HasDerivWithinAt w (rhs₁ s - rhs₂ s) (Icc 0 T) s := h1.sub h2
    have hn := hwd.inner ℝ hwd
    refine (hn.congr_of_mem (fun τ _ =>
      (@real_inner_self_eq_norm_sq (PeriodicSobolevVec 3 0) _ _ (w τ)).symm) hs).congr_deriv ?_
    change (⟪w s, rhs₁ s - rhs₂ s⟫_ℂ).re + (⟪rhs₁ s - rhs₂ s, w s⟫_ℂ).re = _
    rw [← inner_conj_symm (w s) (rhs₁ s - rhs₂ s), Complex.conj_re]; ring
  have hdiff_cont : ContinuousOn (fun s => 2 * (⟪rhs₁ s - rhs₂ s, w s⟫_ℂ).re) (Icc 0 T) :=
    continuousOn_const.mul (Complex.continuous_re.comp_continuousOn ((hrhs₁_cont.sub hrhs₂_cont).inner hw_cont))
  have hineq : ∀ t ∈ Icc 0 T,
      ‖w t‖ ^ 2 ≤ 0 + ∫ s in (0 : ℝ)..t, (6 * gradInfNorm hm5 (u₂ s)) * ‖w s‖ ^ 2 := fun t ht => by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (fun s hs => (hderiv s ⟨hs.1, hs.2.trans ht.2⟩).continuousWithinAt.mono
        (Icc_subset_Icc_right ht.2))
      (fun s hs => (hderiv s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
      ((hdiff_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    have hw0 : w 0 = 0 := by simp [w, hu₁.init_eq, hu₂.init_eq]
    rw [hw0, norm_zero, zero_pow (by norm_num), sub_zero] at hftc
    rw [zero_add, ← hftc]
    refine intervalIntegral.integral_mono_on ht.1
      ((hdiff_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      (((continuousOn_const.mul (hg_cont.mono (Icc_subset_Icc_right ht.2))).mul
        ((hw_cont.mono (Icc_subset_Icc_right ht.2)).norm.pow 2)).intervalIntegrable_of_Icc ht.1)
      fun s hs => ?_
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hbilin : lerayConvHm m hm (u₁ s) (u₁ s) - lerayConvHm m hm (u₂ s) (u₂ s) =
        lerayConvHm m hm (u₁ s - u₂ s) (u₂ s) + lerayConvHm m hm (u₁ s) (u₁ s - u₂ s) := by
      rw [map_sub (lerayConvHm m hm), sub_apply,
          map_sub (lerayConvHm m hm (u₁ s))]
      abel
    have hrhs_eq : rhs₁ s - rhs₂ s =
        -inclusionVec h0m1 (lerayConvHm m hm (u₁ s - u₂ s) (u₂ s)) -
          inclusionVec h0m1 (lerayConvHm m hm (u₁ s) (u₁ s - u₂ s)) := by
      dsimp only [rhs₁, rhs₂]
      have : -inclusionVec h0m1 (lerayConvHm m hm (u₁ s) (u₁ s)) -
          -inclusionVec h0m1 (lerayConvHm m hm (u₂ s) (u₂ s)) =
          -inclusionVec h0m1 (lerayConvHm m hm (u₁ s) (u₁ s) - lerayConvHm m hm (u₂ s) (u₂ s)) := by
        rw [map_sub]; abel
      rw [this, hbilin, map_add]; abel
    have hw_eq : w s = inclusionVec (by norm_num : (0 : ℝ) ≤ 3)
        (inclusionVec h3m (u₁ s - u₂ s)) := by
      dsimp only [w]; rw [← map_sub, inclusionVec_comp]
    have hdiv_w3 : IsDivFree (inclusionVec h3m (u₁ s - u₂ s)) :=
      isDivFree_inclusionVec h3m (isDivFree_sub (hu₁.isDivFree s hsT) (hu₂.isDivFree s hsT))
    have hreal_w : IsRealVec (w s) :=
      isRealVec_sub (isRealVec_inclusionVec h0m (hu₁.isReal s hsT))
        (isRealVec_inclusionVec h0m (hu₂.isReal s hsT))
    have hterm2 : (⟪inclusionVec h0m1 (lerayConvHm m hm (u₁ s) (u₁ s - u₂ s)), w s⟫_ℂ).re = 0 := by
      rw [hw_eq, re_inner_lerayConvHm_eq_convectiveTrilinDiv hm (u₁ s) (u₁ s - u₂ s) hdiv_w3]
      have hself := convectiveTrilinDiv_self_eq_zero
        (isDivFree_inclusionVec h0m (hu₁.isDivFree s hsT))
        (isRealVec_inclusionVec h3m (isRealVec_sub (hu₁.isReal s hsT) (hu₂.isReal s hsT)))
      simpa only [← map_sub, inclusionVec_comp] using hself
    have hterm1 : (⟪inclusionVec h0m1 (lerayConvHm m hm (u₁ s - u₂ s) (u₂ s)), w s⟫_ℂ).re =
        -convectiveTrilinDiv (w s) (w s) (inclusionVec h3m (u₂ s)) := by
      rw [hw_eq, re_inner_lerayConvHm_eq_convectiveTrilinDiv hm (u₁ s - u₂ s) (u₂ s) hdiv_w3]
      have hskew := convectiveTrilinDiv_skew
        (isDivFree_inclusionVec h0m (isDivFree_sub (hu₁.isDivFree s hsT) (hu₂.isDivFree s hsT)))
        (isRealVec_inclusionVec h3m (hu₂.isReal s hsT))
        (isRealVec_inclusionVec h3m (isRealVec_sub (hu₁.isReal s hsT) (hu₂.isReal s hsT)))
      simpa only [map_sub, inclusionVec_comp] using hskew
    have hre_eq : (⟪rhs₁ s - rhs₂ s, w s⟫_ℂ).re =
        convectiveTrilinDiv (w s) (w s) (inclusionVec h3m (u₂ s)) := by
      rw [hrhs_eq, inner_sub_left, Complex.sub_re, inner_neg_left, Complex.neg_re,
          hterm1, hterm2]; ring
    rw [hre_eq]
    have hbd_tri := abs_convectiveTrilinDiv_self_gradInfNorm_le hreal_w
      (isRealVec_inclusionVec h3m (hu₂.isReal s hsT))
    have hgrad_eq : gradInfNorm (by norm_num : (5 : ℝ) < 2 * 3) (inclusionVec h3m (u₂ s)) =
        gradInfNorm hm5 (u₂ s) :=
      (gradInfNorm_inclusionVec hm5 (by norm_num : (5 : ℝ) < 2 * 3) h3m (u₂ s)).symm
    rw [hgrad_eq] at hbd_tri
    have := (le_abs_self _).trans hbd_tri
    linarith
  have hgr := gronwall_continuous_le hT (hw_cont.norm.pow 2) (continuousOn_const.mul hg_cont)
    (fun s _ => mul_nonneg (by norm_num) (gradInfNorm_nonneg hm5 (u₂ s))) hineq
  intro t ht
  have hzero : ‖w t‖ ^ 2 ≤ 0 := by simpa using hgr t ht
  have hw0 : w t = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (w t)])
  have hl2 : inclusionVec h0m (u₁ t) = inclusionVec h0m (u₂ t) := sub_eq_zero.mp hw0
  apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
  have hk := congrArg (fun x : PeriodicSobolevVec 3 0 => (x i).coeff k) hl2
  simpa only [coeff_inclusionVec] using hk

/-- Quantitative uniform `L²` Cauchy estimate for inviscid Galerkin solutions on `[0, T₀]`. -/
private theorem euler_galerkin_cauchy_l2 {m N M : ℕ} (hm : 3 ≤ m) (hNM : N ≤ M)
    {u₀ : PeriodicSobolevVec 3 m}
    (SN : GalerkinSolution 0 N (inclusionVec (Nat.cast_nonneg m) u₀))
    (SM : GalerkinSolution 0 M (inclusionVec (Nat.cast_nonneg m) u₀)) :
    let T₀ : ℝ := strongLifespan m ‖u₀‖
    let R : ℝ := 2 * Real.sqrt (1 + ‖u₀‖ ^ 2)
    let G : ℝ := 9 * sobolevEmbedConst 3 ((m : ℝ) - 1) * R
    let C : ℝ := 2 * ‖lerayConvHm m hm‖ * R ^ 3 * T₀
    let u₀_l2 : PeriodicSobolevVec 3 0 := inclusionVec (Nat.cast_nonneg m) u₀
    ∀ t ∈ Icc (0 : ℝ) T₀,
      ‖(SM.traj t).1 - (SN.traj t).1‖ ^ 2 ≤
        (‖galerkinProj M 0 u₀_l2 - galerkinProj N 0 u₀_l2‖ ^ 2 + C / ((N : ℝ) + 1)) *
          Real.exp (6 * G * T₀) := by
  intro T₀ R G C u₀_l2
  have h0m : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3m : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h0m1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  have h1m1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  have hm5 : (5 : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : 5 < 2 * m)
  have hT₀_pos : 0 < T₀ := strongLifespan_pos m ‖u₀‖
  have hR_pos : 0 < R := by positivity
  have hG_nn : 0 ≤ G := by
    dsimp only [G]
    exact mul_nonneg (mul_nonneg (by norm_num) (sobolevEmbedConst_nonneg 3 _)) hR_pos.le
  let vN : ℝ → PeriodicSobolevVec 3 m := fun s => galerkinLift N (s := 0) (t := m) (SN.traj s).1
  let vM : ℝ → PeriodicSobolevVec 3 m := fun s => galerkinLift M (s := 0) (t := m) (SM.traj s).1
  have hbdN : ∀ s ∈ Icc (0 : ℝ) T₀, ‖vN s‖ ≤ R := fun s hs => by
    have hsq := euler_galerkin_hm_local_bound hm SN s hs
    exact le_of_sq_le_sq (by
      change ‖vN s‖ ^ 2 ≤ (2 * Real.sqrt (1 + ‖u₀‖ ^ 2)) ^ 2
      rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num; exact hsq) hR_pos.le
  have hbdM : ∀ s ∈ Icc (0 : ℝ) T₀, ‖vM s‖ ≤ R := fun s hs => by
    have hsq := euler_galerkin_hm_local_bound hm SM s hs
    exact le_of_sq_le_sq (by
      change ‖vM s‖ ^ 2 ≤ (2 * Real.sqrt (1 + ‖u₀‖ ^ 2)) ^ 2
      rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num; exact hsq) hR_pos.le
  have hincN : ∀ s, inclusionVec h0m (vN s) = (SN.traj s).1 := fun s => by
    dsimp only [vN]; rw [inclusionVec_galerkinLift, (SN.traj s).2.1]
  have hincM : ∀ s, inclusionVec h0m (vM s) = (SM.traj s).1 := fun s => by
    dsimp only [vM]; rw [inclusionVec_galerkinLift, (SM.traj s).2.1]
  let w : ℝ → PeriodicSobolevVec 3 0 := fun s => (SM.traj s).1 - (SN.traj s).1
  let _inst : InnerProductSpace ℝ (PeriodicSobolevVec 3 0) := InnerProductSpace.rclikeToReal ℂ _
  have huN_d : ∀ s ∈ Icc (0 : ℝ) T₀,
      HasDerivWithinAt (fun τ => (SN.traj τ).1)
        (-galerkinConvCLM N (SN.traj s).1 (SN.traj s).1) (Icc 0 T₀) s := fun s hs =>
    ((GalerkinSpace N).subtypeL.hasFDerivAt.comp_hasDerivWithinAt s
      ((SN.hasDerivWithinAt s hs.1).mono fun _ h => h.1)).congr_deriv (by
        change -(0 : ℝ) • galerkinStokesCLM N (SN.traj s).1 -
          galerkinConvCLM N (SN.traj s).1 (SN.traj s).1 = _
        simp)
  have huM_d : ∀ s ∈ Icc (0 : ℝ) T₀,
      HasDerivWithinAt (fun τ => (SM.traj τ).1)
        (-galerkinConvCLM M (SM.traj s).1 (SM.traj s).1) (Icc 0 T₀) s := fun s hs =>
    ((GalerkinSpace M).subtypeL.hasFDerivAt.comp_hasDerivWithinAt s
      ((SM.hasDerivWithinAt s hs.1).mono fun _ h => h.1)).congr_deriv (by
        change -(0 : ℝ) • galerkinStokesCLM M (SM.traj s).1 -
          galerkinConvCLM M (SM.traj s).1 (SM.traj s).1 = _
        simp)
  let drv : ℝ → ℝ := fun s =>
    2 * (⟪galerkinConvCLM N (SN.traj s).1 (SN.traj s).1 -
      galerkinConvCLM M (SM.traj s).1 (SM.traj s).1, w s⟫_ℂ).re
  have hderiv : ∀ s ∈ Icc (0 : ℝ) T₀,
      HasDerivWithinAt (fun τ => ‖w τ‖ ^ 2) (drv s) (Icc 0 T₀) s := fun s hs => by
    have hwd := (huM_d s hs).sub (huN_d s hs)
    have hn := hwd.inner ℝ hwd
    refine (hn.congr_of_mem (fun τ _ =>
      (@real_inner_self_eq_norm_sq (PeriodicSobolevVec 3 0) _ _ (w τ)).symm) hs).congr_deriv ?_
    change (⟪w s, -galerkinConvCLM M (SM.traj s).1 (SM.traj s).1 -
        -galerkinConvCLM N (SN.traj s).1 (SN.traj s).1⟫_ℂ).re +
      (⟪-galerkinConvCLM M (SM.traj s).1 (SM.traj s).1 -
        -galerkinConvCLM N (SN.traj s).1 (SN.traj s).1, w s⟫_ℂ).re = _
    rw [← inner_conj_symm (w s), Complex.conj_re]
    have hsub : -galerkinConvCLM M (SM.traj s).1 (SM.traj s).1 -
        -galerkinConvCLM N (SN.traj s).1 (SN.traj s).1 =
        galerkinConvCLM N (SN.traj s).1 (SN.traj s).1 -
          galerkinConvCLM M (SM.traj s).1 (SM.traj s).1 := by abel
    rw [hsub]; dsimp only [drv]; ring
  have hw_cont : ContinuousOn w (Icc 0 T₀) :=
    fun s hs => ((huM_d s hs).sub (huN_d s hs)).continuousWithinAt
  have hdrv_cont : ContinuousOn drv (Icc 0 T₀) := by
    have hcN : ContinuousOn (fun s => (SN.traj s).1) (Icc 0 T₀) :=
      fun s hs => (huN_d s hs).continuousWithinAt
    have hcM : ContinuousOn (fun s => (SM.traj s).1) (Icc 0 T₀) :=
      fun s hs => (huM_d s hs).continuousWithinAt
    exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      ((((galerkinConvCLM N).continuous.comp_continuousOn hcN).clm_apply hcN |>.sub
        (((galerkinConvCLM M).continuous.comp_continuousOn hcM).clm_apply hcM)).inner hw_cont))
  have hpw : ∀ s ∈ Icc (0 : ℝ) T₀,
      drv s ≤ 6 * G * ‖w s‖ ^ 2 + (2 * ‖lerayConvHm m hm‖ * R ^ 3) / ((N : ℝ) + 1) := fun s hs => by
    let bNN := inclusionVec h0m1 (lerayConvHm m hm (vN s) (vN s))
    let bMM := inclusionVec h0m1 (lerayConvHm m hm (vM s) (vM s))
    have hproj_sub : galerkinProj M 0 (w s) = w s := by
      have hsub_mem : ∀ k, k ∉ freqCube 3 M → ∀ i : Fin 3, (w s i).coeff k = 0 := fun k hk i => by
        have hkN : k ∉ freqCube 3 N := fun h => hk (by
          rw [mem_freqCube_iff] at h ⊢; intro p; exact (h p).trans (by exact_mod_cast hNM))
        simp only [w, PiLp.sub_apply, PeriodicSobolev.coeff_sub,
          coeff_eq_zero_of_mem_galerkinSpace (SM.traj s).2 hk i,
          coeff_eq_zero_of_mem_galerkinSpace (SN.traj s).2 hkN i, sub_self]
      have hdiv_w := isDivFree_sub (isDivFree_of_mem_galerkinSpace (SM.traj s).2)
        (isDivFree_of_mem_galerkinSpace (SN.traj s).2)
      apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
      rw [coeff_galerkinProj]
      by_cases hk : k ∈ freqCube 3 M
      · rw [ite_eq_left hk]; exact coeff_lerayProjCLM_eq_self hdiv_w i k
      · rw [ite_eq_right hk]; exact (hsub_mem k hk i).symm
    have hprojN_w : galerkinProj N 0 (w s) =
        w s - ((SM.traj s).1 - galerkinProj N 0 (SM.traj s).1) := by
      dsimp only [w]; rw [map_sub, (SN.traj s).2.1]; abel
    let tail := (SM.traj s).1 - galerkinProj N 0 (SM.traj s).1
    have hinner_eq : (⟪galerkinConvCLM N (SN.traj s).1 (SN.traj s).1 -
          galerkinConvCLM M (SM.traj s).1 (SM.traj s).1, w s⟫_ℂ).re =
        (⟪bNN - bMM, w s⟫_ℂ).re - (⟪bNN, tail⟫_ℂ).re := by
      rw [galerkinConvCLM_eq_proj_lerayConvHm hm (SN.traj s).2,
          galerkinConvCLM_eq_proj_lerayConvHm hm (SM.traj s).2,
          inner_sub_left, Complex.sub_re,
          galerkinProj_inner_eq_right, galerkinProj_inner_eq_right,
          hproj_sub, hprojN_w, inner_sub_right, Complex.sub_re, inner_sub_left, Complex.sub_re]
      ring
    have hdiff_bd : (⟪bNN - bMM, w s⟫_ℂ).re ≤ 3 * G * ‖w s‖ ^ 2 := by
      have hbilin : lerayConvHm m hm (vM s) (vM s) - lerayConvHm m hm (vN s) (vN s) =
          lerayConvHm m hm (vM s - vN s) (vM s) + lerayConvHm m hm (vN s) (vM s - vN s) := by
        rw [map_sub (lerayConvHm m hm), sub_apply,
            map_sub (lerayConvHm m hm (vN s))]
        abel
      have hneg : bNN - bMM =
          -inclusionVec h0m1 (lerayConvHm m hm (vM s - vN s) (vM s)) -
            inclusionVec h0m1 (lerayConvHm m hm (vN s) (vM s - vN s)) := by
        dsimp only [bNN, bMM]
        have : inclusionVec h0m1 (lerayConvHm m hm (vN s) (vN s)) -
            inclusionVec h0m1 (lerayConvHm m hm (vM s) (vM s)) =
            -inclusionVec h0m1 (lerayConvHm m hm (vM s) (vM s) - lerayConvHm m hm (vN s) (vN s)) := by
          rw [map_sub]; abel
        rw [this, hbilin, map_add]; abel
      have hw_eq : w s = inclusionVec (by norm_num : (0 : ℝ) ≤ 3)
          (inclusionVec h3m (vM s - vN s)) := by
        dsimp only [w]; rw [← hincM s, ← hincN s, ← map_sub, inclusionVec_comp]
      have hdiv_vN : IsDivFree (vN s) := isDivFree_galerkinLift N (SN.traj s).1
      have hdiv_vM : IsDivFree (vM s) := isDivFree_galerkinLift M (SM.traj s).1
      have hreal_vN : IsRealVec (vN s) := isRealVec_galerkinLift N (SN.traj s).2.2
      have hreal_vM : IsRealVec (vM s) := isRealVec_galerkinLift M (SM.traj s).2.2
      have hdiv_w3 : IsDivFree (inclusionVec h3m (vM s - vN s)) :=
        isDivFree_inclusionVec h3m (isDivFree_sub hdiv_vM hdiv_vN)
      have hreal_w : IsRealVec (w s) := isRealVec_sub (SM.traj s).2.2 (SN.traj s).2.2
      have ht2 : (⟪inclusionVec h0m1 (lerayConvHm m hm (vN s) (vM s - vN s)), w s⟫_ℂ).re = 0 := by
        rw [hw_eq, re_inner_lerayConvHm_eq_convectiveTrilinDiv hm (vN s) (vM s - vN s) hdiv_w3]
        have hself := convectiveTrilinDiv_self_eq_zero (isDivFree_inclusionVec h0m hdiv_vN)
          (isRealVec_inclusionVec h3m (isRealVec_sub hreal_vM hreal_vN))
        simpa only [map_sub, hincM s, hincN s, inclusionVec_comp] using hself
      have ht1 : (⟪inclusionVec h0m1 (lerayConvHm m hm (vM s - vN s) (vM s)), w s⟫_ℂ).re =
          -convectiveTrilinDiv (w s) (w s) (inclusionVec h3m (vM s)) := by
        rw [hw_eq, re_inner_lerayConvHm_eq_convectiveTrilinDiv hm (vM s - vN s) (vM s) hdiv_w3]
        have hskew := convectiveTrilinDiv_skew
          (isDivFree_inclusionVec h0m (isDivFree_sub hdiv_vM hdiv_vN))
          (isRealVec_inclusionVec h3m hreal_vM)
          (isRealVec_inclusionVec h3m (isRealVec_sub hreal_vM hreal_vN))
        simpa only [map_sub, hincM s, hincN s, inclusionVec_comp] using hskew
      rw [hneg, inner_sub_left, Complex.sub_re, inner_neg_left, Complex.neg_re, ht1, ht2]
      have htri := abs_convectiveTrilinDiv_self_gradInfNorm_le hreal_w
        (isRealVec_inclusionVec h3m hreal_vM)
      have hgrad_le : gradInfNorm (by norm_num : (5 : ℝ) < 2 * 3) (inclusionVec h3m (vM s)) ≤ G := by
        rw [← gradInfNorm_inclusionVec hm5 (by norm_num : (5 : ℝ) < 2 * 3) h3m (vM s)]
        exact (gradInfNorm_le_sobolev hm5 (vM s)).trans
          (mul_le_mul_of_nonneg_left (hbdM s hs)
            (mul_nonneg (by norm_num) (sobolevEmbedConst_nonneg 3 _)))
      have := (le_abs_self _).trans (htri.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgrad_le (by norm_num)) (sq_nonneg _)))
      linarith
    have htail_bd : -(⟪bNN, tail⟫_ℂ).re ≤ (‖lerayConvHm m hm‖ * R ^ 3) / ((N : ℝ) + 1) := by
      have hcs : -(⟪bNN, tail⟫_ℂ).re ≤ ‖bNN‖ * ‖tail‖ :=
        ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans (norm_inner_le_norm _ _)
      have hb_norm : ‖bNN‖ ≤ ‖lerayConvHm m hm‖ * R ^ 2 := by
        calc ‖bNN‖ ≤ ‖lerayConvHm m hm (vN s) (vN s)‖ := by
              have hsq : ‖bNN‖ ^ 2 ≤ ‖lerayConvHm m hm (vN s) (vN s)‖ ^ 2 := by
                rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
                exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
                  (PeriodicSobolev.norm_inclusionCLM_le h0m1 _) 2
              exact le_of_sq_le_sq hsq (norm_nonneg _)
          _ ≤ ‖lerayConvHm m hm‖ * ‖vN s‖ * ‖vN s‖ := (lerayConvHm m hm).le_opNorm₂ _ _
          _ ≤ ‖lerayConvHm m hm‖ * R * R :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hbdN s hs) (norm_nonneg (lerayConvHm m hm)))
                (hbdN s hs) (norm_nonneg _) (by positivity)
          _ = ‖lerayConvHm m hm‖ * R ^ 2 := by ring
      have ht_norm : ‖tail‖ ≤ R / ((N : ℝ) + 1) := by
        have h1 : tail = inclusionVec h0m (vM s) - galerkinProj N 0 (inclusionVec h0m (vM s)) := by
          dsimp only [tail]; rw [hincM s]
        rw [h1]
        exact (norm_tail_l2_le (by linarith : (1 : ℝ) ≤ m) (isDivFree_galerkinLift M _)).trans
          (div_le_div_of_nonneg_right (hbdM s hs) (by positivity))
      calc -(⟪bNN, tail⟫_ℂ).re ≤ ‖bNN‖ * ‖tail‖ := hcs
        _ ≤ (‖lerayConvHm m hm‖ * R ^ 2) * (R / ((N : ℝ) + 1)) :=
            mul_le_mul hb_norm ht_norm (norm_nonneg _) (by positivity)
        _ = (‖lerayConvHm m hm‖ * R ^ 3) / ((N : ℝ) + 1) := by ring
    dsimp only [drv]; rw [hinner_eq]
    have htail2 : -(2 * (⟪bNN, tail⟫_ℂ).re) ≤ (2 * ‖lerayConvHm m hm‖ * R ^ 3) / ((N : ℝ) + 1) := by
      have h := mul_le_mul_of_nonneg_left htail_bd (by norm_num : (0 : ℝ) ≤ 2)
      linarith [show 2 * ((‖lerayConvHm m hm‖ * R ^ 3) / ((N : ℝ) + 1)) =
        (2 * ‖lerayConvHm m hm‖ * R ^ 3) / ((N : ℝ) + 1) by ring]
    linarith [hdiff_bd, htail2]
  have hgr := gronwall_continuous_le hT₀_pos.le (y := fun t => ‖w t‖ ^ 2)
    (g := fun _ => 6 * G) (y0 := ‖w 0‖ ^ 2 + C / ((N : ℝ) + 1))
    (hw_cont.norm.pow 2) continuousOn_const (fun _ _ => by positivity)
    (fun t ht => by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (fun s hs => (hderiv s ⟨hs.1, hs.2.trans ht.2⟩).continuousWithinAt.mono
          (Icc_subset_Icc_right ht.2))
        (fun s hs => (hderiv s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
          (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
        ((hdrv_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      have hmono := intervalIntegral.integral_mono_on ht.1
        ((hdrv_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1)
        (((continuousOn_const.mul ((hw_cont.mono (Icc_subset_Icc_right ht.2)).norm.pow 2)).add
          continuousOn_const).intervalIntegrable_of_Icc (μ := volume) ht.1)
        (fun s hs => hpw s ⟨hs.1, hs.2.trans ht.2⟩)
      have h_c1 : IntervalIntegrable (fun s => 6 * G * ‖w s‖ ^ 2) volume 0 t :=
        (continuousOn_const.mul ((hw_cont.mono (Icc_subset_Icc_right ht.2)).norm.pow 2)).intervalIntegrable_of_Icc ht.1
      have h_int_eq : (∫ s in (0 : ℝ)..t, (6 * G * ‖w s‖ ^ 2 +
            (2 * ‖lerayConvHm m hm‖ * R ^ 3) / ((N : ℝ) + 1))) =
          (∫ s in (0 : ℝ)..t, 6 * G * ‖w s‖ ^ 2) +
            t * ((2 * ‖lerayConvHm m hm‖ * R ^ 3) / ((N : ℝ) + 1)) := by
        rw [intervalIntegral.integral_add h_c1 intervalIntegrable_const,
            intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply] at hmono
      rw [h_int_eq] at hmono
      have hct : t * ((2 * ‖lerayConvHm m hm‖ * R ^ 3) / ((N : ℝ) + 1)) ≤ C / ((N : ℝ) + 1) := by
        dsimp only [C]
        calc t * ((2 * ‖lerayConvHm m hm‖ * R ^ 3) / ((N : ℝ) + 1))
            ≤ T₀ * ((2 * ‖lerayConvHm m hm‖ * R ^ 3) / ((N : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right ht.2 (by positivity)
          _ = (2 * ‖lerayConvHm m hm‖ * R ^ 3 * T₀) / ((N : ℝ) + 1) := by ring
      linarith [hftc, hmono, hct])
  intro t ht
  have hw0 : w 0 = galerkinProj M 0 u₀_l2 - galerkinProj N 0 u₀_l2 := by
    dsimp only [w]; rw [SM.init_eq, SN.init_eq]
  have hgi : ∫ _s in (0 : ℝ)..t, (6 * G) ≤ 6 * G * T₀ := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    nlinarith [ht.2, hG_nn]
  exact (hgr t ht).trans (by
    rw [hw0]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hgi) (by positivity))

/-- **Existence of bounded `H^m` Euler solutions via inviscid Galerkin limit** on
`[0, strongLifespan m ‖u₀‖]`, together with the `H^m` Grönwall bound. -/
theorem exists_euler_bounded_solution_with_gronwall {m : ℕ} (hm : 3 ≤ m)
    {u₀ : PeriodicSobolevVec 3 m} (hu₀_real : IsRealVec u₀) (hu₀_div : IsDivFree u₀) :
    let T₀ : ℝ := strongLifespan m ‖u₀‖
    let hm5 : (5 : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : 5 < 2 * m)
    ∃ w : ℝ → PeriodicSobolevVec 3 m,
      IsEulerBoundedSolution u₀ hm T₀ w ∧
      ∀ t ∈ Icc (0 : ℝ) T₀,
        ‖w t‖ ^ 2 ≤ ‖u₀‖ ^ 2 *
          Real.exp (2 * commutatorConst m * ∫ s in (0 : ℝ)..t, gradInfNorm hm5 (w s)) := by
  intro T₀
  have hm5 : (5 : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : 5 < 2 * m)
  have h0m : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3m : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h0m1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  have h1m1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  have hT₀_pos : 0 < T₀ := strongLifespan_pos m ‖u₀‖
  let u₀_l2 : PeriodicSobolevVec 3 0 := inclusionVec h0m u₀
  have hu₀_l2_real : IsRealVec u₀_l2 := isRealVec_inclusionVec h0m hu₀_real
  have hu₀_l2_div : IsDivFree u₀_l2 := isDivFree_inclusionVec h0m hu₀_div
  let S : ∀ N : ℕ, GalerkinSolution 0 N u₀_l2 :=
    fun N => Classical.choice (exists_euler_galerkin_solution N hu₀_l2_real)
  let uN : ℕ → ℝ → PeriodicSobolevVec 3 0 := fun N t => ((S N).traj t).1
  let vN : ℕ → ℝ → PeriodicSobolevVec 3 m := fun N t => galerkinLift N (s := 0) (t := m) (uN N t)
  let R : ℝ := 2 * Real.sqrt (1 + ‖u₀‖ ^ 2)
  have hR_pos : 0 < R := by positivity
  have hbd_vN : ∀ N, ∀ t ∈ Icc (0 : ℝ) T₀, ‖vN N t‖ ≤ R := fun N t ht => by
    have hsq := euler_galerkin_hm_local_bound hm (S N) t ht
    exact le_of_sq_le_sq (by
      dsimp only [R]; rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num; exact hsq) hR_pos.le
  have hinc_vN : ∀ N t, inclusionVec h0m (vN N t) = uN N t := fun N t => by
    dsimp only [vN, uN]; rw [inclusionVec_galerkinLift, ((S N).traj t).2.1]
  have huN_cont : ∀ N, ContinuousOn (uN N) (Icc 0 T₀) := fun N =>
    (GalerkinSpace N).subtypeL.continuous.comp_continuousOn fun t ht =>
      (((S N).hasDerivWithinAt t ht.1).mono Icc_subset_Ici_self).continuousWithinAt
  -- Uniform `L²` Cauchy sequence on `Icc 0 T₀`
  let G : ℝ := 9 * sobolevEmbedConst 3 ((m : ℝ) - 1) * R
  let C : ℝ := 2 * ‖lerayConvHm m hm‖ * R ^ 3 * T₀
  have hcauchy : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ M ≥ N₀, ∀ t ∈ Icc (0 : ℝ) T₀,
      ‖uN M t - uN N t‖ < ε := by
    intro ε hε
    let E := Real.exp (6 * G * T₀)
    have hE_pos : 0 < E := Real.exp_pos _
    let η := ε ^ 2 / (4 * E)
    have hη_pos : 0 < η := by positivity
    have hp_lim := Metric.tendsto_atTop.mp (tendsto_galerkinProj hu₀_l2_div) (Real.sqrt η / 2)
      (by positivity)
    obtain ⟨N₁, hN₁⟩ := hp_lim
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (C / η)
    refine ⟨max N₁ N₂, fun N hN M hM t ht => ?_⟩
    have hsym : ∀ A B, A ≤ B → max N₁ N₂ ≤ A → ‖uN B t - uN A t‖ < ε := fun A B hAB hA => by
      have hAN₁ : N₁ ≤ A := (le_max_left _ _).trans hA
      have hBN₁ : N₁ ≤ B := hAN₁.trans hAB
      have hAN₂ : N₂ ≤ A := (le_max_right _ _).trans hA
      have hproj_d : ‖galerkinProj B 0 u₀_l2 - galerkinProj A 0 u₀_l2‖ < Real.sqrt η := by
        have h1 := hN₁ B hBN₁
        have h2 := hN₁ A hAN₁
        rw [dist_eq_norm] at h1 h2
        calc ‖galerkinProj B 0 u₀_l2 - galerkinProj A 0 u₀_l2‖
            ≤ ‖galerkinProj B 0 u₀_l2 - u₀_l2‖ + ‖u₀_l2 - galerkinProj A 0 u₀_l2‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = ‖galerkinProj B 0 u₀_l2 - u₀_l2‖ + ‖galerkinProj A 0 u₀_l2 - u₀_l2‖ := by
              rw [norm_sub_rev u₀_l2]
          _ < Real.sqrt η / 2 + Real.sqrt η / 2 := add_lt_add h1 h2
          _ = Real.sqrt η := add_halves _
      have hproj_sq : ‖galerkinProj B 0 u₀_l2 - galerkinProj A 0 u₀_l2‖ ^ 2 ≤ η := by
        have := pow_le_pow_left₀ (norm_nonneg _) hproj_d.le 2
        rwa [Real.sq_sqrt hη_pos.le] at this
      have htail_le : C / ((A : ℝ) + 1) ≤ η := by
        have hA_gt : C / η < (A : ℝ) + 1 := by
          calc C / η < (N₂ : ℝ) := hN₂
            _ ≤ (A : ℝ) := by exact_mod_cast hAN₂
            _ < (A : ℝ) + 1 := by linarith
        rw [div_le_iff₀ (by positivity)]
        have := (div_lt_iff₀ hη_pos).mp hA_gt
        linarith
      have hcb := euler_galerkin_cauchy_l2 hm hAB (S A) (S B) t ht
      have hlt : ‖uN B t - uN A t‖ ^ 2 < ε ^ 2 := by
        calc ‖uN B t - uN A t‖ ^ 2
            ≤ (η + η) * E := hcb.trans (mul_le_mul_of_nonneg_right (add_le_add hproj_sq htail_le) hE_pos.le)
          _ = ε ^ 2 / 2 := by dsimp only [η]; field_simp [hE_pos.ne']; ring
          _ < ε ^ 2 := half_lt_self (sq_pos_of_pos hε)
      nlinarith [norm_nonneg (uN B t - uN A t)]
    rcases le_total N M with hle | hge
    · exact hsym N M hle hN
    · rw [norm_sub_rev]; exact hsym M N hge hM
  -- Pointwise limit `w0` and uniform convergence on `Icc 0 T₀`
  have hw0_exists : ∀ t ∈ Icc (0 : ℝ) T₀, ∃ y : PeriodicSobolevVec 3 0,
      Tendsto (fun N => uN N t) atTop (𝓝 y) := fun t ht =>
    cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => by
      obtain ⟨N₀, hN₀⟩ := hcauchy ε hε
      exact ⟨N₀, fun M hM N hN => by rw [dist_eq_norm]; exact hN₀ N hN M hM t ht⟩)
  let w0 : ℝ → PeriodicSobolevVec 3 0 := fun t =>
    if ht : t ∈ Icc (0 : ℝ) T₀ then Classical.choose (hw0_exists t ht) else 0
  have hw0_lim : ∀ t ∈ Icc (0 : ℝ) T₀, Tendsto (fun N => uN N t) atTop (𝓝 (w0 t)) := fun t ht => by
    simp only [w0, ht, ↓reduceDIte]; exact Classical.choose_spec (hw0_exists t ht)
  have hw0_unif : TendstoUniformlyOn uN w0 atTop (Icc 0 T₀) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hcauchy (ε / 2) (half_pos hε)
    refine eventually_atTop.mpr ⟨N₀, fun N hN t ht => ?_⟩
    rw [dist_eq_norm]
    have hlim : Tendsto (fun M => ‖uN M t - uN N t‖) atTop (𝓝 ‖w0 t - uN N t‖) :=
      ((hw0_lim t ht).sub tendsto_const_nhds).norm
    exact (le_of_tendsto hlim (eventually_atTop.mpr ⟨N₀, fun M hM => (hN₀ N hN M hM t ht).le⟩)).trans_lt
      (half_lt_self hε)
  have hw0_cont : ContinuousOn w0 (Icc 0 T₀) :=
    hw0_unif.continuousOn (Eventually.of_forall huN_cont).frequently
  -- Weak lower semicontinuity helper for `H^m` norm
  have hwlsc : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T₀) (B : ℝ),
      (∀ N, ‖vN N t‖ ^ 2 ≤ B) →
      (∀ i : Fin 3, Summable fun k : Fin 3 → ℤ =>
        (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) * ‖(w0 t i).coeff k‖ ^ 2) ∧
      ∑ i : Fin 3, ∑' k : Fin 3 → ℤ,
        (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) * ‖(w0 t i).coeff k‖ ^ 2 ≤ B := fun t ht B hB => by
    have hfin : ∀ (F : Finset (Fin 3 → ℤ)),
        ∑ i : Fin 3, ∑ k ∈ F, (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) * ‖(w0 t i).coeff k‖ ^ 2 ≤ B :=
      fun F => by
        have hlim : Tendsto (fun N =>
            ∑ i : Fin 3, ∑ k ∈ F, (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) * ‖(vN N t i).coeff k‖ ^ 2)
            atTop (𝓝 (∑ i : Fin 3, ∑ k ∈ F,
              (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) * ‖(w0 t i).coeff k‖ ^ 2)) :=
          tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ => by
            have hc : Tendsto (fun N => (vN N t i).coeff k) atTop (𝓝 ((w0 t i).coeff k)) :=
              ((continuous_coeff_l2 i k).continuousAt.tendsto.comp
                (hw0_lim t ht)).congr fun N => by simp [← hinc_vN N t]
            exact (hc.norm.pow 2).const_mul _
        exact le_of_tendsto hlim (Eventually.of_forall fun N => by
          refine le_trans ?_ (hB N)
          rw [PiLp.norm_sq_eq_of_L2]
          exact Finset.sum_le_sum fun i _ => by
            rw [PeriodicSobolev.norm_sq_eq_tsum]
            exact (vN N t i).summable_norm_sq.sum_le_tsum F (fun _ _ => by positivity))
    have hB_nn : 0 ≤ B := (sq_nonneg ‖vN 0 t‖).trans (hB 0)
    have hsumm : ∀ i : Fin 3, Summable fun k : Fin 3 → ℤ =>
        (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) * ‖(w0 t i).coeff k‖ ^ 2 := fun i =>
      summable_of_sum_le (fun _ => by positivity) fun F =>
        (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun _ _ => by positivity)
          (Finset.mem_univ i)).trans (hfin F)
    refine ⟨hsumm, ?_⟩
    rw [← Summable.tsum_finsetSum fun i _ => hsumm i]
    exact Real.tsum_le_of_sum_le (fun _ => Finset.sum_nonneg fun _ _ => by positivity) fun F => by
      rw [Finset.sum_comm]; exact hfin F
  -- Lift `w0` to `w : ℝ → PeriodicSobolevVec 3 m`
  let w : ℝ → PeriodicSobolevVec 3 m := fun t =>
    if ht : t ∈ Icc (0 : ℝ) T₀ then
      WithLp.toLp 2 fun i : Fin 3 =>
        PeriodicSobolev.ofCoeff (m : ℝ) (fun k => (w0 t i).coeff k)
          ((PeriodicSobolev.memℓp_weighted_iff (m : ℝ) _).mpr
            ((hwlsc t ht (R ^ 2) (fun N => pow_le_pow_left₀ (norm_nonneg _) (hbd_vN N t ht) 2)).1 i))
    else 0
  have hinc_w : ∀ t ∈ Icc (0 : ℝ) T₀, inclusionVec h0m (w t) = w0 t := fun t ht => by
    apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
    simp only [w, ht, ↓reduceDIte, coeff_inclusionVec, PeriodicSobolev.coeff_ofCoeff]
  have hw_coeff : ∀ t ∈ Icc (0 : ℝ) T₀, ∀ i k, ((w t) i).coeff k = (w0 t i).coeff k :=
    fun t ht i k => by
      have := congrArg (fun x : PeriodicSobolevVec 3 0 => (x i).coeff k) (hinc_w t ht)
      simpa only [coeff_inclusionVec] using this
  have hbd_w : ∀ t ∈ Icc (0 : ℝ) T₀, ‖w t‖ ≤ R := fun t ht => by
    have h := (hwlsc t ht (R ^ 2) (fun N => pow_le_pow_left₀ (norm_nonneg _) (hbd_vN N t ht) 2)).2
    have hsq : ‖w t‖ ^ 2 ≤ R ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
      rw [PeriodicSobolev.norm_sq_eq_tsum]
      exact le_of_eq (tsum_congr fun k => by rw [hw_coeff t ht i k])
    exact le_of_sq_le_sq hsq hR_pos.le
  have hw_init : w 0 = u₀ := by
    have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) T₀ := ⟨le_rfl, hT₀_pos.le⟩
    have hw0_zero : w0 0 = u₀_l2 :=
      tendsto_nhds_unique (hw0_lim 0 h0mem)
        ((tendsto_galerkinProj hu₀_l2_div).congr fun N => ((S N).init_eq).symm)
    apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
    rw [hw_coeff 0 h0mem i k, hw0_zero]; simp [u₀_l2]
  have hw_real : ∀ t ∈ Icc (0 : ℝ) T₀, IsRealVec (w t) := fun t ht i k => by
    have h1 : Tendsto (fun N => conj ((uN N t i).coeff k)) atTop (𝓝 (conj ((w0 t i).coeff k))) :=
      Complex.continuous_conj.continuousAt.tendsto.comp
        ((continuous_coeff_l2 i k).continuousAt.tendsto.comp (hw0_lim t ht))
    have h2 : Tendsto (fun N => (uN N t i).coeff (-k)) atTop (𝓝 ((w0 t i).coeff (-k))) :=
      (continuous_coeff_l2 i (-k)).continuousAt.tendsto.comp (hw0_lim t ht)
    rw [hw_coeff t ht i k, hw_coeff t ht i (-k)]
    exact tendsto_nhds_unique h2 (h1.congr fun N => (((S N).traj t).2.2 i k).symm)
  have hw_div : ∀ t ∈ Icc (0 : ℝ) T₀, IsDivFree (w t) := fun t ht k => by
    have hlim : Tendsto (fun N => ∑ i : Fin 3, (torusFreq k i : ℂ) * (uN N t i).coeff k)
        atTop (𝓝 (∑ i : Fin 3, (torusFreq k i : ℂ) * (w0 t i).coeff k)) :=
      tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul
        ((continuous_coeff_l2 i k).continuousAt.tendsto.comp (hw0_lim t ht))
    have hzero := tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun N =>
      (isDivFree_of_mem_galerkinSpace ((S N).traj t).2 k).symm)
    simpa only [hw_coeff t ht] using hzero
  -- Uniform convergence in `H^r` for every `0 ≤ r < m` via Fourier–Hölder interpolation
  have hvN_unif_r : ∀ r : ℝ, (hr0 : 0 ≤ r) → (hrm : r < m) →
      TendstoUniformlyOn (fun N t => inclusionVec hrm.le (vN N t))
        (fun t => inclusionVec hrm.le (w t)) atTop (Icc 0 T₀) := fun r hr0 hrm => by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hθ_pos : 0 < 1 - r / m := by rw [sub_pos, div_lt_one hm_pos]; exact hrm
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let K : ℝ := (2 * R + 1) ^ (r / m)
    have hK_pos : 0 < K := Real.rpow_pos_of_pos (by linarith) _
    let δ : ℝ := (ε / (2 * K)) ^ (1 / (1 - r / m))
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hw0_unif δ hδ_pos)
    refine eventually_atTop.mpr ⟨N₀, fun N hN t ht => ?_⟩
    rw [dist_eq_norm]
    have hint := norm_inclusionVec_interp hm_pos hr0 hrm.le (w t - vN N t)
    rw [map_sub, map_sub] at hint
    have h1 : ‖w t - vN N t‖ ≤ 2 * R + 1 := by
      calc ‖w t - vN N t‖ ≤ ‖w t‖ + ‖vN N t‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add (hbd_w t ht) (hbd_vN N t ht)
        _ ≤ 2 * R + 1 := by linarith
    have h2 : ‖inclusionVec h0m (w t) - inclusionVec h0m (vN N t)‖ ≤ δ := by
      rw [hinc_w t ht, hinc_vN N t, ← dist_eq_norm]; exact (hN₀ N hN t ht).le
    calc ‖inclusionVec hrm.le (w t) - inclusionVec hrm.le (vN N t)‖
        ≤ ‖inclusionVec h0m (w t) - inclusionVec h0m (vN N t)‖ ^ (1 - r / m) *
            ‖w t - vN N t‖ ^ (r / m) := hint
      _ ≤ δ ^ (1 - r / m) * (2 * R + 1) ^ (r / m) :=
          mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) h2 hθ_pos.le)
            (Real.rpow_le_rpow (norm_nonneg _) h1 (div_nonneg hr0 hm_pos.le))
            (by positivity) (by positivity)
      _ = ε / 2 := by
          dsimp only [δ]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ_pos.ne', Real.rpow_one]
          dsimp only [K]; field_simp [hK_pos.ne']
      _ < ε := half_lt_self hε
  -- Pass to the limit in the `L²` integral equation
  have hconv_unif : TendstoUniformlyOn
      (fun N s => galerkinConvCLM N (uN N s) (uN N s))
      (fun s => inclusionVec h0m1 (lerayConvHm m hm (w s) (w s))) atTop (Icc 0 T₀) := by
    have h2m_lt : (2 : ℝ) < m := by exact_mod_cast (by omega : 2 < m)
    have hvN_u2 := hvN_unif_r 2 (by norm_num) h2m_lt
    have hw2_cont : ContinuousOn (fun s => inclusionVec h2m_lt.le (w s)) (Icc 0 T₀) :=
      continuousOn_inclusionVec_of_bounded hm (by norm_num) h2m_lt hbd_w
        (hw0_cont.congr fun s hs => hinc_w s hs)
    have hB_unif : TendstoUniformlyOn
        (fun N s => inclusionVec h0m1 (lerayConvHm m hm (vN N s) (vN N s)))
        (fun s => inclusionVec h0m1 (lerayConvHm m hm (w s) (w s))) atTop (Icc 0 T₀) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      let K : ℝ := ‖lerayConvH2‖ * (2 * R) + 1
      have hK_pos : 0 < K := by positivity
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hvN_u2 (ε / K) (by positivity))
      refine eventually_atTop.mpr ⟨N₀, fun N hN s hs => ?_⟩
      rw [dist_eq_norm, inclusionVec_lerayConvH2_eq hm (w s) (w s),
          inclusionVec_lerayConvH2_eq hm (vN N s) (vN N s), ← map_sub]
      let a := inclusionVec h2m_lt.le (w s)
      let b := inclusionVec h2m_lt.le (vN N s)
      have ha : ‖a‖ ≤ R := by
        have hsq : ‖a‖ ^ 2 ≤ ‖w s‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
          exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
            (PeriodicSobolev.norm_inclusionCLM_le h2m_lt.le _) 2
        exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans (hbd_w s hs)
      have hb : ‖b‖ ≤ R := by
        have hsq : ‖b‖ ^ 2 ≤ ‖vN N s‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
          exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
            (PeriodicSobolev.norm_inclusionCLM_le h2m_lt.le _) 2
        exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans (hbd_vN N s hs)
      have hinc_le : ‖inclusionVec (by norm_num : (0 : ℝ) ≤ 1)
          (lerayConvH2 a a - lerayConvH2 b b)‖ ≤ ‖lerayConvH2 a a - lerayConvH2 b b‖ := by
        have hsq : ‖inclusionVec (by norm_num : (0 : ℝ) ≤ 1)
            (lerayConvH2 a a - lerayConvH2 b b)‖ ^ 2 ≤ ‖lerayConvH2 a a - lerayConvH2 b b‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
          exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
            (PeriodicSobolev.norm_inclusionCLM_le (by norm_num : (0 : ℝ) ≤ 1) _) 2
        exact le_of_sq_le_sq hsq (norm_nonneg _)
      have hbilin : lerayConvH2 a a - lerayConvH2 b b =
          lerayConvH2 (a - b) a + lerayConvH2 b (a - b) := by
        rw [map_sub lerayConvH2, sub_apply, map_sub (lerayConvH2 b)]; abel
      have hab_lt : ‖a - b‖ < ε / K := by
        rw [← dist_eq_norm]; exact hN₀ N hN s hs
      calc ‖inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (lerayConvH2 a a - lerayConvH2 b b)‖
          ≤ ‖lerayConvH2 (a - b) a + lerayConvH2 b (a - b)‖ := by rw [← hbilin]; exact hinc_le
        _ ≤ ‖lerayConvH2 (a - b) a‖ + ‖lerayConvH2 b (a - b)‖ := norm_add_le _ _
        _ ≤ ‖lerayConvH2‖ * ‖a - b‖ * ‖a‖ + ‖lerayConvH2‖ * ‖b‖ * ‖a - b‖ :=
            add_le_add (lerayConvH2.le_opNorm₂ _ _) (lerayConvH2.le_opNorm₂ _ _)
        _ ≤ ‖lerayConvH2‖ * (2 * R) * ‖a - b‖ := by
            have := mul_le_mul_of_nonneg_left ha (mul_nonneg (norm_nonneg lerayConvH2) (norm_nonneg (a - b)))
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (norm_nonneg lerayConvH2)) (norm_nonneg (a - b))
            linarith
        _ ≤ K * ‖a - b‖ := mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (norm_nonneg _)
        _ < K * (ε / K) := mul_lt_mul_of_pos_left hab_lt hK_pos
        _ = ε := mul_div_cancel₀ ε hK_pos.ne'
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hB_unif (ε / 2) (half_pos hε))
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * ‖lerayConvHm m hm‖ * R ^ 2 / ε)
    refine eventually_atTop.mpr ⟨max N₁ N₂, fun N hN s hs => ?_⟩
    have h1 := hN₁ N ((le_max_left _ _).trans hN) s hs
    have htail : ‖inclusionVec h0m1 (lerayConvHm m hm (vN N s) (vN N s)) -
        galerkinConvCLM N (uN N s) (uN N s)‖ < ε / 2 := by
      rw [galerkinConvCLM_eq_proj_lerayConvHm hm ((S N).traj s).2]
      have hdivB : IsDivFree (lerayConvHm m hm (vN N s) (vN N s)) :=
        (isDivFree_iff_lerayProjCLM_eq_self _).mpr <|
          PiLp.ext fun i => PeriodicSobolev.ext_coeff fun k => by
            rw [coeff_lerayProjCLM]
            have hcoeff : ∀ l : Fin 3, ((lerayConvHm m hm (vN N s) (vN N s)) l).coeff k =
                ((lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3) (uN N s) (uN N s)) l).coeff k := fun l => by
              have hl := congrArg (fun x : PeriodicSobolevVec 3 (-3) => (x l).coeff k)
                (inclusionVec_lerayConvHm m hm (vN N s) (vN N s))
              simpa only [coeff_inclusionVec, hinc_vN N s] using hl
            simp_rw [hcoeff, coeff_lerayConvCLM]
            exact congrFun (leraySymbol_idem k _) i
      have ht := norm_tail_l2_le (N := N) h1m1 hdivB
      have hbn : ‖lerayConvHm m hm (vN N s) (vN N s)‖ ≤ ‖lerayConvHm m hm‖ * R ^ 2 := by
        calc _ ≤ ‖lerayConvHm m hm‖ * ‖vN N s‖ * ‖vN N s‖ := (lerayConvHm m hm).le_opNorm₂ _ _
          _ ≤ ‖lerayConvHm m hm‖ * R * R :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hbd_vN N s hs) (norm_nonneg (lerayConvHm m hm)))
                (hbd_vN N s hs) (norm_nonneg _) (by positivity)
          _ = ‖lerayConvHm m hm‖ * R ^ 2 := by ring
      have hN_gt : 2 * ‖lerayConvHm m hm‖ * R ^ 2 / ε < (N : ℝ) + 1 :=
        hN₂.trans_le (by
          have : (N₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast ((le_max_right _ _).trans hN)
          linarith)
      calc _ ≤ ‖lerayConvHm m hm (vN N s) (vN N s)‖ / ((N : ℝ) + 1) := ht
        _ ≤ (‖lerayConvHm m hm‖ * R ^ 2) / ((N : ℝ) + 1) :=
            div_le_div_of_nonneg_right hbn (by positivity)
        _ < ε / 2 := by
            rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ hε).mp hN_gt
            linarith
    rw [dist_eq_norm] at h1 ⊢
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (by linarith)
  have hw_int : ∀ t ∈ Icc (0 : ℝ) T₀,
      inclusionVec h0m (w t) =
        inclusionVec h0m u₀ - ∫ s in (0 : ℝ)..t, inclusionVec h0m1 (lerayConvHm m hm (w s) (w s)) :=
    fun t ht => by
      have hgal_eq : ∀ N, uN N t = galerkinProj N 0 u₀_l2 -
          ∫ s in (0 : ℝ)..t, galerkinConvCLM N (uN N s) (uN N s) := fun N => by
        have hd : ∀ s ∈ Icc (0 : ℝ) t,
            HasDerivWithinAt (uN N) (-galerkinConvCLM N (uN N s) (uN N s)) (Icc 0 t) s :=
          fun s hs => ((GalerkinSpace N).subtypeL.hasFDerivAt.comp_hasDerivWithinAt s
            (((S N).hasDerivWithinAt s hs.1).mono fun _ h => h.1)).congr_deriv (by
              change -(0 : ℝ) • galerkinStokesCLM N (uN N s) -
                galerkinConvCLM N (uN N s) (uN N s) = _
              simp)
        have hc : ContinuousOn (fun s => -galerkinConvCLM N (uN N s) (uN N s)) (Icc 0 t) :=
          (((galerkinConvCLM N).continuous.comp_continuousOn
            ((huN_cont N).mono (Icc_subset_Icc_right ht.2))).clm_apply
            ((huN_cont N).mono (Icc_subset_Icc_right ht.2))).neg
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
          (fun s hs => (hd s hs).continuousWithinAt)
          (fun s hs => (hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
          (hc.intervalIntegrable_of_Icc ht.1)
        rw [intervalIntegral.integral_neg, show uN N 0 = galerkinProj N 0 u₀_l2 from (S N).init_eq] at hftc
        have h1 : uN N t - galerkinProj N 0 u₀_l2 =
            -∫ s in (0 : ℝ)..t, galerkinConvCLM N (uN N s) (uN N s) := hftc.symm
        calc uN N t = (uN N t - galerkinProj N 0 u₀_l2) + galerkinProj N 0 u₀_l2 :=
              (sub_add_cancel _ _).symm
          _ = (-∫ s in (0 : ℝ)..t, galerkinConvCLM N (uN N s) (uN N s)) + galerkinProj N 0 u₀_l2 := by
              rw [h1]
          _ = galerkinProj N 0 u₀_l2 - ∫ s in (0 : ℝ)..t, galerkinConvCLM N (uN N s) (uN N s) := by
              rw [add_comm, sub_eq_add_neg]
      have hB_cont := continuousOn_lerayConvHm_l2_of_bounded hm hbd_w
        (hw0_cont.congr fun s hs => hinc_w s hs)
      have hint_lim : Tendsto
          (fun N => ∫ s in (0 : ℝ)..t, galerkinConvCLM N (uN N s) (uN N s))
          atTop (𝓝 (∫ s in (0 : ℝ)..t, inclusionVec h0m1 (lerayConvHm m hm (w s) (w s)))) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
          (Metric.tendstoUniformlyOn_iff.mp hconv_unif (ε / (T₀ + 1)) (by positivity))
        refine eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩
        rw [dist_eq_norm, ← intervalIntegral.integral_sub]
        · calc ‖∫ s in (0 : ℝ)..t, (galerkinConvCLM N (uN N s) (uN N s) -
                  inclusionVec h0m1 (lerayConvHm m hm (w s) (w s)))‖
              ≤ (ε / (T₀ + 1)) * |t - 0| :=
                intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
                  rw [uIoc_of_le ht.1] at hs
                  rw [← dist_eq_norm, dist_comm]
                  exact (hN₀ N hN s ⟨hs.1.le, hs.2.trans ht.2⟩).le
            _ = (ε / (T₀ + 1)) * t := by rw [sub_zero, abs_of_nonneg ht.1]
            _ ≤ (ε / (T₀ + 1)) * T₀ := mul_le_mul_of_nonneg_left ht.2 (by positivity)
            _ < (ε / (T₀ + 1)) * (T₀ + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
            _ = ε := div_mul_cancel₀ ε (by positivity)
        · exact (((galerkinConvCLM N).continuous.comp_continuousOn
            ((huN_cont N).mono (Icc_subset_Icc_right ht.2))).clm_apply
            ((huN_cont N).mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
        · exact (hB_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      rw [hinc_w t ht]
      exact tendsto_nhds_unique (hw0_lim t ht)
        (((tendsto_galerkinProj hu₀_l2_div).sub hint_lim).congr fun N => (hgal_eq N).symm)
  -- Grönwall bound via uniform convergence of `gradInfNorm` and weak lower semicontinuity
  have hgrad_unif : TendstoUniformlyOn (fun N s => gradInfNorm hm5 (vN N s))
      (fun s => gradInfNorm hm5 (w s)) atTop (Icc 0 T₀) := by
    have hr_lt : (11 / 4 : ℝ) < m := by linarith
    have hr5 : (5 : ℝ) < 2 * (11 / 4 : ℝ) := by norm_num
    have hgrad_eq : ∀ u : PeriodicSobolevVec 3 m,
        gradInfNorm hm5 u = gradInfNorm hr5 (inclusionVec hr_lt.le u) :=
      fun u => gradInfNorm_inclusionVec hm5 hr5 hr_lt.le u
    have hvN_ur := hvN_unif_r (11 / 4) (by norm_num) hr_lt
    let Cg : ℝ := 9 * sobolevEmbedConst 3 ((11 / 4 : ℝ) - 1) + 1
    have hCg_pos : 0 < Cg := by
      dsimp only [Cg]; linarith [sobolevEmbedConst_nonneg 3 ((11 / 4 : ℝ) - 1)]
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hvN_ur (ε / Cg) (by positivity))
    refine eventually_atTop.mpr ⟨N₀, fun N hN s hs => ?_⟩
    rw [hgrad_eq, hgrad_eq, Real.dist_eq]
    have hsub_le : ∀ a b : PeriodicSobolevVec 3 (11 / 4),
        |gradInfNorm hr5 a - gradInfNorm hr5 b| ≤ gradInfNorm hr5 (a - b) := fun a b => by
      rw [abs_le]
      have htri : ∀ x y : PeriodicSobolevVec 3 (11 / 4),
          gradInfNorm hr5 (x + y) ≤ gradInfNorm hr5 x + gradInfNorm hr5 y := fun x y => by
        unfold gradInfNorm
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun l _ => ?_
        simpa only [PiLp.add_apply, map_add] using norm_add_le _ _
      constructor
      · have h := htri (b - a) a
        have hneg : gradInfNorm hr5 (b - a) = gradInfNorm hr5 (a - b) := by
          unfold gradInfNorm
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
          rw [show (inclusionVec (by linarith : (11 / 4 : ℝ) - 1 + 1 ≤ 11 / 4) (b - a)).ofLp l =
                -((inclusionVec (by linarith : (11 / 4 : ℝ) - 1 + 1 ≤ 11 / 4) (a - b)).ofLp l) by
              rw [show b - a = -(a - b) by abel, map_neg, PiLp.neg_apply],
              map_neg, map_neg, norm_neg]
        rw [sub_add_cancel, hneg] at h; linarith
      · have h := htri (a - b) b; rw [sub_add_cancel] at h; linarith
    have hdiff := hsub_le (inclusionVec hr_lt.le (w s)) (inclusionVec hr_lt.le (vN N s))
    have hsob := gradInfNorm_le_sobolev hr5 (inclusionVec hr_lt.le (w s) - inclusionVec hr_lt.le (vN N s))
    have hd := hN₀ N hN s hs; rw [dist_eq_norm] at hd
    calc |gradInfNorm hr5 (inclusionVec hr_lt.le (w s)) -
            gradInfNorm hr5 (inclusionVec hr_lt.le (vN N s))|
        ≤ 9 * sobolevEmbedConst 3 ((11 / 4 : ℝ) - 1) *
            ‖inclusionVec hr_lt.le (w s) - inclusionVec hr_lt.le (vN N s)‖ := hdiff.trans hsob
      _ ≤ Cg * ‖inclusionVec hr_lt.le (w s) - inclusionVec hr_lt.le (vN N s)‖ :=
          mul_le_mul_of_nonneg_right (by dsimp only [Cg]; linarith) (norm_nonneg _)
      _ < Cg * (ε / Cg) := mul_lt_mul_of_pos_left hd hCg_pos
      _ = ε := mul_div_cancel₀ ε hCg_pos.ne'
  have hw_gronwall : ∀ t ∈ Icc (0 : ℝ) T₀,
      ‖w t‖ ^ 2 ≤ ‖u₀‖ ^ 2 *
        Real.exp (2 * commutatorConst m * ∫ s in (0 : ℝ)..t, gradInfNorm hm5 (w s)) :=
    fun t ht => by
      have hg_cont := continuousOn_gradInfNorm_of_bounded hm hbd_w
        (hw0_cont.congr fun s hs => hinc_w s hs)
      have hint_g : Tendsto (fun N => ∫ s in (0 : ℝ)..t, gradInfNorm hm5 (vN N s))
          atTop (𝓝 (∫ s in (0 : ℝ)..t, gradInfNorm hm5 (w s))) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
          (Metric.tendstoUniformlyOn_iff.mp hgrad_unif (ε / (T₀ + 1)) (by positivity))
        refine eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩
        rw [Real.dist_eq, ← intervalIntegral.integral_sub]
        · rw [← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (T₀ + 1)) fun s hs => ?_).trans_lt ?_
          · rw [uIoc_of_le ht.1] at hs
            have h := hN₀ N hN s ⟨hs.1.le, hs.2.trans ht.2⟩
            rw [Real.dist_eq, abs_sub_comm] at h
            exact h.le
          · rw [sub_zero, abs_of_nonneg ht.1]
            calc (ε / (T₀ + 1)) * t
                ≤ (ε / (T₀ + 1)) * T₀ := mul_le_mul_of_nonneg_left ht.2 (by positivity)
              _ < (ε / (T₀ + 1)) * (T₀ + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
              _ = ε := div_mul_cancel₀ ε (by positivity)
        · have hv_cont : ContinuousOn (vN N) (Icc 0 t) :=
            (((galerkinLift N (s := 0) (t := m)).restrictScalars ℝ).comp
              (GalerkinSpace N).subtypeL).continuous.comp_continuousOn
              fun s hs => (((S N).hasDerivWithinAt s hs.1).mono fun _ h => h.1).continuousWithinAt
          exact ((continuous_gradInfNorm hm5).comp_continuousOn hv_cont).intervalIntegrable_of_Icc ht.1
        · exact (hg_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      have hfin_bd : ∀ F : Finset (Fin 3 → ℤ),
          ∑ i : Fin 3, ∑ k ∈ F, (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) * ‖(w t i).coeff k‖ ^ 2 ≤
            ‖u₀‖ ^ 2 *
              Real.exp (2 * commutatorConst m * ∫ s in (0 : ℝ)..t, gradInfNorm hm5 (w s)) :=
        fun F => by
          have hlim_S : Tendsto (fun N =>
              ∑ i : Fin 3, ∑ k ∈ F, (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) * ‖(vN N t i).coeff k‖ ^ 2)
              atTop (𝓝 (∑ i : Fin 3, ∑ k ∈ F,
                (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) * ‖(w t i).coeff k‖ ^ 2)) :=
            tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ => by
              have hc : Tendsto (fun N => (vN N t i).coeff k) atTop (𝓝 ((w t i).coeff k)) := by
                rw [hw_coeff t ht i k]
                exact ((continuous_coeff_l2 i k).continuousAt.tendsto.comp
                  (hw0_lim t ht)).congr fun N => by simp [← hinc_vN N t]
              exact (hc.norm.pow 2).const_mul _
          have hlim_rhs : Tendsto (fun N =>
              ‖u₀‖ ^ 2 *
                Real.exp (2 * commutatorConst m * ∫ s in (0 : ℝ)..t, gradInfNorm hm5 (vN N s)))
              atTop (𝓝 (‖u₀‖ ^ 2 *
                Real.exp (2 * commutatorConst m * ∫ s in (0 : ℝ)..t, gradInfNorm hm5 (w s)))) :=
            tendsto_const_nhds.mul
              (Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hint_g))
          exact le_of_tendsto_of_tendsto hlim_S hlim_rhs (Eventually.of_forall fun N => by
            have h1 : ∑ i : Fin 3, ∑ k ∈ F,
                (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) * ‖(vN N t i).coeff k‖ ^ 2 ≤ ‖vN N t‖ ^ 2 := by
              rw [PiLp.norm_sq_eq_of_L2]
              exact Finset.sum_le_sum fun i _ => by
                rw [PeriodicSobolev.norm_sq_eq_tsum]
                exact (vN N t i).summable_norm_sq.sum_le_tsum F (fun _ _ => by positivity)
            have hg := euler_galerkin_hm_gronwall hm (S N) hT₀_pos.le t ht
            have hinit : ‖vN N 0‖ ^ 2 ≤ ‖u₀‖ ^ 2 := by
              have hv0 : vN N 0 = galerkinProj N m u₀ :=
                PiLp.ext fun i => PeriodicSobolev.ext_coeff fun k => by
                  simp only [vN, uN, (S N).init_eq, coeff_galerkinLift, coeff_galerkinProj]
                  split_ifs with hk
                  · have heq : (fun l => (u₀_l2 l).coeff k) = fun l => (u₀ l).coeff k :=
                      funext fun l => coeff_inclusionVec h0m u₀ l k
                    rw [heq]
                    exact congrFun (leraySymbol_idem k _) i
                  · rfl
              rw [hv0]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_galerkinProj_le _ _ _) 2
            exact h1.trans (hg.trans (mul_le_mul_of_nonneg_right hinit (Real.exp_pos _).le)))
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ i : Fin 3, ‖w t i‖ ^ 2
          = ∑' k : Fin 3 → ℤ, ∑ i : Fin 3,
              (1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ) * ‖(w t i).coeff k‖ ^ 2 := by
            simp_rw [PeriodicSobolev.norm_sq_eq_tsum]
            exact (Summable.tsum_finsetSum fun i _ => (w t i).summable_norm_sq).symm
        _ ≤ _ := Real.tsum_le_of_sum_le (fun _ => Finset.sum_nonneg fun _ _ => by positivity)
            fun F => by rw [Finset.sum_comm]; exact hfin_bd F
  exact ⟨w, ⟨hw_real, hw_div, hw_init, ⟨R, hbd_w⟩,
    hw0_cont.congr fun t ht => hinc_w t ht, hw_int⟩, hw_gronwall⟩

end

end TruthMines.Core.Analysis.FluidKinetic.Euler
