module

public import TruthMines.Core.Analysis.FluidKinetic.Euler.InviscidGalerkin
public import TruthMines.Core.Analysis.FluidKinetic.NavierStokes.StrongBKM

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 3D Periodic Incompressible Euler: Local Strong Well-Posedness, Energy Conservation, and BKM Criterion

This module proves the classical local strong well-posedness theory and the original
**Beale–Kato–Majda (1984)** blow-up / continuation criterion for the 3D unforced periodic
incompressible Euler equations (`ν = 0`) on `𝕋³ = (ℝ/ℤ)³` in `H^m(𝕋³)³` for every integer
`m ≥ 3`:

* `IsEulerStrongSolution`, `IsEulerStrongSolutionOnIco`, `IsGlobalEulerStrongSolution`:
  strong solutions in `C([0, T]; H^m(𝕋³)³) ∩ C¹([0, T]; H^{m-1}(𝕋³)³)` satisfying
  `u(t) = u₀ - ∫₀ᵗ ℙ div(u(s) ⊗ u(s)) ds` in `H^{m-1}(𝕋³)³` (and equivalently with advection
  `ℙ((u · ∇) u)` by `euler_conv_eq_advection`).
* `IsEulerStrongSolution.energy_eq`: exact kinetic-energy conservation
  `‖u(t)‖_{L²}² = ‖u₀‖_{L²}²` for all `t ∈ [0, T]`.
* `IsEulerStrongSolution.weak_eq_boundary`:
  weak formulation against `C¹([0, T]; H³)` divergence-free test functions.
* `IsEulerStrongSolution.unique`: unconditional uniqueness on `[0, T]`.
* `exists_euler_strong_solution_with_gronwall` and `exists_euler_strong_solution`: unconditional
  local strong existence on `[0, strongLifespan m ‖u₀‖]` with full `H^m` norm continuity
  (established via time-shifting, time-reversibility `v(t) = -u(t₀ - t)`, and the `H^m` Grönwall
  estimate).
* `IsEulerStrongSolution.hm_gronwall`, `exists_euler_extension_of_bounded`, `maximalEulerTime`,
  `maximalEulerTime_pos`, and `exists_maximal_euler_solution`: continuation and unique maximal
  strong solution on `[0, T*)` with `H^m` blow-up if `T* < ∞`.
* `euler_bkm_bound_of_integrable_vorticity`, `euler_bkm_continuation`, and `euler_bkm_blowup`:
  the **Beale–Kato–Majda (1984)** theorem (*Comm. Math. Phys.* 94, 61–66).
* Non-vacuous concrete witnesses: steady shear flow (`singleModeInitHm`), exact helical
  Beltrami flow (`beltramiInitHm`, `curl u = 2π u`), and non-stationary nonlinear flow
  (`crossModeInitHm` with `B(u₀, u₀) ≠ 0`).
-/

@[expose] public section

namespace TruthMines.Core.Analysis.FluidKinetic.Euler

open MeasureTheory Set Filter Topology ComplexConjugate
open scoped InnerProductSpace NNReal ENNReal TruthMines.Core.Geometry.EuclideanPeriodization
open TruthMines.Core.Analysis.FluidKinetic
open TruthMines.Core.Analysis.FluidKinetic.NavierStokes

noncomputable section

/-! ## Strong `H^m` Solutions of 3D Incompressible Euler -/

/-- A strong solution of the 3D unforced periodic incompressible Euler equations on `[0, T]`
with initial datum `u₀ ∈ H^m(𝕋³)³` (`m ≥ 3`), continuous into `H^m(𝕋³)³` and satisfying
the Bochner-integral equation `u(t) = u₀ - ∫₀ᵗ ℙ div(u(s) ⊗ u(s)) ds` in `H^{m-1}(𝕋³)³`. -/
structure IsEulerStrongSolution {m : ℕ} (u₀ : PeriodicSobolevVec 3 m)
    (hm : 3 ≤ m) (T : ℝ) (u : ℝ → PeriodicSobolevVec 3 m) : Prop where
  isReal : ∀ t ∈ Icc 0 T, IsRealVec (u t)
  isDivFree : ∀ t ∈ Icc 0 T, IsDivFree (u t)
  init_eq : u 0 = u₀
  continuousOn : ContinuousOn u (Icc 0 T)
  integral_eq : ∀ t ∈ Icc 0 T,
    inclusionVec (by linarith [show (3 : ℝ) ≤ m by exact_mod_cast hm] : ((m : ℝ) - 1) ≤ m) (u t) =
      inclusionVec (by linarith [show (3 : ℝ) ≤ m by exact_mod_cast hm] : ((m : ℝ) - 1) ≤ m) u₀ -
        ∫ s in (0 : ℝ)..t, lerayConvHm m hm (u s) (u s)

/-- A strong 3D Euler solution on the half-open interval `[0, T)` (`T : ℝ≥0∞`). -/
def IsEulerStrongSolutionOnIco {m : ℕ} (u₀ : PeriodicSobolevVec 3 m)
    (hm : 3 ≤ m) (T : ℝ≥0∞) (u : ℝ → PeriodicSobolevVec 3 m) : Prop :=
  0 < T ∧ ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T → IsEulerStrongSolution u₀ hm t u

/-- A global strong 3D Euler solution on `[0, ∞)`. -/
def IsGlobalEulerStrongSolution {m : ℕ} (u₀ : PeriodicSobolevVec 3 m)
    (hm : 3 ≤ m) (u : ℝ → PeriodicSobolevVec 3 m) : Prop :=
  ∀ T : ℝ, 0 ≤ T → IsEulerStrongSolution u₀ hm T u

theorem IsEulerStrongSolution.mono {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m}
    {T₁ T₂ : ℝ} {u : ℝ → PeriodicSobolevVec 3 m} (hu : IsEulerStrongSolution u₀ hm T₂ u)
    (hT : T₁ ≤ T₂) : IsEulerStrongSolution u₀ hm T₁ u where
  isReal := fun t ht => hu.isReal t ⟨ht.1, ht.2.trans hT⟩
  isDivFree := fun t ht => hu.isDivFree t ⟨ht.1, ht.2.trans hT⟩
  init_eq := hu.init_eq
  continuousOn := hu.continuousOn.mono (Icc_subset_Icc_right hT)
  integral_eq := fun t ht => hu.integral_eq t ⟨ht.1, ht.2.trans hT⟩

theorem IsEulerStrongSolution.congr {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m}
    {T : ℝ} {u v : ℝ → PeriodicSobolevVec 3 m} (hu : IsEulerStrongSolution u₀ hm T u)
    (hT : 0 ≤ T) (huv : ∀ t ∈ Icc 0 T, v t = u t) : IsEulerStrongSolution u₀ hm T v where
  isReal := fun t ht => (huv t ht) ▸ hu.isReal t ht
  isDivFree := fun t ht => (huv t ht) ▸ hu.isDivFree t ht
  init_eq := (huv 0 ⟨le_rfl, hT⟩).trans hu.init_eq
  continuousOn := hu.continuousOn.congr huv
  integral_eq := fun t ht => by
    rw [huv t ht, hu.integral_eq t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    rw [huv s ⟨hs.1, hs.2.trans ht.2⟩]

theorem IsEulerStrongSolution.continuousOn_conv {m : ℕ} {u₀ : PeriodicSobolevVec 3 m}
    {hm : 3 ≤ m} {T : ℝ} {u : ℝ → PeriodicSobolevVec 3 m}
    (hu : IsEulerStrongSolution u₀ hm T u) :
    ContinuousOn (fun s => lerayConvHm m hm (u s) (u s)) (Icc 0 T) :=
  ((lerayConvHm m hm).continuous.comp_continuousOn hu.continuousOn).clm_apply hu.continuousOn

/-- Equivalence between `lerayConvHm m hm u u` (`ℙ div(u ⊗ u)`) and the classical advection
operator `ℙ((u · ∇) u)` for divergence-free `u ∈ H^m(𝕋³)³` (`m ≥ 3`). -/
theorem euler_conv_eq_advection {m : ℕ} (hm : 3 ≤ m) {u : PeriodicSobolevVec 3 m}
    (hdiv : IsDivFree u) (i : Fin 3) (k : Fin 3 → ℤ) :
    ((lerayConvHm m hm u u) i).coeff k =
      leraySymbol k (fun l =>
        convectiveCoeff (inclusionVec (Nat.cast_nonneg m) u)
          (inclusionVec (by exact_mod_cast (by omega : 1 ≤ m) : (1 : ℝ) ≤ m) u) l k) i := by
  have h1m : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have h0m : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3m : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h := congrArg (fun x : PeriodicSobolevVec 3 (-3) => (x i).coeff k)
    (inclusionVec_lerayConvHm m hm u u)
  simp only [coeff_inclusionVec] at h
  rw [h, coeff_lerayConvCLM]
  congr 1; funext l
  have hconv := convectiveCoeff_eq_divConvectiveCoeff (u := inclusionVec h1m u)
    (isDivFree_inclusionVec h1m hdiv) (inclusionVec h1m u) l k
  simpa only [inclusionVec_comp] using hconv.symm

/-- Every strong `H^m` Euler solution belongs to `IsEulerBoundedSolution`. -/
theorem IsEulerStrongSolution.toBounded {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m}
    {T : ℝ} (_hT : 0 ≤ T) {u : ℝ → PeriodicSobolevVec 3 m}
    (hu : IsEulerStrongSolution u₀ hm T u) : IsEulerBoundedSolution u₀ hm T u := by
  have h0m : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3m : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h0m1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  have hm1m : (m : ℝ) - 1 ≤ m := by linarith
  refine
    { isReal := hu.isReal
      isDivFree := hu.isDivFree
      init_eq := hu.init_eq
      bounded := isCompact_Icc.exists_bound_of_continuousOn hu.continuousOn
      continuousOn_l2 := (inclusionVec h0m).continuous.comp_continuousOn hu.continuousOn
      integral_eq_l2 := fun t ht => ?_ }
  have hmap := congrArg (inclusionVec h0m1) (hu.integral_eq t ht)
  simp only [map_sub, inclusionVec_comp] at hmap
  rw [hmap]
  congr 1
  have hint : IntervalIntegrable (fun s => lerayConvHm m hm (u s) (u s)) volume 0 t :=
    (hu.continuousOn_conv.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  exact (ContinuousLinearMap.intervalIntegral_comp_comm
    ((inclusionVec h0m1).restrictScalars ℝ) hint).symm

/-- Genuine `C¹([0, T]; H^{m-1}(𝕋³)³)` regularity: `∂ₜ u(t) = -ℙ div(u(t) ⊗ u(t))` in `H^{m-1}`. -/
theorem IsEulerStrongSolution.hasDerivWithinAt_hm1 {m : ℕ} {u₀ : PeriodicSobolevVec 3 m}
    {hm : 3 ≤ m} {T : ℝ} (hT : 0 ≤ T) {u : ℝ → PeriodicSobolevVec 3 m}
    (hu : IsEulerStrongSolution u₀ hm T u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt
      (fun s => inclusionVec (by linarith [show (3 : ℝ) ≤ m by exact_mod_cast hm] :
        ((m : ℝ) - 1) ≤ m) (u s))
      (-lerayConvHm m hm (u t) (u t)) (Icc 0 T) t := by
  have hi := continuousOn_integral_hasDerivWithinAt_right hT hu.continuousOn_conv ht
  exact (hi.neg.const_add (inclusionVec (by linarith [show (3 : ℝ) ≤ m by exact_mod_cast hm] :
    ((m : ℝ) - 1) ≤ m) u₀)).congr_of_mem
    (fun s hs => by rw [hu.integral_eq s hs]; simp only [Pi.neg_apply, sub_eq_add_neg]) ht |>.congr_deriv (by simp)

/-- `C¹([0, T]; L²(𝕋³)³)` regularity of any strong `H^m` Euler solution. -/
theorem IsEulerStrongSolution.hasDerivWithinAt_l2 {m : ℕ} {u₀ : PeriodicSobolevVec 3 m}
    {hm : 3 ≤ m} {T : ℝ} (hT : 0 ≤ T) {u : ℝ → PeriodicSobolevVec 3 m}
    (hu : IsEulerStrongSolution u₀ hm T u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt
      (fun s => inclusionVec (Nat.cast_nonneg m) (u s))
      (-inclusionVec (by linarith [show (3 : ℝ) ≤ m by exact_mod_cast hm] :
          (0 : ℝ) ≤ (m : ℝ) - 1) (lerayConvHm m hm (u t) (u t))) (Icc 0 T) t := by
  have h3m : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h0m1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  have hL := ((inclusionVec h0m1).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t
    (hu.hasDerivWithinAt_hm1 hT ht)
  exact (hL.congr (fun s _ => by simp [inclusionVec_comp]) (by simp [inclusionVec_comp])).congr_deriv
    (by simp [map_neg])

/-- **Exact kinetic-energy conservation** for any strong `H^m` 3D Euler solution (`m ≥ 3`):
`‖u(t)‖_{L²}² = ‖u₀‖_{L²}²` for all `t ∈ [0, T]`. -/
theorem IsEulerStrongSolution.energy_eq {m : ℕ} {u₀ : PeriodicSobolevVec 3 m}
    {hm : 3 ≤ m} {T : ℝ} (hT : 0 ≤ T) {u : ℝ → PeriodicSobolevVec 3 m}
    (hu : IsEulerStrongSolution u₀ hm T u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖inclusionVec (Nat.cast_nonneg m) (u t)‖ ^ 2 =
      ‖inclusionVec (Nat.cast_nonneg m) u₀‖ ^ 2 := by
  have h0m : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3m : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h0m1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  let v : ℝ → PeriodicSobolevVec 3 0 := fun s => inclusionVec h0m (u s)
  let _inst : InnerProductSpace ℝ (PeriodicSobolevVec 3 0) := InnerProductSpace.rclikeToReal ℂ _
  have hd : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt (fun τ => ‖v τ‖ ^ 2) 0 (Icc 0 t) s :=
    fun s hs => by
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hvd := (hu.hasDerivWithinAt_l2 hT hsT).mono (Icc_subset_Icc_right ht.2)
      have hn := (hvd.inner ℝ hvd).congr_of_mem
        (fun τ _ => (@real_inner_self_eq_norm_sq (PeriodicSobolevVec 3 0) _ _ (v τ)).symm) hs
      refine hn.congr_deriv ?_
      change (⟪v s, -inclusionVec h0m1 (lerayConvHm m hm (u s) (u s))⟫_ℂ).re +
          (⟪-inclusionVec h0m1 (lerayConvHm m hm (u s) (u s)), v s⟫_ℂ).re = 0
      rw [← inner_conj_symm (v s), Complex.conj_re, inner_neg_left, Complex.neg_re]
      have hveq : v s = inclusionVec (by norm_num : (0 : ℝ) ≤ 3) (inclusionVec h3m (u s)) := by
        simp only [v, inclusionVec_comp]
      have hzero : (⟪inclusionVec h0m1 (lerayConvHm m hm (u s) (u s)), v s⟫_ℂ).re = 0 := by
        rw [hveq, re_inner_lerayConvHm_eq_convectiveTrilinDiv hm (u s) (u s)
          (isDivFree_inclusionVec h3m (hu.isDivFree s hsT))]
        have hself := convectiveTrilinDiv_self_eq_zero
          (isDivFree_inclusionVec h0m (hu.isDivFree s hsT))
          (isRealVec_inclusionVec h3m (hu.isReal s hsT))
        simpa only [inclusionVec_comp] using hself
      rw [hzero]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  have hv0 : v 0 = inclusionVec h0m u₀ := by simp only [v, hu.init_eq]
  rw [hv0] at hftc
  linarith

/-- Weak formulation (with boundary term at `T`) for any strong 3D Euler solution against
`C¹([0, T]; H³)` real-valued divergence-free test functions. -/
theorem IsEulerStrongSolution.weak_eq_boundary {m : ℕ} {u₀ : PeriodicSobolevVec 3 m}
    {hm : 3 ≤ m} {T : ℝ} (hT : 0 ≤ T) {u : ℝ → PeriodicSobolevVec 3 m}
    (hu : IsEulerStrongSolution u₀ hm T u)
    {φ φ' : ℝ → PeriodicSobolevVec 3 3}
    (hφ_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt φ (φ' t) (Icc 0 T) t)
    (hφ'_cont : ContinuousOn φ' (Icc 0 T))
    (hφ_div : ∀ t ∈ Icc 0 T, IsDivFree (φ t)) :
    let h0m : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    let h03 : (0 : ℝ) ≤ 3 := by norm_num
    (⟪inclusionVec h0m (u T), inclusionVec h03 (φ T)⟫_ℂ).re -
        (⟪inclusionVec h0m u₀, inclusionVec h03 (φ 0)⟫_ℂ).re -
        (∫ t in (0 : ℝ)..T, (⟪inclusionVec h0m (u t), inclusionVec h03 (φ' t)⟫_ℂ).re) +
        (∫ t in (0 : ℝ)..T,
          convectiveTrilinDiv (inclusionVec h0m (u t)) (inclusionVec h0m (u t)) (φ t)) = 0 := by
  intro h0m h03
  have h3m : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h0m1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  let v : ℝ → PeriodicSobolevVec 3 0 := fun t => inclusionVec h0m (u t)
  let ψ : ℝ → PeriodicSobolevVec 3 0 := fun t => inclusionVec h03 (φ t)
  let ψ' : ℝ → PeriodicSobolevVec 3 0 := fun t => inclusionVec h03 (φ' t)
  let _inst : InnerProductSpace ℝ (PeriodicSobolevVec 3 0) := InnerProductSpace.rclikeToReal ℂ _
  have hd : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun s => (⟪v s, ψ s⟫_ℂ).re)
        ((⟪v t, ψ' t⟫_ℂ).re - convectiveTrilinDiv (v t) (v t) (φ t)) (Icc 0 T) t := fun t ht => by
    have hv_d := hu.hasDerivWithinAt_l2 hT ht
    have hψ_d := ((inclusionVec h03).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hφ_deriv t ht)
    refine (hv_d.inner ℝ hψ_d).congr_deriv ?_
    change (⟪v t, ψ' t⟫_ℂ).re +
        (⟪-inclusionVec h0m1 (lerayConvHm m hm (u t) (u t)), ψ t⟫_ℂ).re = _
    rw [inner_neg_left, Complex.neg_re,
        re_inner_lerayConvHm_eq_convectiveTrilinDiv hm (u t) (u t) (hφ_div t ht)]
    ring
  have hv_cont : ContinuousOn v (Icc 0 T) :=
    (inclusionVec h0m).continuous.comp_continuousOn hu.continuousOn
  have hψ_cont : ContinuousOn ψ (Icc 0 T) :=
    (inclusionVec h03).continuous.comp_continuousOn fun t ht => (hφ_deriv t ht).continuousWithinAt
  have hψ'_cont : ContinuousOn ψ' (Icc 0 T) :=
    (inclusionVec h03).continuous.comp_continuousOn hφ'_cont
  have hc1 : ContinuousOn (fun t => (⟪v t, ψ' t⟫_ℂ).re) (Icc 0 T) :=
    Complex.continuous_re.comp_continuousOn (hv_cont.inner hψ'_cont)
  have hc2 : ContinuousOn (fun t => convectiveTrilinDiv (v t) (v t) (φ t)) (Icc 0 T) :=
    (Complex.continuous_re.comp_continuousOn
      (((inclusionVec h0m1).continuous.comp_continuousOn hu.continuousOn_conv).inner hψ_cont)).congr
      fun t ht => (re_inner_lerayConvHm_eq_convectiveTrilinDiv hm (u t) (u t) (hφ_div t ht)).symm
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    ((hc1.sub hc2).intervalIntegrable_of_Icc hT)
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc hT)
    (hc2.intervalIntegrable_of_Icc hT)] at hftc
  have hv0 : v 0 = inclusionVec h0m u₀ := by simp only [v, hu.init_eq]
  rw [hv0] at hftc
  linarith

/-- **Uniqueness of strong `H^m` 3D Euler solutions** on `[0, T]`. -/
theorem IsEulerStrongSolution.unique {m : ℕ} {u₀ : PeriodicSobolevVec 3 m} {hm : 3 ≤ m}
    {T : ℝ} (hT : 0 ≤ T) {u₁ u₂ : ℝ → PeriodicSobolevVec 3 m}
    (hu₁ : IsEulerStrongSolution u₀ hm T u₁)
    (hu₂ : IsEulerStrongSolution u₀ hm T u₂) :
    ∀ t ∈ Icc 0 T, u₁ t = u₂ t :=
  euler_bounded_unique hT (hu₁.toBounded hT) (hu₂.toBounded hT)

/-- Time-shift of a bounded Euler solution starting at `t₀ ∈ [0, T]`. -/
private theorem IsEulerBoundedSolution.shift {m : ℕ} {u₀ : PeriodicSobolevVec 3 m}
    {hm : 3 ≤ m} {T t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T)
    {u : ℝ → PeriodicSobolevVec 3 m} (hu : IsEulerBoundedSolution u₀ hm T u) :
    IsEulerBoundedSolution (u t₀) hm (T - t₀) (fun s => u (t₀ + s)) := by
  have h0m : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3m : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h0m1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  obtain ⟨M, hM⟩ := hu.bounded
  have hB_cont := continuousOn_lerayConvHm_l2_of_bounded hm hM hu.continuousOn_l2
  refine
    { isReal := fun s hs => hu.isReal (t₀ + s) ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩
      isDivFree := fun s hs => hu.isDivFree (t₀ + s) ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩
      init_eq := by simp
      bounded := ⟨M, fun s hs => hM (t₀ + s) ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩⟩
      continuousOn_l2 := hu.continuousOn_l2.comp (continuousOn_const.add continuousOn_id)
        fun s hs => ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩
      integral_eq_l2 := fun s hs => by
        have h1 := hu.integral_eq_l2 (t₀ + s) ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩
        have h2 := hu.integral_eq_l2 t₀ ht₀
        have hI1 : IntervalIntegrable
            (fun τ => inclusionVec h0m1 (lerayConvHm m hm (u τ) (u τ))) volume 0 t₀ :=
          (hB_cont.mono (Icc_subset_Icc_right ht₀.2)).intervalIntegrable_of_Icc ht₀.1
        have hI2 : IntervalIntegrable
            (fun τ => inclusionVec h0m1 (lerayConvHm m hm (u τ) (u τ))) volume t₀ (t₀ + s) :=
          (hB_cont.mono (Icc_subset_Icc ht₀.1 (by linarith [hs.2]))).intervalIntegrable_of_Icc
            (by linarith [hs.1])
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
        have hshift := intervalIntegral.integral_comp_add_left
          (fun τ => inclusionVec h0m1 (lerayConvHm m hm (u τ) (u τ))) t₀ (a := 0) (b := s)
        simp only [add_zero] at hshift
        rw [hshift, h1, h2, ← hsplit]; abel }

/-- Time-reversal of a bounded Euler solution: `s ↦ -u (t₀ - s)` solves 3D Euler on `[0, t₀]`! -/
private theorem IsEulerBoundedSolution.reverse {m : ℕ} {u₀ : PeriodicSobolevVec 3 m}
    {hm : 3 ≤ m} {T t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T)
    {u : ℝ → PeriodicSobolevVec 3 m} (hu : IsEulerBoundedSolution u₀ hm T u) :
    IsEulerBoundedSolution (-u t₀) hm t₀ (fun s => -u (t₀ - s)) := by
  have h0m : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3m : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h0m1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  obtain ⟨M, hM⟩ := hu.bounded
  have hB_cont := continuousOn_lerayConvHm_l2_of_bounded hm hM hu.continuousOn_l2
  refine
    { isReal := fun s hs => isRealVec_neg
        (hu.isReal (t₀ - s) ⟨by linarith [hs.2], by linarith [ht₀.2, hs.1]⟩)
      isDivFree := fun s hs => isDivFree_neg
        (hu.isDivFree (t₀ - s) ⟨by linarith [hs.2], by linarith [ht₀.2, hs.1]⟩)
      init_eq := by simp
      bounded := ⟨M, fun s hs => by
        rw [norm_neg]; exact hM (t₀ - s) ⟨by linarith [hs.2], by linarith [ht₀.2, hs.1]⟩⟩
      continuousOn_l2 := ((hu.continuousOn_l2.comp
        (((continuous_const (y := t₀)).sub (continuous_id (X := ℝ))).continuousOn)
        fun s hs => by
          dsimp only [Pi.sub_apply, id_eq]
          exact ⟨by linarith [hs.2], by linarith [ht₀.2, hs.1]⟩).neg).congr fun s _ => by
          simp only [Function.comp_apply, Pi.neg_apply, Pi.sub_apply, id_eq, map_neg]
      integral_eq_l2 := fun s hs => by
        have h1 := hu.integral_eq_l2 (t₀ - s) ⟨by linarith [hs.2], by linarith [ht₀.2, hs.1]⟩
        have h2 := hu.integral_eq_l2 t₀ ht₀
        have hI1 : IntervalIntegrable
            (fun τ => inclusionVec h0m1 (lerayConvHm m hm (u τ) (u τ))) volume 0 (t₀ - s) :=
          (hB_cont.mono (Icc_subset_Icc_right (by linarith [ht₀.2, hs.1]))).intervalIntegrable_of_Icc
            (by linarith [hs.2])
        have hI2 : IntervalIntegrable
            (fun τ => inclusionVec h0m1 (lerayConvHm m hm (u τ) (u τ))) volume (t₀ - s) t₀ :=
          (hB_cont.mono (Icc_subset_Icc (by linarith [hs.2]) ht₀.2)).intervalIntegrable_of_Icc
            (by linarith [hs.1])
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
        have hrev : ∫ τ in (0 : ℝ)..s,
              inclusionVec h0m1 (lerayConvHm m hm (-u (t₀ - τ)) (-u (t₀ - τ))) =
            ∫ τ in (t₀ - s)..t₀, inclusionVec h0m1 (lerayConvHm m hm (u τ) (u τ)) := by
          have heq : ∀ τ, lerayConvHm m hm (-u (t₀ - τ)) (-u (t₀ - τ)) =
              lerayConvHm m hm (u (t₀ - τ)) (u (t₀ - τ)) := fun τ => by
            simp [map_neg]
          simp_rw [heq]
          simpa [sub_zero] using intervalIntegral.integral_comp_sub_left
            (fun τ => inclusionVec h0m1 (lerayConvHm m hm (u τ) (u τ))) t₀ (a := 0) (b := s)
        rw [map_neg, map_neg, hrev, h1, h2, ← hsplit]; abel }

/-- In `PeriodicSobolevVec 3 m`, uniform boundedness in `H^m`, `L²` continuity at `t₀`, and
`limsup ‖w t‖² ≤ ‖w t₀‖²` imply strong `H^m` norm continuity at `t₀`. -/
private theorem continuousWithinAt_hm_of_l2_and_norm_le {m : ℕ}
    {S : Set ℝ} {t₀ : ℝ} (_ht₀ : t₀ ∈ S) {w : ℝ → PeriodicSobolevVec 3 m}
    {R : ℝ} (hbd : ∀ t ∈ S, ‖w t‖ ≤ R)
    (hl2 : ContinuousWithinAt (fun t => inclusionVec (Nat.cast_nonneg m) (w t)) S t₀)
    (hlim_norm : ∀ ε > 0, ∀ᶠ t in 𝓝[S] t₀, ‖w t‖ ^ 2 ≤ ‖w t₀‖ ^ 2 + ε) :
    ContinuousWithinAt w S t₀ := by
  have h0m : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hinner_lim : Tendsto (fun t => (⟪w t, w t₀⟫_ℂ).re) (𝓝[S] t₀) (𝓝 (‖w t₀‖ ^ 2)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hR_pos : 0 < max R 0 + ‖w t₀‖ + 1 := by positivity
    have hcut_lim : Tendsto (fun N => ‖w t₀ - freqCutoffVec (m : ℝ) m N (w t₀)‖) atTop (𝓝 0) := by
      simpa [sub_self, norm_zero] using
        ((tendsto_const_nhds (x := w t₀)).sub (tendsto_freqCutoffVec (w t₀))).norm
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hcut_lim (ε / (4 * (max R 0 + ‖w t₀‖ + 1)))
      (by positivity)
    let p : PeriodicSobolevVec 3 m := freqCutoffVec (m : ℝ) m M (w t₀)
    have htail : ‖w t₀ - p‖ < ε / (4 * (max R 0 + ‖w t₀‖ + 1)) := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hM M le_rfl
    have hre_inner_self : (⟪w t₀, w t₀⟫_ℂ).re = ‖w t₀‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
    have hfin_lim : Tendsto (fun t => (⟪w t, p⟫_ℂ).re) (𝓝[S] t₀) (𝓝 ((⟪w t₀, p⟫_ℂ).re)) := by
      have hfin_eq : ∀ u : PeriodicSobolevVec 3 m,
          ⟪u, p⟫_ℂ = ∑ i : Fin 3, ∑ k ∈ freqCube 3 M,
            Complex.ofReal ((1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ)) * conj ((u i).coeff k) * (p i).coeff k := fun u => by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [PeriodicSobolev.inner_eq_tsum]
        refine tsum_eq_sum fun k hk => ?_
        simp only [p, coeff_freqCutoffVec, ite_eq_right hk, mul_zero]
      have hterm : Tendsto (fun t => ∑ i : Fin 3, ∑ k ∈ freqCube 3 M,
            Complex.ofReal ((1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ)) * conj ((w t i).coeff k) * (p i).coeff k)
          (𝓝[S] t₀)
          (𝓝 (∑ i : Fin 3, ∑ k ∈ freqCube 3 M,
            Complex.ofReal ((1 + ‖torusFreq k‖ ^ 2) ^ (m : ℝ)) * conj ((w t₀ i).coeff k) * (p i).coeff k)) :=
        tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ => by
          have hc : Tendsto (fun t => (w t i).coeff k) (𝓝[S] t₀) (𝓝 ((w t₀ i).coeff k)) := by
            have := (continuous_coeff_l2 i k).continuousAt.tendsto.comp hl2.tendsto
            simpa only [Function.comp_def, coeff_inclusionVec] using this
          exact (tendsto_const_nhds.mul (continuous_star.continuousAt.tendsto.comp hc)).mul
            tendsto_const_nhds
      simpa only [Function.comp_def, ← hfin_eq] using
        Complex.continuous_re.continuousAt.tendsto.comp hterm
    have hnear := Metric.tendsto_nhds.mp hfin_lim (ε / 2) (half_pos hε)
    filter_upwards [hnear, self_mem_nhdsWithin] with t ht htS
    rw [Real.dist_eq] at ht ⊢
    have htail1 : |(⟪w t, w t₀ - p⟫_ℂ).re| < ε / 4 := by
      calc |(⟪w t, w t₀ - p⟫_ℂ).re|
          ≤ ‖⟪w t, w t₀ - p⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖w t‖ * ‖w t₀ - p‖ := norm_inner_le_norm _ _
        _ ≤ (max R 0 + ‖w t₀‖ + 1) * ‖w t₀ - p‖ :=
            mul_le_mul_of_nonneg_right (by linarith [(hbd t htS).trans (le_max_left R 0), norm_nonneg (w t₀)])
              (norm_nonneg _)
        _ < (max R 0 + ‖w t₀‖ + 1) * (ε / (4 * (max R 0 + ‖w t₀‖ + 1))) :=
            mul_lt_mul_of_pos_left htail hR_pos
        _ = ε / 4 := by field_simp [hR_pos.ne']
    have htail2 : |(⟪w t₀, w t₀ - p⟫_ℂ).re| < ε / 4 := by
      calc |(⟪w t₀, w t₀ - p⟫_ℂ).re|
          ≤ ‖⟪w t₀, w t₀ - p⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖w t₀‖ * ‖w t₀ - p‖ := norm_inner_le_norm _ _
        _ ≤ (max R 0 + ‖w t₀‖ + 1) * ‖w t₀ - p‖ :=
            mul_le_mul_of_nonneg_right (by linarith [le_max_right R 0]) (norm_nonneg _)
        _ < (max R 0 + ‖w t₀‖ + 1) * (ε / (4 * (max R 0 + ‖w t₀‖ + 1))) :=
            mul_lt_mul_of_pos_left htail hR_pos
        _ = ε / 4 := by field_simp [hR_pos.ne']
    have hdecomp : (⟪w t, w t₀⟫_ℂ).re - ‖w t₀‖ ^ 2 =
        ((⟪w t, p⟫_ℂ).re - (⟪w t₀, p⟫_ℂ).re) +
          (⟪w t, w t₀ - p⟫_ℂ).re - (⟪w t₀, w t₀ - p⟫_ℂ).re := by
      rw [← hre_inner_self, inner_sub_right, Complex.sub_re, inner_sub_right, Complex.sub_re]
      ring
    rw [hdecomp]
    have htri := (abs_sub (((⟪w t, p⟫_ℂ).re - (⟪w t₀, p⟫_ℂ).re) + (⟪w t, w t₀ - p⟫_ℂ).re)
      (⟪w t₀, w t₀ - p⟫_ℂ).re).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have h1 := Metric.tendsto_nhds.mp hinner_lim (ε ^ 2 / 4) (by positivity)
  have h2 := hlim_norm (ε ^ 2 / 4) (by positivity)
  filter_upwards [h1, h2] with t ht1 ht2
  rw [Real.dist_eq] at ht1
  rw [dist_eq_norm]
  have hexp : ‖w t - w t₀‖ ^ 2 = ‖w t‖ ^ 2 - 2 * (⟪w t, w t₀⟫_ℂ).re + ‖w t₀‖ ^ 2 := by
    let _inst : InnerProductSpace ℝ (PeriodicSobolevVec 3 m) := InnerProductSpace.rclikeToReal ℂ _
    rw [← @real_inner_self_eq_norm_sq (PeriodicSobolevVec 3 m) _ _ (w t - w t₀),
        inner_sub_left, inner_sub_right, inner_sub_right]
    change (⟪w t, w t⟫_ℂ).re - (⟪w t, w t₀⟫_ℂ).re -
        ((⟪w t₀, w t⟫_ℂ).re - (⟪w t₀, w t₀⟫_ℂ).re) = _
    rw [← inner_conj_symm (w t₀) (w t), Complex.conj_re,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]; ring
  have hsq_lt : ‖w t - w t₀‖ ^ 2 < ε ^ 2 := by linarith [abs_lt.mp ht1]
  nlinarith [norm_nonneg (w t - w t₀)]

/-- **Unconditional local existence of strong `H^m` 3D Euler solutions** (`m ≥ 3`) on
`[0, strongLifespan m ‖u₀‖]`, together with the `H^m` Grönwall estimate controlled by
`∫₀ᵗ ‖∇ u(s)‖_{L^∞} ds`. Full strong continuity `u ∈ C([0, T₀]; H^m)` is proved via
right-continuity from the Grönwall bound, time-shifting, and time-reversibility of 3D Euler. -/
theorem exists_euler_strong_solution_with_gronwall {m : ℕ} (hm : 3 ≤ m)
    {u₀ : PeriodicSobolevVec 3 m} (hu₀_real : IsRealVec u₀) (hu₀_div : IsDivFree u₀) :
    let T₀ : ℝ := strongLifespan m ‖u₀‖
    let hm5 : (5 : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : 5 < 2 * m)
    ∃ u : ℝ → PeriodicSobolevVec 3 m,
      IsEulerStrongSolution u₀ hm T₀ u ∧
      ∀ t ∈ Icc (0 : ℝ) T₀,
        ‖u t‖ ^ 2 ≤ ‖u₀‖ ^ 2 *
          Real.exp (2 * commutatorConst m * ∫ s in (0 : ℝ)..t, gradInfNorm hm5 (u s)) := by
  intro T₀ hm5
  have h0m : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3m : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h0m1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  have hm1m : (m : ℝ) - 1 ≤ m := by linarith
  have hT₀_pos : 0 < T₀ := strongLifespan_pos m ‖u₀‖
  obtain ⟨w, hw, hw_gr⟩ := exists_euler_bounded_solution_with_gronwall hm hu₀_real hu₀_div
  obtain ⟨M, hM⟩ := hw.bounded
  -- Helper: any bounded solution is right-continuous in `H^m` at `0`
  have hright_zero : ∀ {v₀ : PeriodicSobolevVec 3 m} (_hr : IsRealVec v₀) (_hd : IsDivFree v₀)
      {T : ℝ} (hT : 0 < T) {v : ℝ → PeriodicSobolevVec 3 m}
      (hv : IsEulerBoundedSolution v₀ hm T v),
      ContinuousWithinAt v (Icc 0 T) 0 := fun {v₀} hr hd {T} hT {v} hv => by
    obtain ⟨Mv, hMv⟩ := hv.bounded
    let Tv : ℝ := min T (strongLifespan m ‖v₀‖)
    have hTv_pos : 0 < Tv := lt_min hT (strongLifespan_pos m ‖v₀‖)
    obtain ⟨z, hz, hz_gr⟩ := exists_euler_bounded_solution_with_gronwall hm hr hd
    have heq : ∀ s ∈ Icc (0 : ℝ) Tv, v s = z s :=
      euler_bounded_unique hTv_pos.le
        ⟨fun s hs => hv.isReal s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩,
         fun s hs => hv.isDivFree s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩,
         hv.init_eq,
         ⟨Mv, fun s hs => hMv s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩⟩,
         hv.continuousOn_l2.mono (Icc_subset_Icc_right (min_le_left _ _)),
         fun s hs => hv.integral_eq_l2 s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩⟩
        ⟨fun s hs => hz.isReal s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩,
         fun s hs => hz.isDivFree s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩,
         hz.init_eq,
         by obtain ⟨Mz, hMz⟩ := hz.bounded
            exact ⟨Mz, fun s hs => hMz s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩⟩,
         hz.continuousOn_l2.mono (Icc_subset_Icc_right (min_le_right _ _)),
         fun s hs => hz.integral_eq_l2 s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩⟩
    have hg_cont : ContinuousOn (fun s => gradInfNorm hm5 (z s)) (Icc 0 (strongLifespan m ‖v₀‖)) := by
      obtain ⟨Mz, hMz⟩ := hz.bounded
      exact continuousOn_gradInfNorm_of_bounded hm hMz hz.continuousOn_l2
    have hprim_cont : ContinuousOn (fun s =>
        ‖v₀‖ ^ 2 * Real.exp (2 * commutatorConst m * ∫ τ in (0 : ℝ)..s, gradInfNorm hm5 (z τ)))
        (Icc 0 Tv) := by
      have hp := intervalIntegral.continuousOn_primitive_interval (μ := volume)
        (a := 0) (b := Tv)
        (by rw [uIcc_of_le hTv_pos.le]
            exact (hg_cont.mono (Icc_subset_Icc_right (min_le_right _ _))).integrableOn_Icc)
      have hp' : ContinuousOn (fun s => ∫ τ in (0 : ℝ)..s, gradInfNorm hm5 (z τ)) (Icc 0 Tv) := by
        simpa [uIcc_of_le hTv_pos.le] using hp
      exact continuousOn_const.mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hp'))
    have hlim_norm : ∀ ε > 0, ∀ᶠ s in 𝓝[Icc 0 Tv] (0 : ℝ), ‖v s‖ ^ 2 ≤ ‖v 0‖ ^ 2 + ε :=
      fun ε hε => by
        have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) Tv := ⟨le_rfl, hTv_pos.le⟩
        have hc := Metric.tendsto_nhds.mp (hprim_cont 0 h0mem).tendsto ε hε
        filter_upwards [hc, self_mem_nhdsWithin] with s hs hsTv
        have h0val : ‖v₀‖ ^ 2 * Real.exp
            (2 * commutatorConst m * ∫ τ in (0 : ℝ)..0, gradInfNorm hm5 (z τ)) = ‖v₀‖ ^ 2 := by
          simp
        rw [Real.dist_eq, h0val] at hs
        rw [heq s hsTv, hv.init_eq]
        exact (hz_gr s ⟨hsTv.1, hsTv.2.trans (min_le_right _ _)⟩).trans (by linarith [(abs_lt.mp hs).2])
    have hc_Tv : ContinuousWithinAt v (Icc 0 Tv) 0 :=
      continuousWithinAt_hm_of_l2_and_norm_le (S := Icc 0 Tv) (t₀ := (0 : ℝ)) ⟨le_rfl, hTv_pos.le⟩
        (fun s hs => hMv s ⟨hs.1, hs.2.trans (min_le_left T (strongLifespan m ‖v₀‖))⟩)
        ((hv.continuousOn_l2 0 ⟨le_rfl, hT.le⟩).mono
          (Icc_subset_Icc_right (min_le_left T (strongLifespan m ‖v₀‖))))
        hlim_norm
    refine hc_Tv.mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Iio Tv, Iio_mem_nhds hTv_pos, fun s hs => ⟨hs.2.1, hs.1.le⟩⟩
  -- Strong `H^m` continuity at every `t₀ ∈ Icc 0 T₀` (combine right and left continuity!)
  have hw_cont : ContinuousOn w (Icc 0 T₀) := fun t₀ ht₀ => by
    have hR : ContinuousWithinAt w (Ici t₀ ∩ Icc 0 T₀) t₀ := by
      by_cases hlt : t₀ < T₀
      · have hsh := hright_zero (hw.isReal t₀ ht₀) (hw.isDivFree t₀ ht₀)
          (sub_pos.mpr hlt) (hw.shift ht₀)
        have hcomp := hsh.comp_of_eq (f := fun t : ℝ => t - t₀)
          (((continuous_id (X := ℝ)).sub (continuous_const (y := t₀))).continuousWithinAt
            (s := Ici t₀ ∩ Icc 0 T₀))
          (fun t (ht : t ∈ Ici t₀ ∩ Icc 0 T₀) => ⟨sub_nonneg.mpr ht.1, by linarith [ht.2.2]⟩)
          (sub_self t₀)
        simpa only [Function.comp_def, add_sub_cancel] using hcomp
      · have heq_set : Ici t₀ ∩ Icc 0 T₀ = {t₀} := by
          ext t; constructor
          · rintro ⟨h1, _, h3⟩; exact le_antisymm (by linarith) h1
          · rintro rfl; exact ⟨le_rfl, ht₀⟩
        rw [heq_set]; exact continuousWithinAt_singleton
    have hL : ContinuousWithinAt w (Iic t₀ ∩ Icc 0 T₀) t₀ := by
      by_cases hgt : 0 < t₀
      · have hrv := hright_zero (isRealVec_neg (hw.isReal t₀ ht₀))
          (isDivFree_neg (hw.isDivFree t₀ ht₀)) hgt (hw.reverse ht₀)
        have hcomp := hrv.neg.comp_of_eq (f := fun t : ℝ => t₀ - t)
          (((continuous_const (y := t₀)).sub (continuous_id (X := ℝ))).continuousWithinAt
            (s := Iic t₀ ∩ Icc 0 T₀))
          (fun t (ht : t ∈ Iic t₀ ∩ Icc 0 T₀) => ⟨sub_nonneg.mpr ht.1, by linarith [ht.2.1]⟩)
          (sub_self t₀)
        simpa only [Function.comp_def, Pi.neg_apply, sub_sub_cancel, neg_neg] using hcomp
      · have heq_set : Iic t₀ ∩ Icc 0 T₀ = {t₀} := by
          ext t; constructor
          · rintro ⟨h1, h2, _⟩; exact le_antisymm h1 (by linarith)
          · rintro rfl; exact ⟨le_rfl, ht₀⟩
        rw [heq_set]; exact continuousWithinAt_singleton
    have hunion : (Ici t₀ ∩ Icc 0 T₀) ∪ (Iic t₀ ∩ Icc 0 T₀) = Icc 0 T₀ := by
      rw [← union_inter_distrib_right, Ici_union_Iic, univ_inter]
    rw [← hunion]
    exact hR.union hL
  -- Lift the `L²` Bochner-integral equation to `H^{m-1}`
  have hw_int : ∀ t ∈ Icc (0 : ℝ) T₀,
      inclusionVec hm1m (w t) =
        inclusionVec hm1m u₀ - ∫ s in (0 : ℝ)..t, lerayConvHm m hm (w s) (w s) := fun t ht => by
    have hB_cont : ContinuousOn (fun s => lerayConvHm m hm (w s) (w s)) (Icc 0 T₀) :=
      ((lerayConvHm m hm).continuous.comp_continuousOn hw_cont).clm_apply hw_cont
    have hint : IntervalIntegrable (fun s => lerayConvHm m hm (w s) (w s)) volume 0 t :=
      (hB_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hcomm : inclusionVec h0m1 (∫ s in (0 : ℝ)..t, lerayConvHm m hm (w s) (w s)) =
        ∫ s in (0 : ℝ)..t, inclusionVec h0m1 (lerayConvHm m hm (w s) (w s)) :=
      (ContinuousLinearMap.intervalIntegral_comp_comm
        ((inclusionVec h0m1).restrictScalars ℝ) hint).symm
    have hl2_eq : inclusionVec h0m1 (inclusionVec hm1m (w t)) =
        inclusionVec h0m1 (inclusionVec hm1m u₀ -
          ∫ s in (0 : ℝ)..t, lerayConvHm m hm (w s) (w s)) := by
      rw [map_sub, hcomm]; simpa only [inclusionVec_comp] using hw.integral_eq_l2 t ht
    apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
    have hk := congrArg (fun x : PeriodicSobolevVec 3 0 => (x i).coeff k) hl2_eq
    simpa only [coeff_inclusionVec] using hk
  exact ⟨w, ⟨hw.isReal, hw.isDivFree, hw.init_eq, hw_cont, hw_int⟩, hw_gr⟩

/-- **Unconditional local strong well-posedness for 3D periodic incompressible Euler** in
`H^m(𝕋³)³` (`m ≥ 3`) with explicit lifespan `strongLifespan m ‖u₀‖`. -/
theorem exists_euler_strong_solution {m : ℕ} (hm : 3 ≤ m)
    {u₀ : PeriodicSobolevVec 3 m} (hu₀_real : IsRealVec u₀) (hu₀_div : IsDivFree u₀) :
    ∃ u : ℝ → PeriodicSobolevVec 3 m,
      IsEulerStrongSolution u₀ hm (strongLifespan m ‖u₀‖) u :=
  let ⟨u, hu, _⟩ := exists_euler_strong_solution_with_gronwall hm hu₀_real hu₀_div
  ⟨u, hu⟩

/-! ## Shifting, Gluing, Global `H^m` Grönwall, Continuation, and Maximal Strong Solution -/

/-- Time-shift of a strong 3D Euler solution starting at `t₀ ∈ [0, T]`. -/
theorem IsEulerStrongSolution.shift {m : ℕ} {u₀ : PeriodicSobolevVec 3 m}
    {hm : 3 ≤ m} {T t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T)
    {u : ℝ → PeriodicSobolevVec 3 m} (hu : IsEulerStrongSolution u₀ hm T u) :
    IsEulerStrongSolution (u t₀) hm (T - t₀) (fun s => u (t₀ + s)) := by
  have hm1m : (m : ℝ) - 1 ≤ m := by linarith
  refine
    { isReal := fun s hs => hu.isReal (t₀ + s) ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩
      isDivFree := fun s hs => hu.isDivFree (t₀ + s) ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩
      init_eq := by simp
      continuousOn := hu.continuousOn.comp (continuousOn_const.add continuousOn_id)
        fun s hs => ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩
      integral_eq := fun s hs => by
        have h1 := hu.integral_eq (t₀ + s) ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩
        have h2 := hu.integral_eq t₀ ht₀
        have hI1 : IntervalIntegrable (fun τ => lerayConvHm m hm (u τ) (u τ)) volume 0 t₀ :=
          (hu.continuousOn_conv.mono (Icc_subset_Icc_right ht₀.2)).intervalIntegrable_of_Icc ht₀.1
        have hI2 : IntervalIntegrable (fun τ => lerayConvHm m hm (u τ) (u τ)) volume t₀ (t₀ + s) :=
          (hu.continuousOn_conv.mono (Icc_subset_Icc ht₀.1 (by linarith [hs.2]))).intervalIntegrable_of_Icc
            (by linarith [hs.1])
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
        have hshift := intervalIntegral.integral_comp_add_left
          (fun τ => lerayConvHm m hm (u τ) (u τ)) t₀ (a := 0) (b := s)
        simp only [add_zero] at hshift
        rw [hshift, h1, h2, ← hsplit]; abel }

/-- Concatenation (gluing) of two strong 3D Euler solutions on `[0, T₁]` and `[0, T₂]`. -/
theorem IsEulerStrongSolution.glue {m : ℕ} {u₀ : PeriodicSobolevVec 3 m}
    {hm : 3 ≤ m} {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    {u v : ℝ → PeriodicSobolevVec 3 m}
    (hu : IsEulerStrongSolution u₀ hm T₁ u)
    (hv : IsEulerStrongSolution (u T₁) hm T₂ v) :
    IsEulerStrongSolution u₀ hm (T₁ + T₂) (fun t => if t ≤ T₁ then u t else v (t - T₁)) := by
  let w : ℝ → PeriodicSobolevVec 3 m := fun t => if t ≤ T₁ then u t else v (t - T₁)
  have hw_u : ∀ t ∈ Icc (0 : ℝ) T₁, w t = u t := fun t ht => ite_eq_left ht.2
  have hw_v : ∀ t ∈ Icc T₁ (T₁ + T₂), w t = v (t - T₁) := fun t ht => by
    dsimp only [w]
    split_ifs with hle
    · have : t = T₁ := le_antisymm hle ht.1
      subst this; rw [sub_self, hv.init_eq]
    · rfl
  have hw_cont : ContinuousOn w (Icc 0 (T₁ + T₂)) := by
    have hunion : Icc (0 : ℝ) T₁ ∪ Icc T₁ (T₁ + T₂) = Icc 0 (T₁ + T₂) :=
      Icc_union_Icc_eq_Icc hT₁ (by linarith)
    rw [← hunion]
    have h1 : ContinuousOn w (Icc 0 T₁) := hu.continuousOn.congr hw_u
    have h2 : ContinuousOn w (Icc T₁ (T₁ + T₂)) :=
      (hv.continuousOn.comp (((continuous_id (X := ℝ)).sub (continuous_const (y := T₁))).continuousOn)
        fun t ht => by
          dsimp only [Pi.sub_apply, id_eq]
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr hw_v
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  refine
    { isReal := fun t ht => by
        change IsRealVec (w t)
        by_cases hle : t ≤ T₁
        · rw [hw_u t ⟨ht.1, hle⟩]; exact hu.isReal t ⟨ht.1, hle⟩
        · rw [hw_v t ⟨(not_le.mp hle).le, ht.2⟩]
          exact hv.isReal (t - T₁) ⟨by linarith, by linarith [ht.2]⟩
      isDivFree := fun t ht => by
        change IsDivFree (w t)
        by_cases hle : t ≤ T₁
        · rw [hw_u t ⟨ht.1, hle⟩]; exact hu.isDivFree t ⟨ht.1, hle⟩
        · rw [hw_v t ⟨(not_le.mp hle).le, ht.2⟩]
          exact hv.isDivFree (t - T₁) ⟨by linarith, by linarith [ht.2]⟩
      init_eq := by change w 0 = u₀; rw [hw_u 0 ⟨le_rfl, hT₁⟩, hu.init_eq]
      continuousOn := hw_cont
      integral_eq := fun t ht => by
        change inclusionVec _ (w t) = inclusionVec _ u₀ - ∫ s in (0 : ℝ)..t, lerayConvHm m hm (w s) (w s)
        by_cases hle : t ≤ T₁
        · rw [hw_u t ⟨ht.1, hle⟩, hu.integral_eq t ⟨ht.1, hle⟩]
          congr 1
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le ht.1] at hs
          rw [hw_u s ⟨hs.1, hs.2.trans hle⟩]
        · have hge : T₁ ≤ t := (not_le.mp hle).le
          have hB_cont : ContinuousOn (fun s => lerayConvHm m hm (w s) (w s)) (Icc 0 (T₁ + T₂)) :=
            ((lerayConvHm m hm).continuous.comp_continuousOn hw_cont).clm_apply hw_cont
          have hsplit := intervalIntegral.integral_add_adjacent_intervals
            ((hB_cont.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (μ := volume) hT₁)
            ((hB_cont.mono (Icc_subset_Icc hT₁ ht.2)).intervalIntegrable_of_Icc (μ := volume) hge)
          have hI1 : ∫ s in (0 : ℝ)..T₁, lerayConvHm m hm (w s) (w s) =
              ∫ s in (0 : ℝ)..T₁, lerayConvHm m hm (u s) (u s) :=
            intervalIntegral.integral_congr fun s hs => by
              rw [uIcc_of_le hT₁] at hs; rw [hw_u s hs]
          have hI2 : ∫ s in T₁..t, lerayConvHm m hm (w s) (w s) =
              ∫ s in (0 : ℝ)..(t - T₁), lerayConvHm m hm (v s) (v s) := by
            have h1 : ∫ s in T₁..t, lerayConvHm m hm (w s) (w s) =
                ∫ s in T₁..t, lerayConvHm m hm (v (s - T₁)) (v (s - T₁)) :=
              intervalIntegral.integral_congr fun s hs => by
                rw [uIcc_of_le hge] at hs; rw [hw_v s ⟨hs.1, hs.2.trans ht.2⟩]
            rw [h1]
            simpa [sub_self] using intervalIntegral.integral_comp_sub_right
              (fun s => lerayConvHm m hm (v s) (v s)) T₁ (a := T₁) (b := t)
          rw [← hsplit, hI1, hI2, hw_v t ⟨hge, ht.2⟩,
              hv.integral_eq (t - T₁) ⟨by linarith, by linarith [ht.2]⟩,
              hu.integral_eq T₁ ⟨hT₁, le_rfl⟩]
          abel }

/-- **Global `H^m` Grönwall inequality for every strong 3D Euler solution** on `[0, T]` (`m ≥ 3`). -/
theorem IsEulerStrongSolution.hm_gronwall {m : ℕ} {u₀ : PeriodicSobolevVec 3 m}
    {hm : 3 ≤ m} {T : ℝ} (_hT : 0 ≤ T) {u : ℝ → PeriodicSobolevVec 3 m}
    (hu : IsEulerStrongSolution u₀ hm T u) :
    let hm5 : (5 : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : 5 < 2 * m)
    ∀ t ∈ Icc (0 : ℝ) T,
      ‖u t‖ ^ 2 ≤ ‖u₀‖ ^ 2 *
        Real.exp (2 * commutatorConst m * ∫ s in (0 : ℝ)..t, gradInfNorm hm5 (u s)) := by
  intro hm5
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.continuousOn
  let M' := max M 0
  let δ := strongLifespan m M'
  have hδ_pos : 0 < δ := strongLifespan_pos m M'
  have hstep : ∀ (a b : ℝ), a ∈ Icc (0 : ℝ) T → b ∈ Icc (0 : ℝ) T → a ≤ b → b - a ≤ δ →
      ‖u b‖ ^ 2 ≤ ‖u a‖ ^ 2 *
        Real.exp (2 * commutatorConst m * ∫ s in a..b, gradInfNorm hm5 (u s)) :=
    fun a b ha hb hab hba => by
      have hM_a : ‖u a‖ ≤ M' := (hM a ha).trans (le_max_left M 0)
      have hδ_le : δ ≤ strongLifespan m ‖u a‖ := by
        unfold δ strongLifespan
        refine div_le_div_of_nonneg_left (by norm_num)
          (mul_pos (mul_pos (by norm_num) (localCubicConst_pos m))
            (Real.sqrt_pos.mpr (by positivity))) ?_
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
          (mul_nonneg (by norm_num) (localCubicConst_pos m).le)
        nlinarith [norm_nonneg (u a), hM_a]
      have hba_le : b - a ≤ strongLifespan m ‖u a‖ := hba.trans hδ_le
      obtain ⟨v, hv, hv_gr⟩ := exists_euler_strong_solution_with_gronwall hm
        (hu.isReal a ha) (hu.isDivFree a ha)
      have hsh := (hu.shift ha).mono (by linarith [hb.2] : b - a ≤ T - a)
      have heq := hsh.unique (by linarith) (hv.mono hba_le)
      have hgr := hv_gr (b - a) ⟨by linarith, hba_le⟩
      have hvb : v (b - a) = u b := by
        have := heq (b - a) ⟨by linarith, le_rfl⟩; simpa [add_sub_cancel] using this.symm
      rw [hvb] at hgr
      have hint_eq : ∫ s in (0 : ℝ)..(b - a), gradInfNorm hm5 (v s) =
          ∫ s in a..b, gradInfNorm hm5 (u s) := by
        have h1 : ∫ s in (0 : ℝ)..(b - a), gradInfNorm hm5 (v s) =
            ∫ s in (0 : ℝ)..(b - a), gradInfNorm hm5 (u (a + s)) :=
          intervalIntegral.integral_congr fun s hs => by
            rw [uIcc_of_le (by linarith)] at hs; rw [heq s hs]
        rw [h1]
        simpa [add_zero, add_sub_cancel] using intervalIntegral.integral_comp_add_left
          (fun s => gradInfNorm hm5 (u s)) a (a := 0) (b := b - a)
      rwa [hint_eq] at hgr
  have hstep_n : ∀ n : ℕ, (n : ℝ) * δ ≤ T →
      ‖u ((n : ℝ) * δ)‖ ^ 2 ≤ ‖u₀‖ ^ 2 *
        Real.exp (2 * commutatorConst m * ∫ s in (0 : ℝ)..((n : ℝ) * δ), gradInfNorm hm5 (u s)) := by
    intro n
    induction n with
    | zero => intro _; simp [hu.init_eq]
    | succ n ih =>
      intro hn
      have hn_le : (n : ℝ) * δ ≤ T := by push_cast at hn; linarith
      have hs := hstep ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)
        ⟨by positivity, hn_le⟩ ⟨by positivity, hn⟩ (by push_cast; linarith) (by push_cast; linarith)
      have hc := (continuous_gradInfNorm hm5).comp_continuousOn hu.continuousOn
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hc.mono (Icc_subset_Icc_right hn_le)).intervalIntegrable_of_Icc (μ := volume) (by positivity))
        ((hc.mono (Icc_subset_Icc (by positivity) hn)).intervalIntegrable_of_Icc
          (μ := volume) (by push_cast; linarith))
      calc ‖u (((n + 1 : ℕ) : ℝ) * δ)‖ ^ 2
          ≤ ‖u ((n : ℝ) * δ)‖ ^ 2 * Real.exp (2 * commutatorConst m *
              ∫ s in ((n : ℝ) * δ)..(((n + 1 : ℕ) : ℝ) * δ), gradInfNorm hm5 (u s)) := hs
        _ ≤ (‖u₀‖ ^ 2 * Real.exp (2 * commutatorConst m *
              ∫ s in (0 : ℝ)..((n : ℝ) * δ), gradInfNorm hm5 (u s))) *
              Real.exp (2 * commutatorConst m *
                ∫ s in ((n : ℝ) * δ)..(((n + 1 : ℕ) : ℝ) * δ), gradInfNorm hm5 (u s)) :=
            mul_le_mul_of_nonneg_right (ih hn_le) (Real.exp_pos _).le
        _ = ‖u₀‖ ^ 2 * Real.exp (2 * commutatorConst m *
              ∫ s in (0 : ℝ)..(((n + 1 : ℕ) : ℝ) * δ), gradInfNorm hm5 (u s)) := by
            dsimp only [Function.comp_apply] at hsplit
            rw [mul_assoc, ← Real.exp_add, ← mul_add, hsplit]
  intro t ht
  let k : ℕ := Nat.floor (t / δ)
  have hk_le : (k : ℝ) * δ ≤ t := (le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_nonneg ht.1 hδ_pos.le))
  have hk_sub : t - (k : ℝ) * δ ≤ δ := by
    have : t / δ < (k : ℝ) + 1 := Nat.lt_floor_add_one (t / δ)
    linarith [(div_lt_iff₀ hδ_pos).mp this]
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
        mul_le_mul_of_nonneg_right (hstep_n k (hk_le.trans ht.2)) (Real.exp_pos _).le
    _ = ‖u₀‖ ^ 2 * Real.exp (2 * commutatorConst m *
          ∫ s in (0 : ℝ)..t, gradInfNorm hm5 (u s)) := by
        dsimp only [Function.comp_apply] at hsplit
        rw [mul_assoc, ← Real.exp_add, ← mul_add, hsplit]

/-- **Continuation criterion**: if a strong 3D Euler solution on `[0, T)` (`T > 0`) stays
bounded in `H^m(𝕋³)³`, then it extends strongly past `T` to `[0, T + δ]`. -/
theorem exists_euler_extension_of_bounded {m : ℕ} {u₀ : PeriodicSobolevVec 3 m}
    {hm : 3 ≤ m} {T M : ℝ} (hT : 0 < T) {u : ℝ → PeriodicSobolevVec 3 m}
    (hu : IsEulerStrongSolutionOnIco u₀ hm (ENNReal.ofReal T) u)
    (hbd : ∀ t ∈ Ico 0 T, ‖u t‖ ≤ M) :
    ∃ (δ : ℝ) (w : ℝ → PeriodicSobolevVec 3 m),
      0 < δ ∧ IsEulerStrongSolution u₀ hm (T + δ) w ∧ ∀ t ∈ Ico 0 T, w t = u t := by
  let M' := max M 0
  let δ := strongLifespan m M' / 2
  have hδ_pos : 0 < δ := half_pos (strongLifespan_pos m M')
  let t₁ := max (T / 2) (T - δ)
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (half_pos hT) (le_max_left _ _)
  have ht₁_lt : t₁ < T := max_lt (by linarith) (by linarith)
  have hu₁ : IsEulerStrongSolution u₀ hm t₁ u :=
    hu.2 t₁ ht₁_pos.le ((ENNReal.ofReal_lt_ofReal_iff hT).mpr ht₁_lt)
  obtain ⟨v, hv⟩ := exists_euler_strong_solution hm (hu₁.isReal t₁ ⟨ht₁_pos.le, le_rfl⟩)
    (hu₁.isDivFree t₁ ⟨ht₁_pos.le, le_rfl⟩)
  have hspan_ge : 2 * δ ≤ strongLifespan m ‖u t₁‖ := by
    have hM_le : ‖u t₁‖ ≤ M' := (hbd t₁ ⟨ht₁_pos.le, ht₁_lt⟩).trans (le_max_left M 0)
    have h1 : 2 * δ = strongLifespan m M' := by dsimp only [δ]; ring
    rw [h1]; unfold strongLifespan
    refine div_le_div_of_nonneg_left (by norm_num)
      (mul_pos (mul_pos (by norm_num) (localCubicConst_pos m))
        (Real.sqrt_pos.mpr (by positivity))) ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
      (mul_nonneg (by norm_num) (localCubicConst_pos m).le)
    nlinarith [norm_nonneg (u t₁), hM_le]
  have hT_sub : T - t₁ ≤ δ := by
    have : T - δ ≤ t₁ := le_max_right _ _; linarith
  let L := T + δ - t₁
  have hL_nn : 0 ≤ L := by dsimp only [L]; linarith
  have hL_le : L ≤ strongLifespan m ‖u t₁‖ := by dsimp only [L]; linarith
  let w : ℝ → PeriodicSobolevVec 3 m := fun t => if t ≤ t₁ then u t else v (t - t₁)
  have hw : IsEulerStrongSolution u₀ hm (T + δ) w := by
    have h := hu₁.glue ht₁_pos.le hL_nn (hv.mono hL_le)
    simpa only [show t₁ + L = T + δ by dsimp only [L]; ring] using h
  refine ⟨δ, w, hδ_pos, hw, fun t ht => ?_⟩
  have hmax : max t t₁ < T := max_lt ht.2 ht₁_lt
  have hum := hu.2 (max t t₁) (ht.1.trans (le_max_left _ _))
    ((ENNReal.ofReal_lt_ofReal_iff hT).mpr hmax)
  exact (hw.mono (by linarith [hmax.le])).unique (ht.1.trans (le_max_left _ _)) hum t
    ⟨ht.1, le_max_left _ _⟩

/-- Maximal existence time `T* ∈ (0, ∞]` for the unique strong `H^m` 3D Euler solution starting
from `u₀ ∈ H^m(𝕋³)³` (`m ≥ 3`). -/
def maximalEulerTime {m : ℕ} (u₀ : PeriodicSobolevVec 3 m) (hm : 3 ≤ m) : ℝ≥0∞ :=
  sSup {T : ℝ≥0∞ | ∃ u, IsEulerStrongSolutionOnIco u₀ hm T u}

theorem strongLifespan_le_maximalEulerTime {m : ℕ} (hm : 3 ≤ m)
    {u₀ : PeriodicSobolevVec 3 m} (hu₀_real : IsRealVec u₀) (hu₀_div : IsDivFree u₀) :
    ENNReal.ofReal (strongLifespan m ‖u₀‖) ≤ maximalEulerTime u₀ hm := by
  obtain ⟨u, hu⟩ := exists_euler_strong_solution hm hu₀_real hu₀_div
  exact le_sSup ⟨u, ENNReal.ofReal_pos.mpr (strongLifespan_pos m ‖u₀‖), fun t ht hlt =>
    hu.mono ((ENNReal.ofReal_lt_ofReal_iff (strongLifespan_pos m ‖u₀‖)).mp hlt).le⟩

theorem maximalEulerTime_pos {m : ℕ} (hm : 3 ≤ m)
    {u₀ : PeriodicSobolevVec 3 m} (hu₀_real : IsRealVec u₀) (hu₀_div : IsDivFree u₀) :
    0 < maximalEulerTime u₀ hm :=
  (ENNReal.ofReal_pos.mpr (strongLifespan_pos m ‖u₀‖)).trans_le
    (strongLifespan_le_maximalEulerTime hm hu₀_real hu₀_div)

/-- **Existence of the unique maximal strong `H^m` 3D Euler solution** on `[0, T*)`, with
`H^m` blow-up as `t ↑ T*` whenever `T* < ∞`. -/
theorem exists_maximal_euler_solution {m : ℕ} (hm : 3 ≤ m)
    {u₀ : PeriodicSobolevVec 3 m} (hu₀_real : IsRealVec u₀) (hu₀_div : IsDivFree u₀) :
    let Ts := maximalEulerTime u₀ hm
    ∃ u : ℝ → PeriodicSobolevVec 3 m,
      IsEulerStrongSolutionOnIco u₀ hm Ts u ∧
      (∀ v T, IsEulerStrongSolutionOnIco u₀ hm T v →
        ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T → v t = u t) ∧
      (Ts < ⊤ → Tendsto (fun t => ‖u t‖) (𝓝[<] Ts.toReal) atTop) := by
  intro Ts
  have hTs_pos : 0 < Ts := maximalEulerTime_pos hm hu₀_real hu₀_div
  have hex : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Ts →
      ∃ v, IsEulerStrongSolution u₀ hm t v := fun t ht hlt => by
    obtain ⟨T, ⟨v, hv⟩, hlt'⟩ := lt_sSup_iff.mp hlt
    exact ⟨v, hv.2 t ht hlt'⟩
  let u : ℝ → PeriodicSobolevVec 3 m := fun t =>
    if h : 0 ≤ t ∧ ENNReal.ofReal t < Ts then (Classical.choose (hex t h.1 h.2)) t else 0
  have hagree : ∀ {t : ℝ} (ht : 0 ≤ t) (hlt : ENNReal.ofReal t < Ts)
      {v : ℝ → PeriodicSobolevVec 3 m} (hv : IsEulerStrongSolution u₀ hm t v),
      ∀ s ∈ Icc (0 : ℝ) t, u s = v s := fun {t} ht hlt {v} hv s hs => by
    have hs_lt : ENNReal.ofReal s < Ts := (ENNReal.ofReal_le_ofReal hs.2).trans_lt hlt
    simp only [u, hs.1, hs_lt, and_self, ↓reduceDIte]
    exact (Classical.choose_spec (hex s hs.1 hs_lt)).unique hs.1 (hv.mono hs.2) s ⟨hs.1, le_rfl⟩
  have hu_sol : IsEulerStrongSolutionOnIco u₀ hm Ts u :=
    ⟨hTs_pos, fun t ht hlt =>
      (Classical.choose_spec (hex t ht hlt)).congr ht
        (hagree ht hlt (Classical.choose_spec (hex t ht hlt)))⟩
  refine ⟨u, hu_sol, fun v T hv t ht hlt => ?_, fun hfin => ?_⟩
  · have hT_le : T ≤ Ts := le_sSup ⟨v, hv⟩
    exact (hv.2 t ht hlt).unique ht (hu_sol.2 t ht (hlt.trans_le hT_le)) t ⟨ht, le_rfl⟩
  · set Tr : ℝ := Ts.toReal
    have hTr_pos : 0 < Tr := ENNReal.toReal_pos hTs_pos.ne' hfin.ne
    have hTr_eq : ENNReal.ofReal Tr = Ts := ENNReal.ofReal_toReal hfin.ne
    rw [Filter.tendsto_atTop]
    intro R
    let R' := max R 0
    let δ := strongLifespan m R' / 2
    have hδ_pos : 0 < δ := half_pos (strongLifespan_pos m R')
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioo_mem_nhds (max_lt hTr_pos (by linarith) : max 0 (Tr - δ) < Tr)
      (by linarith : Tr < Tr + δ)] with t ht hlt
    have ht_nn : 0 ≤ t := (le_max_left 0 (Tr - δ)).trans ht.1.le
    have ht_gt : Tr - δ < t := (le_max_right 0 (Tr - δ)).trans_lt ht.1
    have ht_lt : t < Tr := hlt
    by_contra hnot
    push Not at hnot
    have hle_R' : ‖u t‖ ≤ R' := hnot.le.trans (le_max_left R 0)
    have hspan_ge : 2 * δ ≤ strongLifespan m ‖u t‖ := by
      have : 2 * δ = strongLifespan m R' := by dsimp only [δ]; ring
      rw [this]; unfold strongLifespan
      refine div_le_div_of_nonneg_left (by norm_num)
        (mul_pos (mul_pos (by norm_num) (localCubicConst_pos m))
          (Real.sqrt_pos.mpr (by positivity))) ?_
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
        (mul_nonneg (by norm_num) (localCubicConst_pos m).le)
      nlinarith [norm_nonneg (u t), hle_R']
    have hut : IsEulerStrongSolution u₀ hm t u :=
      hu_sol.2 t ht_nn (by rw [← hTr_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hTr_pos).mpr ht_lt)
    obtain ⟨v, hv⟩ := exists_euler_strong_solution hm (hut.isReal t ⟨ht_nn, le_rfl⟩)
      (hut.isDivFree t ⟨ht_nn, le_rfl⟩)
    have hgl := hut.glue ht_nn (strongLifespan_pos m ‖u t‖).le hv
    have hmem : ENNReal.ofReal (t + strongLifespan m ‖u t‖) ∈
        {T : ℝ≥0∞ | ∃ w, IsEulerStrongSolutionOnIco u₀ hm T w} :=
      ⟨_, ENNReal.ofReal_pos.mpr (by linarith [strongLifespan_pos m ‖u t‖]), fun s hs hls =>
        hgl.mono ((ENNReal.ofReal_lt_ofReal_iff (by linarith [strongLifespan_pos m ‖u t‖])).mp hls).le⟩
    have hgt : Ts < ENNReal.ofReal (t + strongLifespan m ‖u t‖) := by
      rw [← hTr_eq]
      have hpos_sum : 0 < t + strongLifespan m ‖u t‖ := by linarith [strongLifespan_pos m ‖u t‖]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos_sum).mpr (by linarith [ht_gt, hspan_ge, hδ_pos])
    exact not_lt_of_ge (le_sSup hmem) hgt

/-! ## Original Beale–Kato–Majda (1984) Continuation and Blow-Up Criterion for 3D Euler -/

/-- **Beale–Kato–Majda `H^m` a priori bound for 3D Euler (1984)**: if a strong `H^m` Euler
solution (`m ≥ 3`) on `[0, T)` (`T > 0`) satisfies `∫₀^T ‖curl u(t)‖_{L^∞} dt < ∞`, then
`‖u(t)‖_{H^m}` is uniformly bounded on `[0, T)`. -/
theorem euler_bkm_bound_of_integrable_vorticity {m : ℕ} {u₀ : PeriodicSobolevVec 3 m}
    {hm : 3 ≤ m} {T : ℝ} (hT : 0 < T) {u : ℝ → PeriodicSobolevVec 3 m}
    (hu : IsEulerStrongSolutionOnIco u₀ hm (ENNReal.ofReal T) u)
    (hω : IntegrableOn (fun t =>
      curlInfNorm (by exact_mod_cast (by omega : 5 < 2 * m) : (5 : ℝ) < 2 * m) (u t))
      (Ico 0 T) volume) :
    ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖u t‖ ≤ M := by
  have hm5 : (5 : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : 5 < 2 * m)
  let Cm : ℝ := 2 * commutatorConst m
  let Cb : ℝ := bkmLogSobolevConst (m : ℝ)
  let Iω : ℝ := ∫ s in Ico (0 : ℝ) T, curlInfNorm hm5 (u s)
  have hCm : 0 < Cm := by dsimp only [Cm]; linarith [commutatorConst_pos m]
  have hCb : 0 < Cb := bkmLogSobolevConst_pos (m : ℝ)
  have hIω_nn : 0 ≤ Iω :=
    setIntegral_nonneg measurableSet_Ico fun _ _ => curlInfNorm_nonneg hm5 _
  have hIω_le : ∀ t ∈ Ico (0 : ℝ) T, ∫ s in (0 : ℝ)..t, curlInfNorm hm5 (u s) ≤ Iω :=
    fun t ht => by
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_set hω (ae_of_all _ fun _ => curlInfNorm_nonneg hm5 _)
        (Eventually.of_forall fun s hs => ⟨hs.1.le, hs.2.trans ht.2⟩)
  let y0 : ℝ := Real.log (1 + ‖u₀‖ ^ 2) + Cm * Cb * T + 2 * Cm * Cb * Iω
  have hy0_nn : 0 ≤ y0 := by
    dsimp only [y0]
    exact add_nonneg
      (add_nonneg (Real.log_nonneg (by nlinarith [norm_nonneg u₀]))
        (mul_nonneg (mul_nonneg hCm.le hCb.le) hT.le))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCm.le) hCb.le) hIω_nn)
  let M : ℝ := Real.sqrt (Real.exp (y0 * Real.exp (Cm * Cb * Iω)))
  refine ⟨M, ?_⟩
  exact fun t ht => by
    have hut : IsEulerStrongSolution u₀ hm t u :=
      hu.2 t ht.1 ((ENNReal.ofReal_lt_ofReal_iff hT).mpr ht.2)
    let y : ℝ → ℝ := fun s => Real.log (1 + ‖u s‖ ^ 2)
    let g : ℝ → ℝ := fun s => Cm * Cb * curlInfNorm hm5 (u s)
    have hy_cont : ContinuousOn y (Icc 0 t) :=
      ContinuousOn.log (continuousOn_const.add (hut.continuousOn.norm.pow 2))
        fun s _ => by positivity
    have hg_cont : ContinuousOn g (Icc 0 t) :=
      continuousOn_const.mul ((continuous_curlInfNorm hm5).comp_continuousOn hut.continuousOn)
    have hineq : ∀ r ∈ Icc (0 : ℝ) t, y r ≤ y0 + ∫ s in (0 : ℝ)..r, g s * y s := fun r hr => by
      have hgr := hut.hm_gronwall ht.1 r hr
      have hlog_gr : y r ≤ Real.log (1 + ‖u₀‖ ^ 2) +
          Cm * ∫ s in (0 : ℝ)..r, gradInfNorm hm5 (u s) := by
        have h1 : 1 + ‖u r‖ ^ 2 ≤ (1 + ‖u₀‖ ^ 2) *
            Real.exp (Cm * ∫ s in (0 : ℝ)..r, gradInfNorm hm5 (u s)) := by
          have hnn : 0 ≤ ∫ s in (0 : ℝ)..r, gradInfNorm hm5 (u s) :=
            intervalIntegral.integral_nonneg hr.1 fun _ _ => gradInfNorm_nonneg hm5 _
          have hexp_ge : 1 ≤ Real.exp (Cm * ∫ s in (0 : ℝ)..r, gradInfNorm hm5 (u s)) :=
            Real.one_le_exp (mul_nonneg hCm.le hnn)
          dsimp only [Cm] at hgr ⊢
          nlinarith [hgr, hexp_ge]
        calc y r ≤ Real.log ((1 + ‖u₀‖ ^ 2) *
                Real.exp (Cm * ∫ s in (0 : ℝ)..r, gradInfNorm hm5 (u s))) :=
              Real.log_le_log (by positivity) h1
          _ = Real.log (1 + ‖u₀‖ ^ 2) + Cm * ∫ s in (0 : ℝ)..r, gradInfNorm hm5 (u s) := by
              rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      have hpt : ∀ s ∈ Icc (0 : ℝ) r,
          gradInfNorm hm5 (u s) ≤
            (Cb + 2 * Cb * curlInfNorm hm5 (u s)) + Cb * curlInfNorm hm5 (u s) * y s :=
        fun s hs => by
          have hs_t : s ∈ Icc (0 : ℝ) t := ⟨hs.1, hs.2.trans hr.2⟩
          have hbkm := bkm_log_sobolev hm5 (hut.isDivFree s hs_t)
          have hlog1 : Real.log (1 + ‖u s‖) ≤ 1 + y s := by
            have harg : 1 + ‖u s‖ ≤ Real.exp 1 * (1 + ‖u s‖ ^ 2) := by
              have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
              nlinarith [he, sq_nonneg (‖u s‖ - 1), norm_nonneg (u s)]
            calc Real.log (1 + ‖u s‖)
                ≤ Real.log (Real.exp 1 * (1 + ‖u s‖ ^ 2)) := Real.log_le_log (by positivity) harg
              _ = 1 + y s := by
                  rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
          have hc_nn : 0 ≤ curlInfNorm hm5 (u s) := curlInfNorm_nonneg hm5 _
          have hprod : curlInfNorm hm5 (u s) * (1 + Real.log (1 + ‖u s‖)) ≤
              curlInfNorm hm5 (u s) * (2 + y s) :=
            mul_le_mul_of_nonneg_left (by linarith [hlog1]) hc_nn
          calc gradInfNorm hm5 (u s)
              ≤ Cb * (1 + curlInfNorm hm5 (u s) * (1 + Real.log (1 + ‖u s‖))) := hbkm
            _ ≤ Cb * (1 + curlInfNorm hm5 (u s) * (2 + y s)) :=
                mul_le_mul_of_nonneg_left (by linarith [hprod]) hCb.le
            _ = (Cb + 2 * Cb * curlInfNorm hm5 (u s)) + Cb * curlInfNorm hm5 (u s) * y s := by ring
      have hgrad_cont : ContinuousOn (fun s => gradInfNorm hm5 (u s)) (Icc 0 r) :=
        (continuous_gradInfNorm hm5).comp_continuousOn (hut.continuousOn.mono (Icc_subset_Icc_right hr.2))
      have hcurl_int : IntervalIntegrable (fun s => 2 * Cb * curlInfNorm hm5 (u s)) volume 0 r :=
        (continuousOn_const.mul ((continuous_curlInfNorm hm5).comp_continuousOn
          (hut.continuousOn.mono (Icc_subset_Icc_right hr.2)))).intervalIntegrable_of_Icc hr.1
      have hterm1_int : IntervalIntegrable
          (fun s => Cb + 2 * Cb * curlInfNorm hm5 (u s)) volume 0 r :=
        intervalIntegrable_const.add hcurl_int
      have hterm2_int : IntervalIntegrable
          (fun s => Cb * curlInfNorm hm5 (u s) * y s) volume 0 r :=
        ((continuousOn_const.mul ((continuous_curlInfNorm hm5).comp_continuousOn
          (hut.continuousOn.mono (Icc_subset_Icc_right hr.2)))).mul
          (hy_cont.mono (Icc_subset_Icc_right hr.2))).intervalIntegrable_of_Icc hr.1
      have hint_mono := intervalIntegral.integral_mono_on hr.1
        (hgrad_cont.intervalIntegrable_of_Icc hr.1)
        (hterm1_int.add hterm2_int)
        hpt
      rw [intervalIntegral.integral_add hterm1_int hterm2_int,
          intervalIntegral.integral_add intervalIntegrable_const hcurl_int,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero,
          intervalIntegral.integral_const_mul] at hint_mono
      have hr_le_T : r ≤ T := hr.2.trans ht.2.le
      have hCm_mul : Cm * ∫ s in (0 : ℝ)..r, gradInfNorm hm5 (u s) ≤
          Cm * Cb * T + 2 * Cm * Cb * Iω + ∫ s in (0 : ℝ)..r, g s * y s := by
        have h1 : Cm * (r * Cb) ≤ Cm * Cb * T := by
          nlinarith [mul_nonneg hCm.le hCb.le, hr_le_T]
        have h2 : Cm * (2 * Cb * ∫ s in (0 : ℝ)..r, curlInfNorm hm5 (u s)) ≤
            2 * Cm * Cb * Iω := by
          have hr_mem : r ∈ Ico (0 : ℝ) T := ⟨hr.1, lt_of_le_of_lt hr.2 ht.2⟩
          nlinarith [hIω_le r hr_mem, mul_nonneg hCm.le hCb.le]
        have h3 : Cm * ∫ s in (0 : ℝ)..r, Cb * curlInfNorm hm5 (u s) * y s =
            ∫ s in (0 : ℝ)..r, g s * y s := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun s _ => by dsimp only [g]; ring
        nlinarith [hint_mono, h1, h2, h3, hCm]
      dsimp only [y0]; linarith
    have hgr := gronwall_continuous_le ht.1 hy_cont hg_cont
      (fun s _ => mul_nonneg (mul_nonneg hCm.le hCb.le) (curlInfNorm_nonneg hm5 _)) hineq t ⟨ht.1, le_rfl⟩
    have hIg : ∫ s in (0 : ℝ)..t, g s ≤ Cm * Cb * Iω := by
      dsimp only [g]; rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hIω_le t ht) (mul_nonneg hCm.le hCb.le)
    have hy_bd : y t ≤ y0 * Real.exp (Cm * Cb * Iω) :=
      hgr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hIg) hy0_nn)
    have hsq_bd : ‖u t‖ ^ 2 ≤ Real.exp (y0 * Real.exp (Cm * Cb * Iω)) := by
      have := Real.exp_le_exp.mpr hy_bd
      rw [Real.exp_log (by positivity : 0 < 1 + ‖u t‖ ^ 2)] at this
      linarith
    exact le_of_sq_le_sq (by dsimp only [M]; rwa [Real.sq_sqrt (Real.exp_pos _).le]) (Real.sqrt_nonneg _)

/-- **Original Beale–Kato–Majda (1984) Continuation Theorem for 3D Euler**: if a strong `H^m`
Euler solution (`m ≥ 3`) on `[0, T)` (`T > 0`) satisfies `∫₀^T ‖curl u(t)‖_{L^∞} dt < ∞`,
then it extends strongly past `T`. -/
theorem euler_bkm_continuation {m : ℕ} {u₀ : PeriodicSobolevVec 3 m}
    {hm : 3 ≤ m} {T : ℝ} (hT : 0 < T) {u : ℝ → PeriodicSobolevVec 3 m}
    (hu : IsEulerStrongSolutionOnIco u₀ hm (ENNReal.ofReal T) u)
    (hω : IntegrableOn (fun t =>
      curlInfNorm (by exact_mod_cast (by omega : 5 < 2 * m) : (5 : ℝ) < 2 * m) (u t))
      (Ico 0 T) volume) :
    ∃ (δ : ℝ) (w : ℝ → PeriodicSobolevVec 3 m),
      0 < δ ∧ IsEulerStrongSolution u₀ hm (T + δ) w ∧ ∀ t ∈ Ico 0 T, w t = u t := by
  obtain ⟨M, hM⟩ := euler_bkm_bound_of_integrable_vorticity hT hu hω
  exact exists_euler_extension_of_bounded hT hu hM

/-- **Original Beale–Kato–Majda (1984) Blow-Up Criterion for 3D Euler** (*Comm. Math. Phys.* 94,
61–66): if the maximal strong existence time `T* = maximalEulerTime u₀ hm` is finite (`T* < ∞`),
then `‖curl u(t)‖_{L^∞}` is not integrable on `[0, T*)` and `∫⁻₀^{T*} ‖curl u(t)‖_{L^∞} dt = ∞`. -/
theorem euler_bkm_blowup {m : ℕ} (hm : 3 ≤ m) {u₀ : PeriodicSobolevVec 3 m}
    (hu₀_real : IsRealVec u₀) (hu₀_div : IsDivFree u₀)
    {u : ℝ → PeriodicSobolevVec 3 m}
    (hu : IsEulerStrongSolutionOnIco u₀ hm (maximalEulerTime u₀ hm) u)
    (hfin : maximalEulerTime u₀ hm < ⊤) :
    let hm5 : (5 : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : 5 < 2 * m)
    ¬ IntegrableOn (fun t => curlInfNorm hm5 (u t)) (Ico 0 (maximalEulerTime u₀ hm).toReal) volume ∧
    ∫⁻ t in Ico (0 : ℝ) (maximalEulerTime u₀ hm).toReal,
      ENNReal.ofReal (curlInfNorm hm5 (u t)) = ⊤ := by
  intro hm5
  set Ts : ℝ := (maximalEulerTime u₀ hm).toReal
  have hT_pos : 0 < maximalEulerTime u₀ hm := maximalEulerTime_pos hm hu₀_real hu₀_div
  have hTs_pos : 0 < Ts := ENNReal.toReal_pos hT_pos.ne' hfin.ne
  have hTs_eq : ENNReal.ofReal Ts = maximalEulerTime u₀ hm := ENNReal.ofReal_toReal hfin.ne
  have hnot_int : ¬ IntegrableOn (fun t => curlInfNorm hm5 (u t)) (Ico 0 Ts) volume := by
    intro hω
    have hu' : IsEulerStrongSolutionOnIco u₀ hm (ENNReal.ofReal Ts) u := hTs_eq ▸ hu
    obtain ⟨δ, w, hδ, hw, _⟩ := euler_bkm_continuation hTs_pos hu' hω
    have hmem : ENNReal.ofReal (Ts + δ) ∈
        {T : ℝ≥0∞ | ∃ v, IsEulerStrongSolutionOnIco u₀ hm T v} :=
      ⟨w, ENNReal.ofReal_pos.mpr (by linarith), fun t ht hlt =>
        hw.mono ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hlt).le⟩
    have hgt : maximalEulerTime u₀ hm < ENNReal.ofReal (Ts + δ) := by
      rw [← hTs_eq]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    exact not_lt_of_ge (le_sSup hmem) hgt
  refine ⟨hnot_int, ?_⟩
  by_contra hne_top
  have hmeas : AEStronglyMeasurable (fun t => curlInfNorm hm5 (u t)) (volume.restrict (Ico 0 Ts)) := by
    have hcont : ContinuousOn (fun t => curlInfNorm hm5 (u t)) (Ico 0 Ts) := fun t ht =>
      (((continuous_curlInfNorm hm5).comp_continuousOn
        (hu.2 ((t + Ts) / 2) (by linarith [ht.1])
          (by rw [← hTs_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hTs_pos).mpr
                (by linarith [ht.2]))).continuousOn).continuousWithinAt
        ⟨ht.1, by linarith [ht.2]⟩).mono_of_mem_nhdsWithin (by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith [ht.2] : t < (t + Ts) / 2)),
            self_mem_nhdsWithin] with s hs1 hs2
          exact ⟨hs2.1, hs1.le⟩)
    exact hcont.aestronglyMeasurable measurableSet_Ico
  have hfin_int : HasFiniteIntegral (fun t => curlInfNorm hm5 (u t)) (volume.restrict (Ico 0 Ts)) := by
    unfold HasFiniteIntegral
    have heq : (fun t => ‖curlInfNorm hm5 (u t)‖ₑ) =
        fun t => ENNReal.ofReal (curlInfNorm hm5 (u t)) :=
      funext fun t => Real.enorm_eq_ofReal (curlInfNorm_nonneg hm5 _)
    rw [heq]; exact lt_top_iff_ne_top.mpr hne_top
  exact hnot_int ⟨hmeas, hfin_int⟩

/-! ## Non-Vacuous Concrete Witnesses -/

/-- A steady solution `fun _ => u₀` is a global strong 3D Euler solution whenever `u₀` is real,
divergence-free, and satisfies `lerayConvHm m hm u₀ u₀ = 0`. -/
theorem isGlobalEulerStrongSolution_const {m : ℕ} (hm : 3 ≤ m)
    {u₀ : PeriodicSobolevVec 3 m} (hu₀_real : IsRealVec u₀) (hu₀_div : IsDivFree u₀)
    (hconv : lerayConvHm m hm u₀ u₀ = 0) :
    IsGlobalEulerStrongSolution u₀ hm (fun _ => u₀) := fun T _ =>
  { isReal := fun _ _ => hu₀_real
    isDivFree := fun _ _ => hu₀_div
    init_eq := rfl
    continuousOn := continuousOn_const
    integral_eq := fun t _ => by simp [hconv] }

theorem maximalEulerTime_const_eq_top {m : ℕ} (hm : 3 ≤ m)
    {u₀ : PeriodicSobolevVec 3 m} (hu₀_real : IsRealVec u₀) (hu₀_div : IsDivFree u₀)
    (hconv : lerayConvHm m hm u₀ u₀ = 0) :
    maximalEulerTime u₀ hm = ⊤ := by
  refine eq_top_iff.mpr (le_sSup ?_)
  exact ⟨fun _ => u₀, by simp, fun t ht _ =>
    isGlobalEulerStrongSolution_const hm hu₀_real hu₀_div hconv t ht⟩

/-- **Steady shear-flow witness**: `2 cos(2π x₁) e₂` is a global strong 3D Euler solution
with `T* = ∞` and exact kinetic energy `‖u₀‖_{L²}² = 2`. -/
theorem isGlobalEulerStrongSolution_singleMode {m : ℕ} (hm : 3 ≤ m) :
    IsGlobalEulerStrongSolution (singleModeInitHm m) hm (fun _ => singleModeInitHm m) := by
  refine isGlobalEulerStrongSolution_const hm (isRealVec_singleModeInitHm m)
    (isDivFree_singleModeInitHm m) ?_
  apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
  have h1 := congrArg (fun x : PeriodicSobolevVec 3 (-3) => (x i).coeff k)
    (inclusionVec_lerayConvHm m hm (singleModeInitHm m) (singleModeInitHm m))
  simp only [coeff_inclusionVec, inclusionVec_singleModeInitHm] at h1
  rw [h1, PiLp.zero_apply, PeriodicSobolev.coeff_zero, coeff_lerayConvCLM]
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

theorem maximalEulerTime_singleMode_eq_top {m : ℕ} (hm : 3 ≤ m) :
    maximalEulerTime (singleModeInitHm m) hm = ⊤ :=
  eq_top_iff.mpr (le_sSup ⟨fun _ => singleModeInitHm m, by simp, fun t ht _ =>
    isGlobalEulerStrongSolution_singleMode hm t ht⟩)

theorem singleModeInitHm_energy_eq (m : ℕ) :
    ‖inclusionVec (Nat.cast_nonneg m) (singleModeInitHm m)‖ ^ 2 = 2 := by
  rw [inclusionVec_singleModeInitHm]; exact norm_sq_singleModeInit

theorem curlInfNorm_singleModeInitHm_pos {m : ℕ} (hm : 3 ≤ m) :
    0 < curlInfNorm (by exact_mod_cast (by omega : 5 < 2 * m) : (5 : ℝ) < 2 * m)
      (singleModeInitHm m) := by
  have hm5 : (5 : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : 5 < 2 * m)
  have h3m1 : (3 : ℝ) < 2 * ((m : ℝ) - 1) := by linarith
  let x₀ : UnitAddTorus (Fin 3) := fun i => if i = 0 then ((1 / 4 : ℝ) : UnitAddCircle) else 0
  have hval : toContinuousMapCLM h3m1 (curlVec (singleModeInitHm m) 2) x₀ =
      ((-4 * Real.pi : ℝ) : ℂ) := by
    rw [← (hasSum_toContinuousMapCLM_apply h3m1 _ x₀).tsum_eq]
    have hneg : -![1, 0, 0] = (![-1, 0, 0] : Fin 3 → ℤ) := by ext idx; fin_cases idx <;> rfl
    have hne : (![1, 0, 0] : Fin 3 → ℤ) ≠ ![(-1), 0, 0] := by
      intro h; have := congrFun h 0; norm_num at this
    have hts : ∑' k : Fin 3 → ℤ,
          (curlVec (singleModeInitHm m) 2).coeff k * UnitAddTorus.mFourier k x₀ =
        (curlVec (singleModeInitHm m) 2).coeff ![1, 0, 0] * UnitAddTorus.mFourier ![1, 0, 0] x₀ +
          (curlVec (singleModeInitHm m) 2).coeff ![-1, 0, 0] * UnitAddTorus.mFourier ![-1, 0, 0] x₀ := by
      refine (tsum_eq_sum (s := ({![1, 0, 0], ![-1, 0, 0]} : Finset (Fin 3 → ℤ))) fun k hk => ?_).trans
        (by rw [Finset.sum_pair hne])
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [coeff_curlVec]
      simp [curlSymbol, singleModeInitHm, modeVec, PeriodicSobolev.coeff_mode, hneg, hk.1, hk.2]
    rw [hts, coeff_curlVec, coeff_curlVec]
    have hc1 : UnitAddTorus.mFourier (![1, 0, 0] : Fin 3 → ℤ) x₀ = Complex.I := by
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_three,
        x₀, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        fourier_coe_apply, Complex.ofReal_one, div_one, Int.cast_one, mul_one]
      rw [show (2 * Real.pi * Complex.I * ((1 / 4 : ℝ) : ℂ)) = (Real.pi / 2 : ℝ) * Complex.I by push_cast; ring]
      rw [Complex.exp_mul_I]; simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    have hc2 : UnitAddTorus.mFourier (![-1, 0, 0] : Fin 3 → ℤ) x₀ = -Complex.I := by
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_three,
        x₀, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        fourier_coe_apply, Complex.ofReal_one, div_one, Int.cast_neg, Int.cast_one]
      rw [show (2 * Real.pi * Complex.I * (-1) * ((1 / 4 : ℝ) : ℂ)) = -(Real.pi / 2 : ℝ) * Complex.I by push_cast; ring]
      rw [Complex.exp_mul_I]; simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    simp [curlSymbol, singleModeInitHm, modeVec, torusFreq_apply, PeriodicSobolev.coeff_mode,
      hneg, hne, hne.symm, hc1, hc2]
    ring_nf; rw [Complex.I_sq]; ring
  have hle := norm_apply_le_linfNormVec h3m1 (curlVec (singleModeInitHm m)) x₀ 2
  rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos Real.pi_pos] at hle
  have hpos : (0 : ℝ) < 4 * Real.pi := by positivity
  exact lt_of_lt_of_le hpos hle

/-- **Steady helical Beltrami-flow witness**: `2 cos(2π x₃) e₁ - 2 sin(2π x₃) e₂` satisfies
`curl u = 2π u`, `div u = 0`, `ℙ div(u ⊗ u) = 0`, and defines a nontrivial global strong
3D Euler solution with `T* = ∞`. -/
def beltramiInitHm (m : ℕ) : PeriodicSobolevVec 3 m :=
  let k₀ : Fin 3 → ℤ := ![0, 0, 1]
  modeVec (m : ℝ) 0 k₀ + modeVec (m : ℝ) 0 (-k₀) +
    Complex.I • modeVec (m : ℝ) 1 k₀ + (-Complex.I) • modeVec (m : ℝ) 1 (-k₀)

theorem isRealVec_beltramiInitHm (m : ℕ) : IsRealVec (beltramiInitHm m) := fun i k => by
  have hneg : -![0, 0, 1] = (![0, 0, -1] : Fin 3 → ℤ) := by ext idx; fin_cases idx <;> rfl
  fin_cases i <;>
    simp only [beltramiInitHm, modeVec, hneg, PiLp.add_apply, PiLp.smul_apply, PeriodicSobolev.coeff_add,
      PeriodicSobolev.coeff_smul, PeriodicSobolev.coeff_zero, PeriodicSobolev.coeff_mode,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte,
      show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      mul_zero, add_zero, zero_add, map_add, map_mul, Complex.conj_I,
      map_neg, neg_neg]
  · by_cases h1 : k = ![0, 0, 1]
    · subst h1; simp
    · by_cases h2 : k = ![0, 0, -1]
      · subst h2; simp
      · have h1' : -k ≠ ![0, 0, 1] := fun h => h2 (by
          have := congrArg Neg.neg h; rw [neg_neg, hneg] at this; exact this)
        have h2' : -k ≠ ![0, 0, -1] := fun h => h1 (by
          have := congrArg Neg.neg h; rw [neg_neg, ← hneg, neg_neg] at this; exact this)
        simp [h1, h2, h1', h2']
  · by_cases h1 : k = ![0, 0, 1]
    · subst h1; simp
    · by_cases h2 : k = ![0, 0, -1]
      · subst h2; simp
      · have h1' : -k ≠ ![0, 0, 1] := fun h => h2 (by
          have := congrArg Neg.neg h; rw [neg_neg, hneg] at this; exact this)
        have h2' : -k ≠ ![0, 0, -1] := fun h => h1 (by
          have := congrArg Neg.neg h; rw [neg_neg, ← hneg, neg_neg] at this; exact this)
        simp [h1, h2, h1', h2']
  · simp

theorem isDivFree_beltramiInitHm (m : ℕ) : IsDivFree (beltramiInitHm m) := fun k => by
  have hneg : -![0, 0, 1] = (![0, 0, -1] : Fin 3 → ℤ) := by ext idx; fin_cases idx <;> rfl
  rw [Fin.sum_univ_three]
  simp only [beltramiInitHm, modeVec, hneg, PiLp.add_apply, PiLp.smul_apply, PeriodicSobolev.coeff_add,
    PeriodicSobolev.coeff_smul, PeriodicSobolev.coeff_zero, PeriodicSobolev.coeff_mode,
    Fin.isValue, ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    mul_zero, add_zero, zero_add]
  by_cases h1 : k = ![0, 0, 1]
  · subst h1; simp [torusFreq_apply]
  · by_cases h2 : k = ![0, 0, -1]
    · subst h2; simp [torusFreq_apply]
    · simp [h1, h2]

theorem curlVec_beltramiInitHm_eq (m : ℕ) :
    curlVec (beltramiInitHm m) =
      (2 * Real.pi) • inclusionVec (by linarith : (m : ℝ) - 1 ≤ m) (beltramiInitHm m) := by
  have hneg : -![0, 0, 1] = (![0, 0, -1] : Fin 3 → ℤ) := by ext idx; fin_cases idx <;> rfl
  apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
  rw [coeff_curlVec, PiLp.smul_apply, coeff_smul_real, coeff_inclusionVec]
  fin_cases i <;>
    simp only [curlSymbol, beltramiInitHm, modeVec, hneg, torusFreq_apply,
      PiLp.add_apply, PiLp.smul_apply, PeriodicSobolev.coeff_add, PeriodicSobolev.coeff_smul,
      PeriodicSobolev.coeff_zero, PeriodicSobolev.coeff_mode,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte,
      show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      mul_zero, add_zero, zero_add]
  · by_cases h1 : k = ![0, 0, 1]
    · subst h1; simp; ring_nf; rw [Complex.I_sq]; ring
    · by_cases h2 : k = ![0, 0, -1]
      · subst h2; simp; ring_nf; rw [Complex.I_sq]; ring
      · simp [h1, h2]
  · by_cases h1 : k = ![0, 0, 1]
    · subst h1; simp; ring
    · by_cases h2 : k = ![0, 0, -1]
      · subst h2; simp; ring
      · simp [h1, h2]
  · by_cases h1 : k = ![0, 0, 1]
    · subst h1; simp
    · by_cases h2 : k = ![0, 0, -1]
      · subst h2; simp
      · simp [h1, h2]

theorem isGlobalEulerStrongSolution_beltrami {m : ℕ} (hm : 3 ≤ m) :
    IsGlobalEulerStrongSolution (beltramiInitHm m) hm (fun _ => beltramiInitHm m) := by
  refine isGlobalEulerStrongSolution_const hm (isRealVec_beltramiInitHm m)
    (isDivFree_beltramiInitHm m) ?_
  have hneg : -![0, 0, 1] = (![0, 0, -1] : Fin 3 → ℤ) := by ext idx; fin_cases idx <;> rfl
  apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
  have h1 := congrArg (fun x : PeriodicSobolevVec 3 (-3) => (x i).coeff k)
    (inclusionVec_lerayConvHm m hm (beltramiInitHm m) (beltramiInitHm m))
  simp only [coeff_inclusionVec] at h1
  rw [h1, PiLp.zero_apply, PeriodicSobolev.coeff_zero, coeff_lerayConvCLM]
  have hdiv0 : ∀ l : Fin 3, divConvectiveCoeff
      (inclusionVec (Nat.cast_nonneg m) (beltramiInitHm m))
      (inclusionVec (Nat.cast_nonneg m) (beltramiInitHm m)) l k = 0 := fun l => by
    unfold divConvectiveCoeff
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = 2
    · subst hj
      apply mul_eq_zero_of_right
      refine (tsum_congr fun q => ?_).trans tsum_zero
      simp [beltramiInitHm, modeVec]
    · by_cases hkj : k j = 0
      · simp [torusFreq_apply, hkj]
      · apply mul_eq_zero_of_right
        refine (tsum_congr fun q => ?_).trans tsum_zero
        simp only [coeff_inclusionVec, beltramiInitHm, modeVec, hneg, PiLp.add_apply, PiLp.smul_apply,
          PeriodicSobolev.coeff_add, PeriodicSobolev.coeff_smul]
        by_cases hq : q = ![0, 0, 1] ∨ q = ![0, 0, -1]
        · have hksub : k - q ≠ ![0, 0, 1] ∧ k - q ≠ ![0, 0, -1] := by
            rcases hq with rfl | rfl <;> constructor <;> intro h <;>
              (have hj' := congrFun h j; fin_cases j <;> simp_all)
          have hkq_zero : ∀ p : Fin 3,
              ((if p = 0 then PeriodicSobolev.mode (m : ℝ) ![0, 0, 1] else 0).coeff (k - q) +
               (if p = 0 then PeriodicSobolev.mode (m : ℝ) ![0, 0, -1] else 0).coeff (k - q) +
               Complex.I * (if p = 1 then PeriodicSobolev.mode (m : ℝ) ![0, 0, 1] else 0).coeff (k - q) +
               -(Complex.I * (if p = 1 then PeriodicSobolev.mode (m : ℝ) ![0, 0, -1] else 0).coeff (k - q))) = 0 :=
            fun p => by fin_cases p <;> simp [PeriodicSobolev.coeff_mode, hksub.1, hksub.2]
          simp [hkq_zero l]
        · simp only [not_or] at hq
          have hq_zero : ∀ p : Fin 3,
              ((if p = 0 then PeriodicSobolev.mode (m : ℝ) ![0, 0, 1] else 0).coeff q +
               (if p = 0 then PeriodicSobolev.mode (m : ℝ) ![0, 0, -1] else 0).coeff q +
               Complex.I * (if p = 1 then PeriodicSobolev.mode (m : ℝ) ![0, 0, 1] else 0).coeff q +
               -(Complex.I * (if p = 1 then PeriodicSobolev.mode (m : ℝ) ![0, 0, -1] else 0).coeff q)) = 0 :=
            fun p => by fin_cases p <;> simp [PeriodicSobolev.coeff_mode, hq.1, hq.2]
          simp [hq_zero j]
  simp [leraySymbol, hdiv0]

theorem maximalEulerTime_beltrami_eq_top {m : ℕ} (hm : 3 ≤ m) :
    maximalEulerTime (beltramiInitHm m) hm = ⊤ :=
  eq_top_iff.mpr (le_sSup ⟨fun _ => beltramiInitHm m, by simp, fun t ht _ =>
    isGlobalEulerStrongSolution_beltrami hm t ht⟩)

/-- **Nontrivial nonlinear local strong Euler witness**: `crossModeInitHm m` produces a local
strong solution on `[0, strongLifespan m ‖crossModeInitHm m‖]` with nonzero initial convective
nonlinearity (`B(u₀, u₀) ≠ 0`), hence genuinely non-stationary (`∃ t, u t ≠ u₀`), and exact
kinetic-energy conservation. -/
theorem exists_euler_strong_solution_crossMode {m : ℕ} (hm : 3 ≤ m) :
    let T₀ := strongLifespan m ‖crossModeInitHm m‖
    ∃ u : ℝ → PeriodicSobolevVec 3 m,
      IsEulerStrongSolution (crossModeInitHm m) hm T₀ u ∧
      lerayConvHm m hm (crossModeInitHm m) (crossModeInitHm m) ≠ 0 ∧
      (¬ ∀ t ∈ Icc (0 : ℝ) T₀, u t = crossModeInitHm m) ∧
      (∀ t ∈ Icc (0 : ℝ) T₀,
        ‖inclusionVec (Nat.cast_nonneg m) (u t)‖ ^ 2 =
          ‖inclusionVec (Nat.cast_nonneg m) (crossModeInitHm m)‖ ^ 2) := by
  intro T₀
  have hT₀ : 0 < T₀ := strongLifespan_pos m _
  obtain ⟨u, hu⟩ := exists_euler_strong_solution hm (isRealVec_crossModeInitHm m)
    (isDivFree_crossModeInitHm m)
  have hne := lerayConvHm_crossModeInitHm_ne_zero hm
  refine ⟨u, hu, hne, ?_, fun t ht => hu.energy_eq hT₀.le ht⟩
  intro hconst
  have hd := hu.hasDerivWithinAt_hm1 hT₀.le ⟨le_rfl, hT₀.le⟩
  have hd0 : HasDerivWithinAt
      (fun s => inclusionVec (by linarith [show (3 : ℝ) ≤ m by exact_mod_cast hm] :
        ((m : ℝ) - 1) ≤ m) (u s)) 0 (Icc 0 T₀) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Icc 0 T₀) _).congr
      (fun s hs => by rw [hconst s hs]) (by rw [hu.init_eq])
  have huniq : -lerayConvHm m hm (u 0) (u 0) = 0 := by
    have h := congrArg (fun L : ℝ →L[ℝ] PeriodicSobolevVec 3 ((m : ℝ) - 1) => L 1)
      ((uniqueDiffOn_Icc hT₀ 0 ⟨le_rfl, hT₀.le⟩).eq hd hd0)
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, zero_apply] using h
  rw [hu.init_eq, neg_eq_zero] at huniq
  exact hne huniq

end

end TruthMines.Core.Analysis.FluidKinetic.Euler
