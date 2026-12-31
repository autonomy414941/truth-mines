/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ShellAndSymmetry
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/-!
# Tubular unit three-sphere in the prescribed Cartesian coordinates

The radius, rays, gradient and effective Hopf circle action below use precisely the
coordinates of the frozen all-spin Myers–Perry statement.
-/

@[expose] public noncomputable section

open Set Matrix Finset Filter TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Topology Real

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

def mpRhoSq (X : E4) : ℝ := ∑ a : I4, (X a)^2

def mpRho (X : E4) : ℝ := Real.sqrt (mpRhoSq X)

def mpRadius (X : E4) : ℝ := mpRho X - 1

def mpShellDomain (r₀ : ℝ) : Set E4 := {X | 1-r₀ < mpRho X ∧ mpRho X < 1+r₀}

def mpRot (θ : ℝ) (X : E4) : E4 :=
  ![Real.cos θ * X 0 - Real.sin θ * X 1,
    Real.sin θ * X 0 + Real.cos θ * X 1,
    Real.cos θ * X 2 - Real.sin θ * X 3,
    Real.sin θ * X 2 + Real.cos θ * X 3]

lemma mpRhoSq_nonneg (X : E4) : 0 ≤ mpRhoSq X := sum_nonneg fun _ _ => sq_nonneg _

lemma mpRho_sq (X : E4) : mpRho X ^ 2 = mpRhoSq X :=
  Real.sq_sqrt (mpRhoSq_nonneg X)

lemma mpRho_nonneg (X : E4) : 0 ≤ mpRho X := Real.sqrt_nonneg _

lemma mpRho_smul (c : ℝ) (X : E4) (hc : 0 ≤ c) : mpRho (c • X) = c * mpRho X := by
  have he : mpRhoSq (c • X) = c^2 * mpRhoSq X := by
    simp only [mpRhoSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  unfold mpRho
  rw [he, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

lemma mpRhoSq_smooth : ContDiff ℝ ∞ mpRhoSq := by
  unfold mpRhoSq
  fun_prop

lemma mpRho_continuous : Continuous mpRho := Real.continuous_sqrt.comp mpRhoSq_smooth.continuous

lemma mpShellDomain_open (r₀ : ℝ) : IsOpen (mpShellDomain r₀) :=
  (isOpen_lt continuous_const mpRho_continuous).inter (isOpen_lt mpRho_continuous continuous_const)

lemma mpRho_pos_of_mem {r₀ : ℝ} {X : E4} (hr : r₀ < 1) (hX : X ∈ mpShellDomain r₀) :
    0 < mpRho X := lt_trans (by linarith) hX.1

lemma mpRadius_smooth {r₀ : ℝ} (hr : r₀ < 1) : ContDiffOn ℝ ∞ mpRadius (mpShellDomain r₀) := by
  unfold mpRadius mpRho
  apply ContDiffOn.sub _ contDiffOn_const
  apply mpRhoSq_smooth.contDiffOn.sqrt
  intro X hX h0
  have h := mpRho_pos_of_mem hr hX
  simp only [mpRho, h0, Real.sqrt_zero, lt_irrefl] at h

lemma mpRadius_partial {X : E4} (hx : 0 < mpRho X) (i : I4) :
    D4 i mpRadius X = X i / mpRho X := by
  have hp (j : I4) := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : I4 => ℝ) j X
  have hs : 0 < mpRhoSq X := Real.sqrt_pos.mp hx
  have hd := HasFDerivAt.fun_sum (u := Finset.univ)
    (A := fun (j : I4) (Y : E4) => Y j ^ 2) (fun j _ => (hp j).pow 2)
  unfold D4 Coordinate.partialAlong mpRadius mpRho mpRhoSq
  rw [((hd.sqrt hs.ne').sub_const 1).fderiv]
  simp only [_root_.smul_apply, smul_eq_mul, Fin.sum_univ_four]
  fin_cases i <;> norm_num [e4, Pi.single_apply, mpRho, mpRhoSq, Fin.sum_univ_four] <;> ring

lemma mpGrad (r₀ : ℝ) (hr : r₀ < 1) {X : E4} (hX : X ∈ mpShellDomain r₀) :
    (fun a => D4 a mpRadius X) = (mpRho X)⁻¹ • X := by
  funext a
  rw [mpRadius_partial (mpRho_pos_of_mem hr hX)]
  simp [div_eq_mul_inv, mul_comm]

lemma mpGrad_unit (r₀ : ℝ) (hr : r₀ < 1) {X : E4} (hX : X ∈ mpShellDomain r₀) :
    dot4 (fun a => D4 a mpRadius X) (fun a => D4 a mpRadius X) = 1 := by
  have hx := mpRho_pos_of_mem hr hX
  unfold dot4
  simp_rw [mpRadius_partial hx, ← pow_two, div_pow]
  rw [← Finset.sum_div]
  change mpRhoSq X / mpRho X ^ 2 = 1
  rw [← mpRho_sq, div_self (pow_ne_zero _ hx.ne')]

lemma mpSection_eq (r₀ : ℝ) (hr : 0 < r₀) :
    {X ∈ mpShellDomain r₀ | mpRadius X = 0} = {X : E4 | mpRho X = 1} := by
  ext X
  simp only [Set.mem_ofPred_eq, mpRadius, sub_eq_zero, mpShellDomain]
  exact ⟨fun h => h.2, fun h => ⟨⟨by linarith, by linarith⟩, h⟩⟩

lemma mpSection_image :
    {X : E4 | mpRho X = 1} =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I4 => ℝ)) ''
        Metric.sphere (0 : EuclideanSpace ℝ I4) 1 := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : I4 => ℝ)
  have hnorm (x : EuclideanSpace ℝ I4) : mpRho (L x) = ‖x‖ := by
    unfold mpRho mpRhoSq
    rw [EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [L, Real.norm_eq_abs, sq_abs]
  ext X
  constructor
  · intro h
    refine ⟨L.symm X, ?_, L.apply_symm_apply X⟩
    rw [Metric.mem_sphere, dist_zero_right, ← hnorm, L.apply_symm_apply]
    exact h
  · rintro ⟨Y, hY, rfl⟩
    rw [Set.mem_ofPred_eq, hnorm]
    simpa [Metric.mem_sphere, dist_zero_right] using hY

lemma mpSection_compact (r₀ : ℝ) (hr : 0 < r₀) :
    IsCompact {X ∈ mpShellDomain r₀ | mpRadius X = 0} := by
  rw [mpSection_eq r₀ hr, mpSection_image]
  exact (isCompact_sphere _ _).image (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I4 => ℝ)).continuous

lemma mpSection_connected (r₀ : ℝ) (hr : 0 < r₀) :
    IsConnected {X ∈ mpShellDomain r₀ | mpRadius X = 0} := by
  rw [mpSection_eq r₀ hr, mpSection_image]
  have hdim : 1 < Module.rank ℝ (EuclideanSpace ℝ I4) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    simp
  exact (isConnected_sphere hdim (0 : EuclideanSpace ℝ I4) (by norm_num : (0:ℝ) ≤ 1)).image _
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I4 => ℝ)).continuous.continuousOn

lemma mpRho_rot (θ : ℝ) (X : E4) : mpRho (mpRot θ X) = mpRho X := by
  unfold mpRho
  congr 1
  simp only [mpRhoSq, Fin.sum_univ_four, mpRot, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  linear_combination (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2) * Real.cos_sq_add_sin_sq θ

lemma mpRot_smooth : ContDiff ℝ ∞ (fun p : ℝ × E4 => mpRot p.1 p.2) := by
  unfold mpRot
  apply contDiff_pi.2
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun p : ℝ × E4 => Real.cos p.1*p.2 0-Real.sin p.1*p.2 1)
    fun_prop
  · change ContDiff ℝ ∞ (fun p : ℝ × E4 => Real.sin p.1*p.2 0+Real.cos p.1*p.2 1)
    fun_prop
  · change ContDiff ℝ ∞ (fun p : ℝ × E4 => Real.cos p.1*p.2 2-Real.sin p.1*p.2 3)
    fun_prop
  · change ContDiff ℝ ∞ (fun p : ℝ × E4 => Real.sin p.1*p.2 2+Real.cos p.1*p.2 3)
    fun_prop

lemma mpRot_zero (X : E4) : mpRot 0 X = X := by
  ext i
  fin_cases i <;> simp [mpRot]

lemma mpRot_add (θ φ : ℝ) (X : E4) : mpRot (θ+φ) X = mpRot θ (mpRot φ X) := by
  ext i
  fin_cases i <;> simp [mpRot, Real.cos_add, Real.sin_add] <;> ring

lemma mpRot_period (X : E4) : mpRot (2*Real.pi) X = X := by
  ext i
  fin_cases i <;> simp [mpRot, Real.cos_two_pi, Real.sin_two_pi]

def mpShell (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₁ : r₀ < 1) : HorizonShell4 where
  U_shell := mpShellDomain r₀
  r₀ := r₀
  r_fn := mpRadius
  rotFlow := mpRot
  isOpen_shell := mpShellDomain_open _
  rad_pos := hr₀
  smooth_r := mpRadius_smooth hr₁
  r_bounds := by
    intro X hX
    exact abs_lt.mpr ⟨by unfold mpRadius; linarith [hX.1], by unfold mpRadius; linarith [hX.2]⟩
  eikonal := fun X hX => mpGrad_unit r₀ hr₁ hX
  ray_mem := by
    intro q hq hq0 r hr
    have hρ : mpRho q = 1 := sub_eq_zero.mp hq0
    have hgrad : (fun a => D4 a mpRadius q) = q := by rw [mpGrad r₀ hr₁ hq, hρ, inv_one, one_smul]
    have he : q+r • q = (1+r) • q := by rw [add_smul, one_smul]
    have hb := abs_lt.mp hr
    rw [hgrad, he]
    change 1-r₀ < mpRho ((1+r) • q) ∧ _
    rw [mpRho_smul _ _ (by linarith [hb.1]), hρ, mul_one]
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  ray_r_fn := by
    intro q hq hq0 r hr
    have hρ : mpRho q = 1 := sub_eq_zero.mp hq0
    have hgrad : (fun a => D4 a mpRadius q) = q := by rw [mpGrad r₀ hr₁ hq, hρ, inv_one, one_smul]
    have he : q+r • q = (1+r) • q := by rw [add_smul, one_smul]
    have hb := abs_lt.mp hr
    rw [hgrad, he, mpRadius, mpRho_smul _ _ (by linarith [hb.1]), hρ, mul_one]
    ring
  retract_eq := by
    intro X hX
    have hx := mpRho_pos_of_mem hr₁ hX
    dsimp
    rw [mpGrad r₀ hr₁ hX]
    let q := X - mpRadius X • ((mpRho X)⁻¹ • X)
    have hq : q = (mpRho X)⁻¹ • X := by
      ext a
      simp only [q, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mpRadius]
      field_simp [hx.ne']
      ring
    change q ∈ mpShellDomain r₀ ∧ mpRadius q = 0 ∧ _
    have hρ : mpRho q = 1 := by rw [hq, mpRho_smul _ _ (inv_nonneg.mpr hx.le), inv_mul_cancel₀ hx.ne']
    have hqm : q ∈ mpShellDomain r₀ := ⟨by linarith, by linarith⟩
    refine ⟨hqm, sub_eq_zero.mpr hρ, ?_⟩
    change q+mpRadius X • (fun a => D4 a mpRadius q) = X
    rw [mpGrad r₀ hr₁ hqm, hρ, inv_one, one_smul, hq]
    ext a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mpRadius]
    field_simp [hx.ne']
    ring
  compact_section := mpSection_compact r₀ hr₀
  connected_section := mpSection_connected r₀ hr₀
  smooth_rot := mpRot_smooth.contDiffOn
  rot_mapsTo := by intro θ X hX; change 1-r₀ < mpRho (mpRot θ X) ∧ _; rwa [mpRho_rot]
  rot_zero := fun X _ => mpRot_zero X
  rot_add := fun θ φ X _ => mpRot_add θ φ X
  rot_period := fun X _ => mpRot_period X
  rot_effective := by
    intro θ hθ
    let q : E4 := ![1,0,0,0]
    have hρ : mpRho q = 1 := by norm_num [q, mpRho, mpRhoSq, Fin.sum_univ_four]
    refine ⟨q, ⟨by linarith, by linarith⟩, sub_eq_zero.mpr hρ, ?_⟩
    intro he
    have hc : Real.cos θ = 1 := by simpa [q, mpRot] using congrFun he 0
    have h0 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hθ.1, Real.pi_pos]) hθ.2).1 hc
    exact hθ.1.ne' h0
  rot_preserves_r := by intro θ X _; simp [mpRadius, mpRho_rot]

lemma mpRho_proj4 (x : E) : mpRho (proj4 x) = rho4 x := by
  simp only [mpRho, mpRhoSq, rho4, proj4, Fin.sum_univ_four]
  rfl

lemma mpShell_collar {r₀ : ℝ} (h₀ : 0 < r₀) (h₁ : r₀ < 1) {ε : ℝ} (hε : ε ≤ r₀) :
    (mpShell r₀ h₀ h₁).collar ε = mpCollar ε := by
  ext x
  simp only [HorizonShell4.collar, mpShell, mpRadius, mpRho_proj4, mpShellDomain, mpCollar,
    Set.mem_ofPred_eq, abs_lt]
  constructor
  · rintro ⟨_, hl, hu⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl, hu⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma mpShell_horizon {r₀ : ℝ} (h₀ : 0 < r₀) (h₁ : r₀ < 1) :
    (mpShell r₀ h₀ h₁).horizon = mpHorizon := by
  ext x
  simp only [HorizonShell4.horizon, mpShell, mpRadius, mpShellDomain, mpRho_proj4,
    mpHorizon, Set.mem_ofPred_eq, sub_eq_zero]
  exact ⟨fun h => h.2, fun h => ⟨⟨by linarith, by linarith⟩, h⟩⟩

lemma mpShell_flow5 {r₀ : ℝ} (h₀ : 0 < r₀) (h₁ : r₀ < 1) (θ : ℝ) :
    (mpShell r₀ h₀ h₁).rotFlow5 θ = hopfFlow θ := by
  funext x
  ext i
  fin_cases i <;> rfl

lemma mpShell_stationary {r₀ : ℝ} (h₀ : 0 < r₀) (h₁ : r₀ < 1) (Ω s : ℝ) :
    (mpShell r₀ h₀ h₁).stationaryFlow Ω s = mpStationaryFlow Ω s := by
  funext x
  ext i
  fin_cases i <;> rfl

lemma mpShell_radialDir {r₀ : ℝ} (h₀ : 0 < r₀) (h₁ : r₀ < 1) {x : E}
    (hx : proj4 x ∈ mpShellDomain r₀) :
    (mpShell r₀ h₀ h₁).radialDir x = mpRadialDir x := by
  ext i
  refine Fin.cases ?_ (fun a => ?_) i
  · rfl
  · simp only [HorizonShell4.radialDir, HorizonShell4.gradR, mpShell, embed4, Fin.cases_succ,
      mpRadialDir, Fin.succ_ne_zero, ite_false, mpRadius_partial (mpRho_pos_of_mem h₁ hx),
      mpRho_proj4, proj4]

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
