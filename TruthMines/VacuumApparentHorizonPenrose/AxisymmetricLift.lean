module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import TruthMines.VacuumApparentHorizonPenrose.ConformalGeometry
public import TruthMines.VacuumApparentHorizonPenrose.MaximumPrinciple

/-!
# Isotropic coordinates and the vacuum constraint identities

Given a smooth radial profile bounded below by a positive constant and growing
at most linearly, construct the isotropic coordinate and its smooth inverse.
For the five-state ODE, the six Cartesian tensor terms are smooth at the
axis. This file proves the Hamiltonian and momentum constraints and the
derivative of the modified mass. Surface formulas and the two asymptotic
ends are treated in `AxisymmetricSurfaceAndAF`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Measure Matrix Set
open scoped ContDiff ENNReal Real Topology

namespace TruthMines.VacuumApparentHorizonPenrose

open TruthMines.VacuumTrappedSurfaces

/-! ### 1. Isotropic coordinate bijection `isoRadiusOfRho` and `isoRhoOfRadius` -/

/-- Logarithmic isotropic coordinate `∫_0^ρ (r s)⁻¹ ds`. -/
def isoLogU (r : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..ρ, (r s)⁻¹

/-- Isotropic Euclidean radius `u(ρ) = c_scale * exp (∫_0^ρ (r s)⁻¹ ds)` with scale `c_scale > 0`. -/
def isoRadiusOfRho (c_scale : ℝ) (r : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  c_scale * Real.exp (isoLogU r ρ)

/-- Inverse isotropic radial profile `ρ(u)` on `u ∈ (0, ∞)`. -/
def isoRhoOfRadius (c_scale : ℝ) (r : ℝ → ℝ) (u : ℝ) : ℝ :=
  Function.invFun (isoRadiusOfRho c_scale r) u

/-- Bundle of regularity, positivity, and linear-growth hypotheses on `r : ℝ → ℝ` ensuring that
`isoRadiusOfRho c_scale r` is a smooth `C^∞` orientation-preserving diffeomorphism `ℝ ≃ (0, ∞)`. -/
structure IsAdmissibleRadialProfile (r : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) r
  exists_floor : ∃ r_floor : ℝ, 0 < r_floor ∧ ∀ ρ : ℝ, r_floor ≤ r ρ
  exists_linear_upper : ∃ A B_lin : ℝ, 0 < A ∧ 0 < B_lin ∧ ∀ ρ : ℝ, r ρ ≤ A + B_lin * |ρ|

lemma IsAdmissibleRadialProfile.pos {r : ℝ → ℝ} (hr : IsAdmissibleRadialProfile r) (ρ : ℝ) :
    0 < r ρ := by
  obtain ⟨r_floor, hpos, hle⟩ := hr.exists_floor
  exact lt_of_lt_of_le hpos (hle ρ)

lemma IsAdmissibleRadialProfile.ne_zero {r : ℝ → ℝ} (hr : IsAdmissibleRadialProfile r) (ρ : ℝ) :
    r ρ ≠ 0 :=
  (hr.pos ρ).ne'

lemma contDiff_inv_radialProfile {r : ℝ → ℝ} (hr : IsAdmissibleRadialProfile r) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (r s)⁻¹) :=
  hr.smooth.inv fun s => hr.ne_zero s

lemma hasDerivAt_isoLogU {r : ℝ → ℝ} (hr : IsAdmissibleRadialProfile r) (ρ : ℝ) :
    HasDerivAt (isoLogU r) ((r ρ)⁻¹) ρ := by
  have hcont : Continuous (fun s : ℝ => (r s)⁻¹) := (contDiff_inv_radialProfile hr).continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 ρ)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 ρ))
    hcont.continuousAt

lemma contDiff_isoLogU {r : ℝ → ℝ} (hr : IsAdmissibleRadialProfile r) :
    ContDiff ℝ (⊤ : ℕ∞) (isoLogU r) := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero =>
    have hd : Differentiable ℝ (isoLogU r) := fun ρ => (hasDerivAt_isoLogU hr ρ).differentiableAt
    exact contDiff_zero.mpr hd.continuous
  | succ n _ =>
    have hderiv_eq : deriv (isoLogU r) = fun s => (r s)⁻¹ :=
      funext fun ρ => (hasDerivAt_isoLogU hr ρ).deriv
    have hdiff : Differentiable ℝ (isoLogU r) := fun ρ => (hasDerivAt_isoLogU hr ρ).differentiableAt
    have hcd : ContDiff ℝ ((n : ℕ) + 1 : WithTop ℕ∞) (isoLogU r) := by
      rw [contDiff_succ_iff_deriv]
      refine ⟨hdiff, fun h => by simp at h, ?_⟩
      rw [hderiv_eq]
      exact (contDiff_inv_radialProfile hr).of_le (by simp)
    exact_mod_cast hcd

lemma isoRadiusOfRho_pos {c_scale : ℝ} (hc : 0 < c_scale) (r : ℝ → ℝ) (ρ : ℝ) :
    0 < isoRadiusOfRho c_scale r ρ :=
  mul_pos hc (Real.exp_pos _)

lemma hasDerivAt_isoRadiusOfRho {c_scale : ℝ} {r : ℝ → ℝ}
    (hr : IsAdmissibleRadialProfile r) (ρ : ℝ) :
    HasDerivAt (isoRadiusOfRho c_scale r) (isoRadiusOfRho c_scale r ρ / r ρ) ρ := by
  unfold isoRadiusOfRho
  have h1 := ((hasDerivAt_isoLogU hr ρ).exp).const_mul c_scale
  convert h1 using 1
  ring

lemma contDiff_isoRadiusOfRho (c_scale : ℝ) {r : ℝ → ℝ} (hr : IsAdmissibleRadialProfile r) :
    ContDiff ℝ (⊤ : ℕ∞) (isoRadiusOfRho c_scale r) :=
  contDiff_const.mul (contDiff_isoLogU hr).exp

lemma strictMono_isoRadiusOfRho {c_scale : ℝ} (hc : 0 < c_scale) {r : ℝ → ℝ}
    (hr : IsAdmissibleRadialProfile r) :
    StrictMono (isoRadiusOfRho c_scale r) := by
  apply strictMono_of_deriv_pos
  intro ρ
  rw [(hasDerivAt_isoRadiusOfRho hr ρ).deriv]
  exact div_pos (isoRadiusOfRho_pos hc r ρ) (hr.pos ρ)

private lemma tendsto_isoLogU_atTop {r : ℝ → ℝ} (hr : IsAdmissibleRadialProfile r) :
    Tendsto (isoLogU r) atTop atTop := by
  obtain ⟨A, B_lin, hA, hB, hlin⟩ := hr.exists_linear_upper
  have hcont_inv : Continuous (fun s : ℝ => (r s)⁻¹) := (contDiff_inv_radialProfile hr).continuous
  let g : ℝ → ℝ := fun ρ => B_lin⁻¹ * (Real.log (A + B_lin * ρ) - Real.log A)
  have hg_tend : Tendsto g atTop atTop := by
    have h1 : Tendsto (fun ρ : ℝ => A + B_lin * ρ) atTop atTop :=
      Filter.tendsto_atTop_add_const_left atTop A (Tendsto.const_mul_atTop hB tendsto_id)
    have h2 : Tendsto (fun ρ : ℝ => Real.log (A + B_lin * ρ) - Real.log A) atTop atTop :=
      Filter.tendsto_atTop_add_const_right atTop (-Real.log A) (Real.tendsto_log_atTop.comp h1)
    exact Tendsto.const_mul_atTop (inv_pos.mpr hB) h2
  refine tendsto_atTop_mono' atTop ?_ hg_tend
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with ρ hρ
  have hd_antideriv : ∀ s ∈ uIcc (0 : ℝ) ρ,
      HasDerivAt g ((A + B_lin * s)⁻¹) s := by
    intro s hs
    rw [uIcc_of_le hρ] at hs
    have hpos : 0 < A + B_lin * s := by nlinarith [hs.1]
    have hlin_d : HasDerivAt (fun t : ℝ => A + B_lin * t) B_lin s := by
      simpa using ((hasDerivAt_id s).const_mul B_lin).const_add A
    have hlog_d : HasDerivAt (fun t : ℝ => Real.log (A + B_lin * t) - Real.log A)
        (B_lin / (A + B_lin * s)) s := by
      simpa using (hlin_d.log hpos.ne').sub_const (Real.log A)
    have hmul := hlog_d.const_mul B_lin⁻¹
    convert hmul using 1
    field_simp [hB.ne', hpos.ne']
  have hcont_lo : ContinuousOn (fun s : ℝ => (A + B_lin * s)⁻¹) (Icc 0 ρ) :=
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).inv₀
      fun s hs => by dsimp; nlinarith [hs.1]
  have hint_lo : ∫ s in (0 : ℝ)..ρ, (A + B_lin * s)⁻¹ = g ρ - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd_antideriv
      (hcont_lo.intervalIntegrable_of_Icc hρ)
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero] at hint_lo
  rw [← hint_lo]
  unfold isoLogU
  refine intervalIntegral.integral_mono_on hρ
    (hcont_lo.intervalIntegrable_of_Icc hρ)
    (hcont_inv.intervalIntegrable 0 ρ) fun s hs => ?_
  have hs_nn : 0 ≤ s := hs.1
  have hpos_r : 0 < r s := hr.pos s
  have hle_r : r s ≤ A + B_lin * s := by
    simpa [abs_of_nonneg hs_nn] using hlin s
  exact inv_anti₀ hpos_r hle_r

private lemma tendsto_isoLogU_atBot {r : ℝ → ℝ} (hr : IsAdmissibleRadialProfile r) :
    Tendsto (isoLogU r) atBot atBot := by
  obtain ⟨A, B_lin, hA, hB, hlin⟩ := hr.exists_linear_upper
  have hcont_inv : Continuous (fun s : ℝ => (r s)⁻¹) := (contDiff_inv_radialProfile hr).continuous
  let g : ℝ → ℝ := fun t => B_lin⁻¹ * (Real.log (A + B_lin * t) - Real.log A)
  have hg_tend : Tendsto (fun ρ : ℝ => -g (-ρ)) atBot atBot := by
    have h1 : Tendsto (fun t : ℝ => A + B_lin * t) atTop atTop :=
      Filter.tendsto_atTop_add_const_left atTop A (Tendsto.const_mul_atTop hB tendsto_id)
    have h2 : Tendsto g atTop atTop :=
      Tendsto.const_mul_atTop (inv_pos.mpr hB)
        (Filter.tendsto_atTop_add_const_right atTop (-Real.log A) (Real.tendsto_log_atTop.comp h1))
    exact Filter.tendsto_neg_atTop_atBot.comp (h2.comp Filter.tendsto_neg_atBot_atTop)
  refine tendsto_atBot_mono' atBot ?_ hg_tend
  filter_upwards [eventually_le_atBot (0 : ℝ)] with ρ hρ
  have hneg_nn : 0 ≤ -ρ := by linarith
  let h_ant : ℝ → ℝ := fun s => -B_lin⁻¹ * Real.log (A - B_lin * s)
  have hd_ant : ∀ s ∈ uIcc ρ (0 : ℝ), HasDerivAt h_ant ((A - B_lin * s)⁻¹) s := by
    intro s hs
    rw [uIcc_of_le hρ] at hs
    have hpos : 0 < A - B_lin * s := by nlinarith [hs.2]
    have hlin_d : HasDerivAt (fun t : ℝ => A - B_lin * t) (-B_lin) s := by
      simpa using ((hasDerivAt_id s).const_mul B_lin).const_sub A
    have hlog_d := (hlin_d.log hpos.ne').const_mul (-B_lin⁻¹)
    convert hlog_d using 1
    field_simp [hB.ne', hpos.ne']
  have hcont_lo : ContinuousOn (fun s : ℝ => (A - B_lin * s)⁻¹) (Icc ρ 0) :=
    (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).inv₀
      fun s hs => by dsimp; nlinarith [hs.2]
  have hint_lo : ∫ s in ρ..(0 : ℝ), (A - B_lin * s)⁻¹ = h_ant 0 - h_ant ρ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd_ant
      (hcont_lo.intervalIntegrable_of_Icc hρ)
  have hval : h_ant 0 - h_ant ρ = g (-ρ) := by
    dsimp [h_ant, g]; ring_nf
  rw [hval] at hint_lo
  have hmono : ∫ s in ρ..(0 : ℝ), (A - B_lin * s)⁻¹ ≤ ∫ s in ρ..(0 : ℝ), (r s)⁻¹ := by
    refine intervalIntegral.integral_mono_on hρ
      (hcont_lo.intervalIntegrable_of_Icc hρ)
      (hcont_inv.intervalIntegrable ρ 0) fun s hs => ?_
    have hs_np : s ≤ 0 := hs.2
    have hle_r : r s ≤ A - B_lin * s := by
      have habs : |s| = -s := abs_of_nonpos hs_np
      have := hlin s
      rw [habs] at this
      linarith
    exact inv_anti₀ (hr.pos s) hle_r
  unfold isoLogU
  rw [intervalIntegral.integral_symm ρ 0]
  linarith

lemma tendsto_isoRadiusOfRho_atTop {c_scale : ℝ} (hc : 0 < c_scale) {r : ℝ → ℝ}
    (hr : IsAdmissibleRadialProfile r) :
    Tendsto (isoRadiusOfRho c_scale r) atTop atTop :=
  Tendsto.const_mul_atTop hc (Real.tendsto_exp_atTop.comp (tendsto_isoLogU_atTop hr))

lemma tendsto_isoRadiusOfRho_atBot {c_scale : ℝ} {r : ℝ → ℝ}
    (hr : IsAdmissibleRadialProfile r) :
    Tendsto (isoRadiusOfRho c_scale r) atBot (𝓝 0) := by
  unfold isoRadiusOfRho
  simpa using (Real.tendsto_exp_atBot.comp (tendsto_isoLogU_atBot hr)).const_mul c_scale

lemma exists_isoRadiusOfRho_eq {c_scale : ℝ} (hc : 0 < c_scale) {r : ℝ → ℝ}
    (hr : IsAdmissibleRadialProfile r) {u : ℝ} (hu : 0 < u) :
    ∃ ρ : ℝ, isoRadiusOfRho c_scale r ρ = u := by
  have hbot : ∀ᶠ ρ in atBot, isoRadiusOfRho c_scale r ρ < u :=
    (tendsto_isoRadiusOfRho_atBot hr).eventually (gt_mem_nhds hu)
  have htop : ∀ᶠ ρ in atTop, u < isoRadiusOfRho c_scale r ρ :=
    (tendsto_isoRadiusOfRho_atTop hc hr).eventually (eventually_gt_atTop u)
  obtain ⟨ρ₁, hρ₁⟩ := hbot.exists
  obtain ⟨ρ₂, hρ₂⟩ := (htop.and (eventually_ge_atTop ρ₁)).exists
  have hcont : ContinuousOn (isoRadiusOfRho c_scale r) (Icc ρ₁ ρ₂) :=
    (contDiff_isoRadiusOfRho c_scale hr).continuous.continuousOn
  have hu_mem : u ∈ Icc (isoRadiusOfRho c_scale r ρ₁) (isoRadiusOfRho c_scale r ρ₂) :=
    ⟨hρ₁.le, hρ₂.1.le⟩
  obtain ⟨ρ, _, hρ_eq⟩ := intermediate_value_Icc hρ₂.2 hcont hu_mem
  exact ⟨ρ, hρ_eq⟩

lemma isoRhoOfRadius_isoRadiusOfRho {c_scale : ℝ} (hc : 0 < c_scale) {r : ℝ → ℝ}
    (hr : IsAdmissibleRadialProfile r) (ρ : ℝ) :
    isoRhoOfRadius c_scale r (isoRadiusOfRho c_scale r ρ) = ρ :=
  Function.leftInverse_invFun (strictMono_isoRadiusOfRho hc hr).injective ρ

lemma isoRadiusOfRho_isoRhoOfRadius {c_scale : ℝ} (hc : 0 < c_scale) {r : ℝ → ℝ}
    (hr : IsAdmissibleRadialProfile r) {u : ℝ} (hu : 0 < u) :
    isoRadiusOfRho c_scale r (isoRhoOfRadius c_scale r u) = u := by
  obtain ⟨ρ, rfl⟩ := exists_isoRadiusOfRho_eq hc hr hu
  rw [isoRhoOfRadius_isoRadiusOfRho hc hr ρ]

lemma strictMonoOn_isoRhoOfRadius {c_scale : ℝ} (hc : 0 < c_scale) {r : ℝ → ℝ}
    (hr : IsAdmissibleRadialProfile r) :
    StrictMonoOn (isoRhoOfRadius c_scale r) (Ioi 0) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  by_contra hge
  push Not at hge
  have hle := (strictMono_isoRadiusOfRho hc hr).monotone hge
  rw [isoRadiusOfRho_isoRhoOfRadius hc hr hu₁, isoRadiusOfRho_isoRhoOfRadius hc hr hu₂] at hle
  exact not_lt_of_ge hle hlt

lemma continuousAt_isoRhoOfRadius {c_scale : ℝ} (hc : 0 < c_scale) {r : ℝ → ℝ}
    (hr : IsAdmissibleRadialProfile r) {u₀ : ℝ} (hu₀ : 0 < u₀) :
    ContinuousAt (isoRhoOfRadius c_scale r) u₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let ρ₀ := isoRhoOfRadius c_scale r u₀
  let u_lo := isoRadiusOfRho c_scale r (ρ₀ - ε / 2)
  let u_hi := isoRadiusOfRho c_scale r (ρ₀ + ε / 2)
  have hu_lo_pos : 0 < u_lo := isoRadiusOfRho_pos hc r _
  have hu_lo_lt : u_lo < u₀ := by
    calc u_lo < isoRadiusOfRho c_scale r ρ₀ :=
          strictMono_isoRadiusOfRho hc hr (by linarith)
      _ = u₀ := isoRadiusOfRho_isoRhoOfRadius hc hr hu₀
  have hu_hi_gt : u₀ < u_hi := by
    calc u₀ = isoRadiusOfRho c_scale r ρ₀ :=
          (isoRadiusOfRho_isoRhoOfRadius hc hr hu₀).symm
      _ < u_hi := strictMono_isoRadiusOfRho hc hr (by linarith)
  refine ⟨min (u₀ - u_lo) (u_hi - u₀), lt_min (by linarith) (by linarith), fun u hu => ?_⟩
  rw [Real.dist_eq] at hu ⊢
  have hu_gt : u_lo < u := by linarith [(abs_lt.mp hu).1, min_le_left (u₀ - u_lo) (u_hi - u₀)]
  have hu_lt : u < u_hi := by linarith [(abs_lt.mp hu).2, min_le_right (u₀ - u_lo) (u_hi - u₀)]
  have hu_pos : 0 < u := lt_trans hu_lo_pos hu_gt
  have h1 : ρ₀ - ε / 2 < isoRhoOfRadius c_scale r u := by
    calc ρ₀ - ε / 2 = isoRhoOfRadius c_scale r u_lo :=
          (isoRhoOfRadius_isoRadiusOfRho hc hr _).symm
      _ < isoRhoOfRadius c_scale r u :=
          strictMonoOn_isoRhoOfRadius hc hr hu_lo_pos hu_pos hu_gt
  have h2 : isoRhoOfRadius c_scale r u < ρ₀ + ε / 2 := by
    calc isoRhoOfRadius c_scale r u < isoRhoOfRadius c_scale r u_hi :=
          strictMonoOn_isoRhoOfRadius hc hr hu_pos (lt_trans hu₀ hu_hi_gt) hu_lt
      _ = ρ₀ + ε / 2 := isoRhoOfRadius_isoRadiusOfRho hc hr _
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

lemma hasDerivAt_isoRhoOfRadius {c_scale : ℝ} (hc : 0 < c_scale) {r : ℝ → ℝ}
    (hr : IsAdmissibleRadialProfile r) {u₀ : ℝ} (hu₀ : 0 < u₀) :
    HasDerivAt (isoRhoOfRadius c_scale r) (r (isoRhoOfRadius c_scale r u₀) / u₀) u₀ := by
  let ρ₀ := isoRhoOfRadius c_scale r u₀
  have hdf : HasDerivAt (isoRadiusOfRho c_scale r) (u₀ / r ρ₀) ρ₀ := by
    have h := hasDerivAt_isoRadiusOfRho (c_scale := c_scale) hr ρ₀
    rwa [isoRadiusOfRho_isoRhoOfRadius hc hr hu₀] at h
  have hne : u₀ / r ρ₀ ≠ 0 := div_ne_zero hu₀.ne' (hr.ne_zero ρ₀)
  have hev : ∀ᶠ u in 𝓝 u₀, isoRadiusOfRho c_scale r (isoRhoOfRadius c_scale r u) = u := by
    filter_upwards [isOpen_Ioi.mem_nhds hu₀] with u hu
    exact isoRadiusOfRho_isoRhoOfRadius hc hr hu
  have hinv := HasDerivAt.of_local_left_inverse (continuousAt_isoRhoOfRadius hc hr hu₀) hdf hne hev
  have hrew : (u₀ / r ρ₀)⁻¹ = r (isoRhoOfRadius c_scale r u₀) / u₀ := by
    dsimp [ρ₀]; field_simp [hu₀.ne', hr.ne_zero ρ₀]
  rwa [hrew] at hinv

lemma contDiffOn_isoRhoOfRadius {c_scale : ℝ} (hc : 0 < c_scale) {r : ℝ → ℝ}
    (hr : IsAdmissibleRadialProfile r) :
    ContDiffOn ℝ (⊤ : ℕ∞) (isoRhoOfRadius c_scale r) (Ioi 0) := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
    exact contDiffOn_zero.mpr fun u hu =>
      (continuousAt_isoRhoOfRadius hc hr hu).continuousWithinAt
  | succ n ih =>
    have hcd : ContDiffOn ℝ ((n : ℕ) + 1 : WithTop ℕ∞) (isoRhoOfRadius c_scale r) (Ioi 0) := by
      rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun u hu => (hasDerivAt_isoRhoOfRadius hc hr hu).differentiableAt.differentiableWithinAt,
        fun h => by simp at h, ?_⟩
      have heq : Set.EqOn (deriv (isoRhoOfRadius c_scale r))
          (fun u => r (isoRhoOfRadius c_scale r u) / u) (Ioi 0) :=
        fun u hu => (hasDerivAt_isoRhoOfRadius hc hr hu).deriv
      refine ContDiffOn.congr ?_ heq
      have h_num : ContDiffOn ℝ (n : WithTop ℕ∞)
          (fun u => r (isoRhoOfRadius c_scale r u)) (Ioi 0) :=
        (hr.smooth.of_le (by simp)).comp_contDiffOn (by exact_mod_cast ih)
      exact h_num.div contDiffOn_id fun u hu => ne_of_gt hu
    exact_mod_cast hcd

/-! ### 2. Algebraic closure, 6-term Cartesian tensor `axisymmetricK3`, and vacuum constraints -/

/-- Quadratic anisotropy ratio `A₂(B, S) = (S² - 4 B² - 1) / 4`. -/
def axA2 (B S : ℝ) : ℝ :=
  (S ^ 2 - 4 * B ^ 2 - 1) / 4

/-- Normal radial extrinsic curvature baseline `a₀(d, q₀, B, S)`. -/
def axA0 (d q0 B S : ℝ) : ℝ :=
  (-axA2 B S - 1 / 2) * q0 + (B ^ 2 - S ^ 2 / 2) * d

/-- Latitude-independent scalar invariant `J₀(d, q₀, B, S) = (tr_g k)² - |k|_g²`. -/
def axJ0 (d q0 B S : ℝ) : ℝ :=
  2 * B ^ 2 * q0 * (q0 + d) - S ^ 2 * (q0 + d) ^ 2 / 2

/-- Six radial Cartesian tensor coefficients `K₀, …, K₅` of `k_{ij}(x)`. -/
def axK0 (d q0 S : ℝ) : ℝ := (q0 - S * d) / 2
def axK1 (d S : ℝ) : ℝ := (d + S * d) / 2
def axK2 (d q0 B S : ℝ) : ℝ := axA0 d q0 B S - (q0 - S * d) / 2
def axK3 (d B S : ℝ) : ℝ := axA2 B S * d + 2 * B * d + (S * d - d) / 2
def axK4 (d S : ℝ) : ℝ := S * d
def axK5 (d B S : ℝ) : ℝ := -(S * d + B * d)

/-- Isotropic conformal factor `Φ(u) = (r(ρ(u)) / u)²` on `u ∈ (0, ∞)`. -/
def axisymmetricConformalFactor (c_scale : ℝ) (r : ℝ → ℝ) (u : ℝ) : ℝ :=
  (r (isoRhoOfRadius c_scale r u) / u) ^ 2

/-- Conformally flat 3-metric `g_{ij}(x) = (r(ρ(‖x‖)) / ‖x‖)² δ_{ij}` on `ℝ³ \ {0}`. -/
def axisymmetricG3 (c_scale : ℝ) (r : ℝ → ℝ) : Sym2Field3 :=
  conformalMetric3 (axisymmetricConformalFactor c_scale r)

/-- Six-term Cartesian extrinsic curvature `k_{ij}(x)` on `ℝ³ \ {0}`. -/
def axisymmetricK3 (c_scale : ℝ) (r d q0 B S : ℝ → ℝ) : Sym2Field3 :=
  fun x =>
    let ρ := isoRhoOfRadius c_scale r ‖x‖
    let Q := radSqP3 x
    let r0 := r ρ
    let d0 := d ρ
    let q0v := q0 ρ
    let B0 := B ρ
    let S0 := S ρ
    Matrix.of fun i j =>
      (r0 ^ 2 / Q) *
        (axK0 d0 q0v S0 * (if i = j then 1 else 0) +
         axK1 d0 S0 * ((x 2) ^ 2 / Q) * (if i = j then 1 else 0) +
         axK2 d0 q0v B0 S0 * (x i * x j / Q) +
         axK3 d0 B0 S0 * ((x 2) ^ 2 * x i * x j / Q ^ 2) +
         axK4 d0 S0 * ((if i = 2 then 1 else 0) * (if j = 2 then 1 else 0)) +
         axK5 d0 B0 S0 * (x 2 * (x i * (if j = 2 then 1 else 0) +
           x j * (if i = 2 then 1 else 0)) / Q))

/-- Exact 5-state pure-vacuum ODE system on `ρ ∈ ℝ` driven by smooth control profile `S : ℝ → ℝ`. -/
structure SatisfiesAxisymmetricVacuumODE (r rp d q0 B S : ℝ → ℝ) : Prop where
  admissible_r : IsAdmissibleRadialProfile r
  smooth_rp : ContDiff ℝ (⊤ : ℕ∞) rp
  smooth_d : ContDiff ℝ (⊤ : ℕ∞) d
  smooth_q0 : ContDiff ℝ (⊤ : ℕ∞) q0
  smooth_B : ContDiff ℝ (⊤ : ℕ∞) B
  smooth_S : ContDiff ℝ (⊤ : ℕ∞) S
  deriv_r : ∀ ρ : ℝ, HasDerivAt r (rp ρ) ρ
  deriv_rp : ∀ ρ : ℝ, HasDerivAt rp
    ((1 - (rp ρ) ^ 2) / (2 * r ρ) + (r ρ / 4) * axJ0 (d ρ) (q0 ρ) (B ρ) (S ρ)) ρ
  deriv_d : ∀ ρ : ℝ, HasDerivAt d
    ((d ρ / r ρ) * ((-2 * (B ρ) ^ 2 + (S ρ) ^ 2 / 2 - 3 / 2) * rp ρ + 3 * B ρ)) ρ
  deriv_q0 : ∀ ρ : ℝ, HasDerivAt q0
    (((2 * axA0 (d ρ) (q0 ρ) (B ρ) (S ρ) - q0 ρ) * rp ρ - B ρ * d ρ) / r ρ) ρ
  deriv_B : ∀ ρ : ℝ, HasDerivAt B
    (((2 * (B ρ) ^ 3 - B ρ * (S ρ) ^ 2 / 2 - 3 * B ρ / 2) * rp ρ -
      (B ρ) ^ 2 - (S ρ) ^ 2 / 2 - 2 * S ρ - 1 / 2) / r ρ) ρ

private lemma forall_fin3_ax {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := by
  intro i; fin_cases i; exacts [h0, h1, h2]

lemma axisymmetricConformalFactor_pos {c_scale : ℝ} {r : ℝ → ℝ}
    (hr : IsAdmissibleRadialProfile r) {u : ℝ} (hu : 0 < u) :
    0 < axisymmetricConformalFactor c_scale r u := by
  unfold axisymmetricConformalFactor
  exact pow_pos (div_pos (hr.pos _) hu) 2

lemma axisymmetricConformalFactor_norm_eq {c_scale : ℝ} (r : ℝ → ℝ) {x : Vec3} :
    axisymmetricConformalFactor c_scale r ‖x‖ =
      (r (isoRhoOfRadius c_scale r ‖x‖)) ^ 2 / radSqP3 x := by
  unfold axisymmetricConformalFactor
  rw [radSqP3_eq_norm_sq, div_pow]

lemma contDiffOn_axisymmetricConformalFactor {c_scale : ℝ} (hc : 0 < c_scale) {r : ℝ → ℝ}
    (hr : IsAdmissibleRadialProfile r) :
    ContDiffOn ℝ (⊤ : ℕ∞) (axisymmetricConformalFactor c_scale r) (Ioi 0) := by
  unfold axisymmetricConformalFactor
  have h_r : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => r (isoRhoOfRadius c_scale r u)) (Ioi 0) :=
    hr.smooth.comp_contDiffOn (contDiffOn_isoRhoOfRadius hc hr)
  exact (h_r.div contDiffOn_id fun u hu => ne_of_gt hu).pow 2

lemma contDiffAt_axisymmetricConformalFactor {c_scale : ℝ} (hc : 0 < c_scale) {r : ℝ → ℝ}
    (hr : IsAdmissibleRadialProfile r) {n : ℕ∞} {u : ℝ} (hu : 0 < u) :
    ContDiffAt ℝ n (axisymmetricConformalFactor c_scale r) u := by
  have htop : ContDiffAt ℝ (⊤ : ℕ∞) (axisymmetricConformalFactor c_scale r) u :=
    (contDiffOn_axisymmetricConformalFactor hc hr).contDiffAt (isOpen_Ioi.mem_nhds hu)
  exact htop.of_le (by exact_mod_cast (le_top : n ≤ ⊤))

lemma contDiffOn_comp_isoRhoOfRadius_norm {c_scale : ℝ} (hc : 0 < c_scale) {r F : ℝ → ℝ}
    (hr : IsAdmissibleRadialProfile r) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec3 => F (isoRhoOfRadius c_scale r ‖x‖)) puncturedSpace3 :=
  contDiffOn_radial (hF.comp_contDiffOn (contDiffOn_isoRhoOfRadius hc hr))

lemma contDiffOn_axisymmetricG3 {c_scale : ℝ} (hc : 0 < c_scale) {r : ℝ → ℝ}
    (hr : IsAdmissibleRadialProfile r) (i j : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => axisymmetricG3 c_scale r x i j) puncturedSpace3 :=
  contDiffOn_conformalMetric3 (contDiffOn_axisymmetricConformalFactor hc hr) i j

lemma contDiffOn_axisymmetricK3 {c_scale : ℝ} (hc : 0 < c_scale) {r d q0 B S : ℝ → ℝ}
    (hr : IsAdmissibleRadialProfile r)
    (hd : ContDiff ℝ (⊤ : ℕ∞) d) (hq0 : ContDiff ℝ (⊤ : ℕ∞) q0)
    (hB : ContDiff ℝ (⊤ : ℕ∞) B) (hS : ContDiff ℝ (⊤ : ℕ∞) S) (i j : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => axisymmetricK3 c_scale r d q0 B S x i j) puncturedSpace3 := by
  unfold axisymmetricK3 axK0 axK1 axK2 axK3 axK4 axK5 axA0 axA2
  simp only [Matrix.of_apply]
  have hcr := contDiffOn_comp_isoRhoOfRadius_norm hc hr hr.smooth
  have hcd := contDiffOn_comp_isoRhoOfRadius_norm hc hr hd
  have hcq := contDiffOn_comp_isoRhoOfRadius_norm hc hr hq0
  have hcB := contDiffOn_comp_isoRhoOfRadius_norm hc hr hB
  have hcS := contDiffOn_comp_isoRhoOfRadius_norm hc hr hS
  have hcQ : ContDiffOn ℝ (⊤ : ℕ∞) radSqP3 puncturedSpace3 := contDiff_radSqP3.contDiffOn
  have hcQ2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (radSqP3 x) ^ 2) puncturedSpace3 := hcQ.pow 2
  have hQ_ne : ∀ x ∈ puncturedSpace3, radSqP3 x ≠ 0 := fun x hx => (radSqP3_pos hx).ne'
  have hQ2_ne : ∀ x ∈ puncturedSpace3, (radSqP3 x) ^ 2 ≠ 0 :=
    fun x hx => pow_ne_zero 2 (radSqP3_pos hx).ne'
  have hci : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec3 => x i) puncturedSpace3 :=
    (coordCLM3 i).contDiff.contDiffOn
  have hcj : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec3 => x j) puncturedSpace3 :=
    (coordCLM3 j).contDiff.contDiffOn
  have hc2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec3 => x 2) puncturedSpace3 :=
    (coordCLM3 2).contDiff.contDiffOn
  have hK0 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => (q0 (isoRhoOfRadius c_scale r ‖x‖) -
        S (isoRhoOfRadius c_scale r ‖x‖) * d (isoRhoOfRadius c_scale r ‖x‖)) / 2)
      puncturedSpace3 := (hcq.sub (hcS.mul hcd)).div_const 2
  have hK1 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => (d (isoRhoOfRadius c_scale r ‖x‖) +
        S (isoRhoOfRadius c_scale r ‖x‖) * d (isoRhoOfRadius c_scale r ‖x‖)) / 2)
      puncturedSpace3 := (hcd.add (hcS.mul hcd)).div_const 2
  have hA2 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => ((S (isoRhoOfRadius c_scale r ‖x‖)) ^ 2 -
        4 * (B (isoRhoOfRadius c_scale r ‖x‖)) ^ 2 - 1) / 4)
      puncturedSpace3 :=
    (((hcS.pow 2).sub ((contDiffOn_const (c := (4 : ℝ))).mul (hcB.pow 2))).sub
      contDiffOn_const).div_const 4
  have hA0 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => (-(((S (isoRhoOfRadius c_scale r ‖x‖)) ^ 2 -
        4 * (B (isoRhoOfRadius c_scale r ‖x‖)) ^ 2 - 1) / 4) - 1 / 2) *
          q0 (isoRhoOfRadius c_scale r ‖x‖) +
        ((B (isoRhoOfRadius c_scale r ‖x‖)) ^ 2 -
          (S (isoRhoOfRadius c_scale r ‖x‖)) ^ 2 / 2) *
          d (isoRhoOfRadius c_scale r ‖x‖))
      puncturedSpace3 :=
    ((hA2.neg.sub contDiffOn_const).mul hcq).add
      (((hcB.pow 2).sub ((hcS.pow 2).div_const 2)).mul hcd)
  have hK2 := hA0.sub hK0
  have hK3 := ((hA2.mul hcd).add (((contDiffOn_const (c := (2 : ℝ))).mul hcB).mul hcd)).add
    (((hcS.mul hcd).sub hcd).div_const 2)
  have hK4 := hcS.mul hcd
  have hK5 := (hK4.add (hcB.mul hcd)).neg
  have ht0 := hK0.mul (contDiffOn_const (c := if i = j then (1 : ℝ) else 0))
  have ht1 := (hK1.mul ((hc2.pow 2).div hcQ hQ_ne)).mul
    (contDiffOn_const (c := if i = j then (1 : ℝ) else 0))
  have ht2 := hK2.mul ((hci.mul hcj).div hcQ hQ_ne)
  have ht3 := hK3.mul ((((hc2.pow 2).mul hci).mul hcj).div hcQ2 hQ2_ne)
  have ht4 := hK4.mul
    (contDiffOn_const (c := (if i = 2 then (1 : ℝ) else 0) * (if j = 2 then 1 else 0)))
  have ht5 := hK5.mul ((hc2.mul ((hci.mul (contDiffOn_const (c := if j = 2 then (1 : ℝ) else 0))).add
    (hcj.mul (contDiffOn_const (c := if i = 2 then (1 : ℝ) else 0))))).div hcQ hQ_ne)
  exact ((hcr.pow 2).div hcQ hQ_ne).mul (((((ht0.add ht1).add ht2).add ht3).add ht4).add ht5)

lemma axisymmetricK3_isSymm (c_scale : ℝ) (r d q0 B S : ℝ → ℝ) (x : Vec3) :
    (axisymmetricK3 c_scale r d q0 B S x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, axisymmetricK3, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; ring
  · have hji : j ≠ i := fun h => hij h.symm
    simp only [hij, hji, ↓reduceIte]
    ring

lemma hasDerivAt_axisymmetricConformalFactor {c_scale : ℝ} (hc : 0 < c_scale)
    {r rp : ℝ → ℝ} (hr : IsAdmissibleRadialProfile r)
    (hdr : ∀ ρ : ℝ, HasDerivAt r (rp ρ) ρ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (axisymmetricConformalFactor c_scale r)
      (2 * (r (isoRhoOfRadius c_scale r u)) ^ 2 *
        (rp (isoRhoOfRadius c_scale r u) - 1) / u ^ 3) u := by
  let ρ := isoRhoOfRadius c_scale r u
  have hdρ : HasDerivAt (isoRhoOfRadius c_scale r) (r ρ / u) u :=
    hasDerivAt_isoRhoOfRadius hc hr hu
  have hdr_u : HasDerivAt (fun v => r (isoRhoOfRadius c_scale r v)) (rp ρ * (r ρ / u)) u :=
    (hdr ρ).comp u hdρ
  have hdiv : HasDerivAt (fun v => r (isoRhoOfRadius c_scale r v) / v)
      ((rp ρ * (r ρ / u) * u - r ρ * 1) / u ^ 2) u :=
    hdr_u.div (hasDerivAt_id u) hu.ne'
  have hpow := (hdiv.pow 2)
  unfold axisymmetricConformalFactor
  convert hpow using 1
  dsimp [ρ]
  field_simp [hu.ne']

lemma deriv_axisymmetricConformalFactor {c_scale : ℝ} (hc : 0 < c_scale)
    {r rp : ℝ → ℝ} (hr : IsAdmissibleRadialProfile r)
    (hdr : ∀ ρ : ℝ, HasDerivAt r (rp ρ) ρ) {u : ℝ} (hu : 0 < u) :
    deriv (axisymmetricConformalFactor c_scale r) u =
      2 * (r (isoRhoOfRadius c_scale r u)) ^ 2 *
        (rp (isoRhoOfRadius c_scale r u) - 1) / u ^ 3 :=
  (hasDerivAt_axisymmetricConformalFactor hc hr hdr hu).deriv

lemma deriv2_axisymmetricConformalFactor {c_scale : ℝ} (hc : 0 < c_scale)
    {r rp : ℝ → ℝ} (hr : IsAdmissibleRadialProfile r)
    (hdr : ∀ ρ : ℝ, HasDerivAt r (rp ρ) ρ)
    {u rpp0 : ℝ} (hu : 0 < u) (hdrp : HasDerivAt rp rpp0 (isoRhoOfRadius c_scale r u)) :
    deriv (deriv (axisymmetricConformalFactor c_scale r)) u =
      2 * (r (isoRhoOfRadius c_scale r u)) ^ 2 *
        (r (isoRhoOfRadius c_scale r u) * rpp0 +
          2 * (rp (isoRhoOfRadius c_scale r u)) ^ 2 -
          5 * rp (isoRhoOfRadius c_scale r u) + 3) / u ^ 4 := by
  let ρ := isoRhoOfRadius c_scale r u
  have hdρ : HasDerivAt (isoRhoOfRadius c_scale r) (r ρ / u) u :=
    hasDerivAt_isoRhoOfRadius hc hr hu
  have hdr_u : HasDerivAt (fun v => r (isoRhoOfRadius c_scale r v)) (rp ρ * (r ρ / u)) u :=
    (hdr ρ).comp u hdρ
  have hdr2_u : HasDerivAt (fun v => 2 * (r (isoRhoOfRadius c_scale r v)) ^ 2)
      (4 * (r ρ) ^ 2 * rp ρ / u) u := by
    have h1 := (hdr_u.pow 2).const_mul 2
    convert h1 using 1; dsimp [ρ]; field_simp [hu.ne']; ring
  have hdrp_u : HasDerivAt (fun v => rp (isoRhoOfRadius c_scale r v) - 1)
      (rpp0 * (r ρ / u)) u :=
    ((hdrp.comp u hdρ).sub_const 1)
  have hnum : HasDerivAt
      (fun v => (2 * (r (isoRhoOfRadius c_scale r v)) ^ 2) *
        (rp (isoRhoOfRadius c_scale r v) - 1))
      ((4 * (r ρ) ^ 2 * rp ρ / u) * (rp ρ - 1) +
        (2 * (r ρ) ^ 2) * (rpp0 * (r ρ / u))) u :=
    hdr2_u.mul hdrp_u
  have hden : HasDerivAt (fun v : ℝ => v ^ 3) (3 * u ^ 2) u := by
    simpa using (hasDerivAt_pow 3 u)
  have hquot : HasDerivAt
      (fun v => (2 * (r (isoRhoOfRadius c_scale r v)) ^ 2 *
        (rp (isoRhoOfRadius c_scale r v) - 1)) / v ^ 3)
      ((((4 * (r ρ) ^ 2 * rp ρ / u) * (rp ρ - 1) +
          (2 * (r ρ) ^ 2) * (rpp0 * (r ρ / u))) * u ^ 3 -
        (2 * (r ρ) ^ 2 * (rp ρ - 1)) * (3 * u ^ 2)) / ((u ^ 3) ^ 2)) u :=
    hnum.div hden (pow_ne_zero 3 hu.ne')
  have hev : deriv (axisymmetricConformalFactor c_scale r) =ᶠ[𝓝 u]
      fun v => (2 * (r (isoRhoOfRadius c_scale r v)) ^ 2 *
        (rp (isoRhoOfRadius c_scale r v) - 1)) / v ^ 3 := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    exact deriv_axisymmetricConformalFactor hc hr hdr hv
  rw [hev.deriv_eq, hquot.deriv]
  dsimp [ρ]
  field_simp [hu.ne']
  ring

lemma scalarCurvature3_axisymmetricG3 {c_scale : ℝ} (hc : 0 < c_scale)
    {r rp d q0 B S : ℝ → ℝ} (hode : SatisfiesAxisymmetricVacuumODE r rp d q0 B S)
    {x : Vec3} (hx : x ≠ 0) :
    scalarCurvature3 (axisymmetricG3 c_scale r) x =
      -axJ0 (d (isoRhoOfRadius c_scale r ‖x‖)) (q0 (isoRhoOfRadius c_scale r ‖x‖))
        (B (isoRhoOfRadius c_scale r ‖x‖)) (S (isoRhoOfRadius c_scale r ‖x‖)) := by
  have hu : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let ρ := isoRhoOfRadius c_scale r ‖x‖
  have hr_pos : 0 < r ρ := hode.admissible_r.pos ρ
  have hΦ_pos : 0 < axisymmetricConformalFactor c_scale r ‖x‖ :=
    axisymmetricConformalFactor_pos hode.admissible_r hu
  have hΦ_c2 : ContDiffAt ℝ 2 (axisymmetricConformalFactor c_scale r) ‖x‖ :=
    contDiffAt_axisymmetricConformalFactor hc hode.admissible_r hu
  unfold axisymmetricG3
  rw [scalarCurvature3_conformalMetric3 hx hΦ_pos hΦ_c2,
    deriv_axisymmetricConformalFactor hc hode.admissible_r hode.deriv_r hu,
    deriv2_axisymmetricConformalFactor hc hode.admissible_r hode.deriv_r hu (hode.deriv_rp ρ)]
  unfold axisymmetricConformalFactor
  change -2 * (2 * (r ρ) ^ 2 * (r ρ *
        ((1 - (rp ρ) ^ 2) / (2 * r ρ) + (r ρ / 4) * axJ0 (d ρ) (q0 ρ) (B ρ) (S ρ)) +
        2 * (rp ρ) ^ 2 - 5 * rp ρ + 3) / ‖x‖ ^ 4) / ((r ρ / ‖x‖) ^ 2) ^ 2 -
      4 * (2 * (r ρ) ^ 2 * (rp ρ - 1) / ‖x‖ ^ 3) / (‖x‖ * ((r ρ / ‖x‖) ^ 2) ^ 2) +
      3 * (2 * (r ρ) ^ 2 * (rp ρ - 1) / ‖x‖ ^ 3) ^ 2 / (2 * ((r ρ / ‖x‖) ^ 2) ^ 3) =
    -axJ0 (d ρ) (q0 ρ) (B ρ) (S ρ)
  field_simp [hu.ne', hr_pos.ne']
  ring

private lemma axisymmetricK3_apply_div_Q3 (c_scale : ℝ) (r d q0 B S : ℝ → ℝ)
    {x : Vec3} (hx : x ≠ 0) (i j : Fin 3) :
    axisymmetricK3 c_scale r d q0 B S x i j =
      ((r (isoRhoOfRadius c_scale r ‖x‖)) ^ 2 *
        (axK0 (d (isoRhoOfRadius c_scale r ‖x‖)) (q0 (isoRhoOfRadius c_scale r ‖x‖))
            (S (isoRhoOfRadius c_scale r ‖x‖)) * (if i = j then 1 else 0) * (radSqP3 x) ^ 2 +
         axK1 (d (isoRhoOfRadius c_scale r ‖x‖)) (S (isoRhoOfRadius c_scale r ‖x‖)) *
            (x 2) ^ 2 * (if i = j then 1 else 0) * radSqP3 x +
         axK2 (d (isoRhoOfRadius c_scale r ‖x‖)) (q0 (isoRhoOfRadius c_scale r ‖x‖))
            (B (isoRhoOfRadius c_scale r ‖x‖)) (S (isoRhoOfRadius c_scale r ‖x‖)) *
            x i * x j * radSqP3 x +
         axK3 (d (isoRhoOfRadius c_scale r ‖x‖)) (B (isoRhoOfRadius c_scale r ‖x‖))
            (S (isoRhoOfRadius c_scale r ‖x‖)) * (x 2) ^ 2 * x i * x j +
         axK4 (d (isoRhoOfRadius c_scale r ‖x‖)) (S (isoRhoOfRadius c_scale r ‖x‖)) *
            ((if i = 2 then 1 else 0) * (if j = 2 then 1 else 0)) * (radSqP3 x) ^ 2 +
         axK5 (d (isoRhoOfRadius c_scale r ‖x‖)) (B (isoRhoOfRadius c_scale r ‖x‖))
            (S (isoRhoOfRadius c_scale r ‖x‖)) * x 2 *
            (x i * (if j = 2 then 1 else 0) + x j * (if i = 2 then 1 else 0)) *
            radSqP3 x)) / (radSqP3 x) ^ 3 := by
  have hQ : radSqP3 x ≠ 0 := (radSqP3_pos hx).ne'
  unfold axisymmetricK3
  simp only [Matrix.of_apply]
  field_simp [hQ]

lemma covTrace3_axisymmetric (c_scale : ℝ) {r : ℝ → ℝ} (hr : IsAdmissibleRadialProfile r)
    (d q0 B S : ℝ → ℝ) {x : Vec3} (hx : x ≠ 0) :
    covTrace3 (axisymmetricG3 c_scale r) (axisymmetricK3 c_scale r d q0 B S) x =
      axA0 (d (isoRhoOfRadius c_scale r ‖x‖)) (q0 (isoRhoOfRadius c_scale r ‖x‖))
        (B (isoRhoOfRadius c_scale r ‖x‖)) (S (isoRhoOfRadius c_scale r ‖x‖)) +
      q0 (isoRhoOfRadius c_scale r ‖x‖) +
      (axA2 (B (isoRhoOfRadius c_scale r ‖x‖)) (S (isoRhoOfRadius c_scale r ‖x‖)) *
        d (isoRhoOfRadius c_scale r ‖x‖) + d (isoRhoOfRadius c_scale r ‖x‖)) *
        (x 2) ^ 2 / radSqP3 x := by
  have hu : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hQ : 0 < radSqP3 x := radSqP3_pos hx
  have hr_pos : 0 < r (isoRhoOfRadius c_scale r ‖x‖) := hr.pos _
  have hΦ_pos : 0 < axisymmetricConformalFactor c_scale r ‖x‖ :=
    axisymmetricConformalFactor_pos hr hu
  unfold covTrace3 axisymmetricG3
  simp_rw [conformalMetric3_inv_apply hΦ_pos.ne', axisymmetricConformalFactor_norm_eq,
    axisymmetricK3_apply_div_Q3 c_scale r d q0 B S hx]
  unfold axK0 axK1 axK2 axK3 axK4 axK5
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  field_simp [hQ.ne', hr_pos.ne']
  unfold radSqP3
  ring

lemma covTraceSq_sub_covNormSq_axisymmetric (c_scale : ℝ) {r : ℝ → ℝ}
    (hr : IsAdmissibleRadialProfile r) (d q0 B S : ℝ → ℝ) {x : Vec3} (hx : x ≠ 0) :
    (covTrace3 (axisymmetricG3 c_scale r) (axisymmetricK3 c_scale r d q0 B S) x) ^ 2 -
      covNormSq3 (axisymmetricG3 c_scale r) (axisymmetricK3 c_scale r d q0 B S) x =
      axJ0 (d (isoRhoOfRadius c_scale r ‖x‖)) (q0 (isoRhoOfRadius c_scale r ‖x‖))
        (B (isoRhoOfRadius c_scale r ‖x‖)) (S (isoRhoOfRadius c_scale r ‖x‖)) := by
  have hu : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hQ : 0 < radSqP3 x := radSqP3_pos hx
  have hr_pos : 0 < r (isoRhoOfRadius c_scale r ‖x‖) := hr.pos _
  have hΦ_pos : 0 < axisymmetricConformalFactor c_scale r ‖x‖ :=
    axisymmetricConformalFactor_pos hr hu
  rw [covTrace3_axisymmetric c_scale hr d q0 B S hx]
  have hsum : covNormSq3 (axisymmetricG3 c_scale r) (axisymmetricK3 c_scale r d q0 B S) x =
      ((radSqP3 x) ^ 2 / (r (isoRhoOfRadius c_scale r ‖x‖)) ^ 4) *
        ∑ i : Fin 3, ∑ j : Fin 3, (axisymmetricK3 c_scale r d q0 B S x i j) ^ 2 := by
    unfold covNormSq3 axisymmetricG3
    simp_rw [conformalMetric3_inv_apply hΦ_pos.ne', axisymmetricConformalFactor_norm_eq]
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [hQ.ne', hr_pos.ne']
    ring
  rw [hsum]
  simp_rw [axisymmetricK3_apply_div_Q3 c_scale r d q0 B S hx]
  unfold axK0 axK1 axK2 axK3 axK4 axK5 axA0 axA2 axJ0
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  field_simp [hQ.ne', hr_pos.ne']
  unfold radSqP3
  ring

lemma differentiableAt_comp_isoRhoOfRadius_norm {c_scale : ℝ} (hc : 0 < c_scale)
    {r F : ℝ → ℝ} (hr : IsAdmissibleRadialProfile r) {x : Vec3} (hx : x ≠ 0)
    (hF : DifferentiableAt ℝ F (isoRhoOfRadius c_scale r ‖x‖)) :
    DifferentiableAt ℝ (fun z : Vec3 => F (isoRhoOfRadius c_scale r ‖z‖)) x :=
  (hF.comp ‖x‖ (hasDerivAt_isoRhoOfRadius hc hr (norm_pos_iff.mpr hx)).differentiableAt).comp
    x (differentiableAt_norm3 hx)

lemma pderiv3_comp_isoRhoOfRadius_norm (a : Fin 3) {c_scale : ℝ} (hc : 0 < c_scale)
    {r F : ℝ → ℝ} (hr : IsAdmissibleRadialProfile r) {x : Vec3} (hx : x ≠ 0)
    {F' : ℝ} (hF : HasDerivAt F F' (isoRhoOfRadius c_scale r ‖x‖)) :
    pderiv3 a (fun z : Vec3 => F (isoRhoOfRadius c_scale r ‖z‖)) x =
      F' * r (isoRhoOfRadius c_scale r ‖x‖) * x a / radSqP3 x := by
  have hu : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hd_comp : HasDerivAt (fun u => F (isoRhoOfRadius c_scale r u))
      (F' * (r (isoRhoOfRadius c_scale r ‖x‖) / ‖x‖)) ‖x‖ :=
    hF.comp ‖x‖ (hasDerivAt_isoRhoOfRadius hc hr hu)
  rw [pderiv3_comp_scalar a hd_comp (differentiableAt_norm3 hx), pderiv3_norm3 a hx,
    radSqP3_eq_norm_sq]
  field_simp [hu.ne']

/-! ### 3. Modified mass identity and `SatisfiesVacuumConstraints3` -/

/-- Modified mass using the square of the averaged tangential trace.
`M(ρ) = (r / 2) * (1 - (r')² + (r² / 4) * (q₀ + d / 3)²)`. -/
def axHawkingMass (r rp d q0 : ℝ) : ℝ :=
  (r / 2) * (1 - rp ^ 2 + (r ^ 2 / 4) * (q0 + d / 3) ^ 2)

/-- Exact derivative identity `M'(ρ) = (2 B(ρ)² + S(ρ)²) d(ρ)² r(ρ)² r'(ρ) / 18` along any solution
of `SatisfiesAxisymmetricVacuumODE`. -/
lemma hasDerivAt_axHawkingMass {r rp d q0 B S : ℝ → ℝ}
    (hode : SatisfiesAxisymmetricVacuumODE r rp d q0 B S) (ρ : ℝ) :
    HasDerivAt (fun s => axHawkingMass (r s) (rp s) (d s) (q0 s))
      ((2 * (B ρ) ^ 2 + (S ρ) ^ 2) * (d ρ) ^ 2 * (r ρ) ^ 2 * rp ρ / 18) ρ := by
  have hr_ne : r ρ ≠ 0 := hode.admissible_r.ne_zero ρ
  have hdr := hode.deriv_r ρ
  have hdrp := hode.deriv_rp ρ
  have hdd := hode.deriv_d ρ
  have hdq := hode.deriv_q0 ρ
  unfold axHawkingMass
  have h1 : HasDerivAt (fun s => r s / 2) (rp ρ / 2) ρ := hdr.div_const 2
  have h2 : HasDerivAt (fun s => 1 - (rp s) ^ 2) (0 - 2 * rp ρ *
      ((1 - (rp ρ) ^ 2) / (2 * r ρ) + (r ρ / 4) * axJ0 (d ρ) (q0 ρ) (B ρ) (S ρ))) ρ := by
    have hp := hdrp.pow 2
    convert (hasDerivAt_const ρ (1 : ℝ)).sub hp using 1
    ring
  have h3 : HasDerivAt (fun s => (r s) ^ 2 / 4) (2 * r ρ * rp ρ / 4) ρ := by
    have hp := (hdr.pow 2).div_const 4
    convert hp using 1; ring
  have h4 : HasDerivAt (fun s => (q0 s + d s / 3) ^ 2)
      (2 * (q0 ρ + d ρ / 3) *
        ((((2 * axA0 (d ρ) (q0 ρ) (B ρ) (S ρ) - q0 ρ) * rp ρ - B ρ * d ρ) / r ρ) +
         ((d ρ / r ρ) * ((-2 * (B ρ) ^ 2 + (S ρ) ^ 2 / 2 - 3 / 2) * rp ρ + 3 * B ρ)) / 3)) ρ := by
    have hsum : HasDerivAt (fun s => q0 s + d s / 3)
        ((((2 * axA0 (d ρ) (q0 ρ) (B ρ) (S ρ) - q0 ρ) * rp ρ - B ρ * d ρ) / r ρ) +
         ((d ρ / r ρ) * ((-2 * (B ρ) ^ 2 + (S ρ) ^ 2 / 2 - 3 / 2) * rp ρ + 3 * B ρ)) / 3) ρ :=
      hdq.add (hdd.div_const 3)
    have hp := hsum.pow 2
    convert hp using 1; ring
  have hprod : HasDerivAt
      (fun s => (r s / 2) * (1 - (rp s) ^ 2 + ((r s) ^ 2 / 4) * (q0 s + d s / 3) ^ 2)) _ ρ :=
    h1.mul (h2.add (h3.mul h4))
  convert hprod using 1
  unfold axJ0 axA0 axA2
  field_simp [hr_ne]
  ring

/-! ### 4. Momentum constraint and `SatisfiesVacuumConstraints3` -/

private lemma pderiv3_div_pow_radSqP3 (a : Fin 3) {N : Vec3 → ℝ} {x : Vec3} (hx : x ≠ 0)
    (hN : DifferentiableAt ℝ N x) (m : ℕ) :
    pderiv3 a (fun z => N z / (radSqP3 z) ^ m) x =
      (pderiv3 a N x * radSqP3 x - N x * (2 * (m : ℝ) * x a)) / (radSqP3 x) ^ (m + 1) := by
  have hQ : 0 < radSqP3 x := radSqP3_pos hx
  let invPow : ℝ → ℝ := fun q => (q ^ m)⁻¹
  have hd_invPow : HasDerivAt invPow
      (-((m : ℝ) * (radSqP3 x) ^ (m - 1)) / ((radSqP3 x) ^ m) ^ 2) (radSqP3 x) := by
    have hp : HasDerivAt (fun q : ℝ => q ^ m) ((m : ℝ) * (radSqP3 x) ^ (m - 1)) (radSqP3 x) := by
      simpa using hasDerivAt_pow m (radSqP3 x)
    exact hp.inv (pow_ne_zero m hQ.ne')
  have hd_comp : DifferentiableAt ℝ (fun z => invPow (radSqP3 z)) x :=
    hd_invPow.differentiableAt.comp x (differentiableAt_radSqP3 x)
  have hrw : (fun z => N z / (radSqP3 z) ^ m) = fun z => N z * invPow (radSqP3 z) := by
    ext z; simp [invPow, div_eq_mul_inv]
  rw [hrw, pderiv3_mul hN hd_comp a,
    pderiv3_comp_scalar a hd_invPow (differentiableAt_radSqP3 x), pderiv3_radSqP3 a x]
  dsimp only [invPow]
  cases m with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul, zero_add, pow_one, inv_one]
    field_simp [hQ.ne']
    ring
  | succ k =>
    push_cast
    field_simp [hQ.ne']
    ring

/-- Contract the three spatial sums before inserting the ODE. In this form
    just two radial coefficients and one axial coefficient remain. -/
private lemma momentum_reduce (x : Vec3) (Q r p : ℝ)
    (F0 F1 F2 F3 F4 F5 F0' F1' F2' F3' F4' F5' T0 T2 T0' T2' : ℝ)
    (hQ : Q ≠ 0) (hr : r ≠ 0) (he : Q = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) :
    let Γ := fun c a b : Fin 3 => (p - 1) / Q *
      ((if b = c then 1 else 0) * x a + (if a = c then 1 else 0) * x b -
        (if a = b then 1 else 0) * x c)
    let K := fun b m : Fin 3 =>
         (F0 * (if b = m then 1 else 0) * (Q) ^ 2 +
          F1 * ((x 2) ^ 2 * (if b = m then 1 else 0) * Q) +
          F2 * (x b * x m * Q) +
          F3 * ((x 2) ^ 2 * x b * x m) +
          F4 * ((if b = 2 then 1 else 0) * (if m = 2 then 1 else 0)) * (Q) ^ 2 +
          F5 * (x 2 * (x b * (if m = 2 then 1 else 0) + x m * (if b = 2 then 1 else 0)) *
            Q)) / Q ^ 3
    let dK := fun a b m : Fin 3 =>
        ((F0' * r * x a * (if b = m then 1 else 0) * (Q) ^ 2 +
          F1' * r * x a * ((x 2) ^ 2 * (if b = m then 1 else 0) * Q) +
          F2' * r * x a * (x b * x m * Q) +
          F3' * r * x a * ((x 2) ^ 2 * x b * x m) +
          F4' * r * x a *
            ((if b = 2 then 1 else 0) * (if m = 2 then 1 else 0)) * (Q) ^ 2 +
          F5' * r * x a *
            (x 2 * (x b * (if m = 2 then 1 else 0) + x m * (if b = 2 then 1 else 0)) *
              Q)) +
         (F0 * (if b = m then 1 else 0) * (4 * Q * x a) +
          F1 * (if b = m then 1 else 0) *
            (2 * x 2 * (if (2 : Fin 3) = a then 1 else 0) * Q + (x 2) ^ 2 * (2 * x a)) +
          F2 * (((if b = a then 1 else 0) * x m + x b * (if m = a then 1 else 0)) * Q +
            x b * x m * (2 * x a)) +
          F3 * (2 * x 2 * (if (2 : Fin 3) = a then 1 else 0) * x b * x m +
            (x 2) ^ 2 * ((if b = a then 1 else 0) * x m + x b * (if m = a then 1 else 0))) +
          F4 * ((if b = 2 then 1 else 0) * (if m = 2 then 1 else 0)) * (4 * Q * x a) +
          F5 * (((if (2 : Fin 3) = a then 1 else 0) *
              (x b * (if m = 2 then 1 else 0) + x m * (if b = 2 then 1 else 0)) +
            x 2 * ((if b = a then 1 else 0) * (if m = 2 then 1 else 0) +
              (if m = a then 1 else 0) * (if b = 2 then 1 else 0))) * Q +
            x 2 * (x b * (if m = 2 then 1 else 0) + x m * (if b = 2 then 1 else 0)) *
              (2 * x a))) * Q -
         (F0 * (if b = m then 1 else 0) * (Q) ^ 2 +
          F1 * ((x 2) ^ 2 * (if b = m then 1 else 0) * Q) +
          F2 * (x b * x m * Q) +
          F3 * ((x 2) ^ 2 * x b * x m) +
          F4 * ((if b = 2 then 1 else 0) * (if m = 2 then 1 else 0)) * (Q) ^ 2 +
          F5 * (x 2 * (x b * (if m = 2 then 1 else 0) + x m * (if b = 2 then 1 else 0)) *
            Q)) * (6 * x a)) / (Q) ^ 4
    let dT := fun idx : Fin 3 =>
      ((T0' * r * x idx * Q + T2' * r * x idx * (x 2) ^ 2) +
       (T0 * (2 * x idx) + T2 * (2 * x 2 * (if (2 : Fin 3) = idx then 1 else 0))) *
         Q -
       (T0 * Q + T2 * (x 2) ^ 2) * (2 * x idx)) / (Q) ^ 2
    let X := r * (F0' + F2') - 2 * F0 + F5 + (p - 1) * (-2 * F0 - F4) - r ^ 3 * T0'
    let Y := r * (F1' + F3' + F5') - 4 * F1 - 4 * F5 + (p - 1) * (-2 * F1 - F5) -
      r ^ 2 * (r * T2' - 2 * T2)
    let Z := 2 * F1 + r * (F4' + F5') - 2 * F4 + F5 + (p - 1) * (F4 + F5) -
      r ^ 2 * (2 * T2)
    ∀ i : Fin 3,
      (∑ a : Fin 3, ∑ b : Fin 3, (if a = b then (r ^ 2 / Q)⁻¹ else 0) *
        (dK a b i - (∑ c : Fin 3, Γ c a b * K c i) -
          (∑ c : Fin 3, Γ c a i * K b c))) - dT i =
        (x i * (Q * X + (x 2) ^ 2 * Y) + (if (2 : Fin 3) = i then 1 else 0) *
          x 2 * Q * Z) / (Q ^ 2 * r ^ 2) := by
  intro Γ K dK dT X Y Z
  refine forall_fin3_ax ?_ ?_ ?_ <;>
    (simp only [dK, dT, Γ, K, X, Y, Z, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte,
       zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero, inv_div];
     field_simp [hQ, hr];
     rw [he];
     ring)

lemma momentum_axisymmetric_eq_zero {c_scale : ℝ} (hc : 0 < c_scale)
    {r rp d q0 B S : ℝ → ℝ} (hode : SatisfiesAxisymmetricVacuumODE r rp d q0 B S)
    {x : Vec3} (hx : x ≠ 0) (idx : Fin 3) :
    covDiv3 (axisymmetricG3 c_scale r) (axisymmetricK3 c_scale r d q0 B S) x idx -
      pderiv3 idx (covTrace3 (axisymmetricG3 c_scale r) (axisymmetricK3 c_scale r d q0 B S)) x =
      0 := by
  have hu : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hQ : 0 < radSqP3 x := radSqP3_pos hx
  let ρ := isoRhoOfRadius c_scale r ‖x‖
  have hr_pos : 0 < r ρ := hode.admissible_r.pos ρ
  have hΦ_pos : 0 < axisymmetricConformalFactor c_scale r ‖x‖ :=
    axisymmetricConformalFactor_pos hode.admissible_r hu
  have hdΦ : DifferentiableAt ℝ (axisymmetricConformalFactor c_scale r) ‖x‖ :=
    (hasDerivAt_axisymmetricConformalFactor hc hode.admissible_r hode.deriv_r hu).differentiableAt
  let Sp0 := deriv S ρ
  have hdS : HasDerivAt S Sp0 ρ :=
    (hode.smooth_S.differentiable (by simp) ρ).hasDerivAt
  let dp0 := (d ρ / r ρ) * ((-2 * (B ρ) ^ 2 + (S ρ) ^ 2 / 2 - 3 / 2) * rp ρ + 3 * B ρ)
  let q0p0 := ((2 * axA0 (d ρ) (q0 ρ) (B ρ) (S ρ) - q0 ρ) * rp ρ - B ρ * d ρ) / r ρ
  let Bp0 := ((2 * (B ρ) ^ 3 - B ρ * (S ρ) ^ 2 / 2 - 3 * B ρ / 2) * rp ρ -
      (B ρ) ^ 2 - (S ρ) ^ 2 / 2 - 2 * S ρ - 1 / 2) / r ρ
  have hA2_d : HasDerivAt (fun s => axA2 (B s) (S s))
      ((2 * S ρ * Sp0 - 8 * B ρ * Bp0) / 4) ρ := by
    unfold axA2
    have h1 := ((hdS.pow 2).sub (((hode.deriv_B ρ).pow 2).const_mul 4)).sub_const 1
    convert h1.div_const 4 using 1; ring
  have hA0_d : HasDerivAt (fun s => axA0 (d s) (q0 s) (B s) (S s))
      ((-(2 * S ρ * Sp0 - 8 * B ρ * Bp0) / 4) * q0 ρ +
        (-axA2 (B ρ) (S ρ) - 1 / 2) * q0p0 +
        (2 * B ρ * Bp0 - S ρ * Sp0) * d ρ +
        ((B ρ) ^ 2 - (S ρ) ^ 2 / 2) * dp0) ρ := by
    unfold axA0
    have h1 : HasDerivAt
        (fun s => (-axA2 (B s) (S s) - 1 / 2) * q0 s + ((B s) ^ 2 - (S s) ^ 2 / 2) * d s) _ ρ :=
      ((hA2_d.neg.sub_const (1 / 2 : ℝ)).mul (hode.deriv_q0 ρ)).add
        ((((hode.deriv_B ρ).pow 2).sub ((hdS.pow 2).div_const 2)).mul (hode.deriv_d ρ))
    convert h1 using 1; dsimp [q0p0, Bp0, dp0]; ring
  have hSd_d : HasDerivAt (fun s => S s * d s) (Sp0 * d ρ + S ρ * dp0) ρ :=
    hdS.mul (hode.deriv_d ρ)
  have hBd_d : HasDerivAt (fun s => B s * d s) (Bp0 * d ρ + B ρ * dp0) ρ :=
    (hode.deriv_B ρ).mul (hode.deriv_d ρ)
  -- Radial profile derivatives for the 6 coefficients multiplied by `r²`
  let F0 : ℝ → ℝ := fun s => (r s) ^ 2 * axK0 (d s) (q0 s) (S s)
  let F1 : ℝ → ℝ := fun s => (r s) ^ 2 * axK1 (d s) (S s)
  let F2 : ℝ → ℝ := fun s => (r s) ^ 2 * axK2 (d s) (q0 s) (B s) (S s)
  let F3 : ℝ → ℝ := fun s => (r s) ^ 2 * axK3 (d s) (B s) (S s)
  let F4 : ℝ → ℝ := fun s => (r s) ^ 2 * axK4 (d s) (S s)
  let F5 : ℝ → ℝ := fun s => (r s) ^ 2 * axK5 (d s) (B s) (S s)
  let F0' := 2 * r ρ * rp ρ * axK0 (d ρ) (q0 ρ) (S ρ) +
      (r ρ) ^ 2 * ((q0p0 - (Sp0 * d ρ + S ρ * dp0)) / 2)
  let F1' := 2 * r ρ * rp ρ * axK1 (d ρ) (S ρ) +
      (r ρ) ^ 2 * ((dp0 + (Sp0 * d ρ + S ρ * dp0)) / 2)
  let F2' := 2 * r ρ * rp ρ * axK2 (d ρ) (q0 ρ) (B ρ) (S ρ) +
      (r ρ) ^ 2 * (((-(2 * S ρ * Sp0 - 8 * B ρ * Bp0) / 4) * q0 ρ +
        (-axA2 (B ρ) (S ρ) - 1 / 2) * q0p0 +
        (2 * B ρ * Bp0 - S ρ * Sp0) * d ρ +
        ((B ρ) ^ 2 - (S ρ) ^ 2 / 2) * dp0) - (q0p0 - (Sp0 * d ρ + S ρ * dp0)) / 2)
  let F3' := 2 * r ρ * rp ρ * axK3 (d ρ) (B ρ) (S ρ) +
      (r ρ) ^ 2 * (((2 * S ρ * Sp0 - 8 * B ρ * Bp0) / 4) * d ρ +
        axA2 (B ρ) (S ρ) * dp0 + 2 * (Bp0 * d ρ + B ρ * dp0) +
        ((Sp0 * d ρ + S ρ * dp0) - dp0) / 2)
  let F4' := 2 * r ρ * rp ρ * axK4 (d ρ) (S ρ) + (r ρ) ^ 2 * (Sp0 * d ρ + S ρ * dp0)
  let F5' := 2 * r ρ * rp ρ * axK5 (d ρ) (B ρ) (S ρ) -
      (r ρ) ^ 2 * ((Sp0 * d ρ + S ρ * dp0) + (Bp0 * d ρ + B ρ * dp0))
  have hr2_d : HasDerivAt (fun s => (r s) ^ 2) (2 * r ρ * rp ρ) ρ := by
    convert (hode.deriv_r ρ).pow 2 using 1; ring
  have hdF0 : HasDerivAt F0 F0' ρ := by
    dsimp [F0, F0']; unfold axK0
    have h1 : HasDerivAt (fun s => (r s) ^ 2 * ((q0 s - S s * d s) / 2)) _ ρ :=
      hr2_d.mul (((hode.deriv_q0 ρ).sub hSd_d).div_const 2)
    convert h1 using 1
  have hdF1 : HasDerivAt F1 F1' ρ := by
    dsimp [F1, F1']; unfold axK1
    have h1 : HasDerivAt (fun s => (r s) ^ 2 * ((d s + S s * d s) / 2)) _ ρ :=
      hr2_d.mul (((hode.deriv_d ρ).add hSd_d).div_const 2)
    convert h1 using 1
  have hdF2 : HasDerivAt F2 F2' ρ := by
    dsimp [F2, F2']; unfold axK2
    have h1 : HasDerivAt
        (fun s => (r s) ^ 2 * (axA0 (d s) (q0 s) (B s) (S s) - (q0 s - S s * d s) / 2)) _ ρ :=
      hr2_d.mul (hA0_d.sub (((hode.deriv_q0 ρ).sub hSd_d).div_const 2))
    convert h1 using 1
  have hdF3 : HasDerivAt F3 F3' ρ := by
    dsimp [F3, F3']; unfold axK3
    have h1 : HasDerivAt (fun s => (r s) ^ 2 *
        (axA2 (B s) (S s) * d s + 2 * (B s * d s) + (S s * d s - d s) / 2)) _ ρ :=
      hr2_d.mul (((hA2_d.mul (hode.deriv_d ρ)).add (hBd_d.const_mul 2)).add
        ((hSd_d.sub (hode.deriv_d ρ)).div_const 2))
    convert h1 using 1
    · ext s; ring
    · dsimp [dp0]; ring
  have hdF4 : HasDerivAt F4 F4' ρ := by
    dsimp [F4, F4']; unfold axK4
    have h1 : HasDerivAt (fun s => (r s) ^ 2 * (S s * d s)) _ ρ := hr2_d.mul hSd_d
    convert h1 using 1
  have hdF5 : HasDerivAt F5 F5' ρ := by
    dsimp [F5, F5']; unfold axK5
    have h1 : HasDerivAt (fun s => (r s) ^ 2 * (-(S s * d s + B s * d s))) _ ρ :=
      hr2_d.mul ((hSd_d.add hBd_d).neg)
    convert h1 using 1; ring
  -- Evaluate `pderiv3 a (fun z => k z b i) x` cleanly with a division-free numerator over `Q^4`
  have hpk : ∀ a b m : Fin 3,
      pderiv3 a (fun z => axisymmetricK3 c_scale r d q0 B S z b m) x =
        ((F0' * r ρ * x a * (if b = m then 1 else 0) * (radSqP3 x) ^ 2 +
          F1' * r ρ * x a * ((x 2) ^ 2 * (if b = m then 1 else 0) * radSqP3 x) +
          F2' * r ρ * x a * (x b * x m * radSqP3 x) +
          F3' * r ρ * x a * ((x 2) ^ 2 * x b * x m) +
          F4' * r ρ * x a *
            ((if b = 2 then 1 else 0) * (if m = 2 then 1 else 0)) * (radSqP3 x) ^ 2 +
          F5' * r ρ * x a *
            (x 2 * (x b * (if m = 2 then 1 else 0) + x m * (if b = 2 then 1 else 0)) *
              radSqP3 x)) +
         (F0 ρ * (if b = m then 1 else 0) * (4 * radSqP3 x * x a) +
          F1 ρ * (if b = m then 1 else 0) *
            (2 * x 2 * (if (2 : Fin 3) = a then 1 else 0) * radSqP3 x + (x 2) ^ 2 * (2 * x a)) +
          F2 ρ * (((if b = a then 1 else 0) * x m + x b * (if m = a then 1 else 0)) * radSqP3 x +
            x b * x m * (2 * x a)) +
          F3 ρ * (2 * x 2 * (if (2 : Fin 3) = a then 1 else 0) * x b * x m +
            (x 2) ^ 2 * ((if b = a then 1 else 0) * x m + x b * (if m = a then 1 else 0))) +
          F4 ρ * ((if b = 2 then 1 else 0) * (if m = 2 then 1 else 0)) * (4 * radSqP3 x * x a) +
          F5 ρ * (((if (2 : Fin 3) = a then 1 else 0) *
              (x b * (if m = 2 then 1 else 0) + x m * (if b = 2 then 1 else 0)) +
            x 2 * ((if b = a then 1 else 0) * (if m = 2 then 1 else 0) +
              (if m = a then 1 else 0) * (if b = 2 then 1 else 0))) * radSqP3 x +
            x 2 * (x b * (if m = 2 then 1 else 0) + x m * (if b = 2 then 1 else 0)) *
              (2 * x a))) * radSqP3 x -
         (F0 ρ * (if b = m then 1 else 0) * (radSqP3 x) ^ 2 +
          F1 ρ * ((x 2) ^ 2 * (if b = m then 1 else 0) * radSqP3 x) +
          F2 ρ * (x b * x m * radSqP3 x) +
          F3 ρ * ((x 2) ^ 2 * x b * x m) +
          F4 ρ * ((if b = 2 then 1 else 0) * (if m = 2 then 1 else 0)) * (radSqP3 x) ^ 2 +
          F5 ρ * (x 2 * (x b * (if m = 2 then 1 else 0) + x m * (if b = 2 then 1 else 0)) *
            radSqP3 x)) * (6 * x a)) / (radSqP3 x) ^ 4 := by
    intro a b m
    let N : Vec3 → ℝ := fun z =>
      let rz := isoRhoOfRadius c_scale r ‖z‖
      let Qz := radSqP3 z
      F0 rz * ((if b = m then 1 else 0) * Qz ^ 2) +
      F1 rz * ((if b = m then 1 else 0) * ((z 2) ^ 2 * Qz)) +
      F2 rz * (z b * z m * Qz) +
      F3 rz * ((z 2) ^ 2 * (z b * z m)) +
      F4 rz * (((if b = 2 then 1 else 0) * (if m = 2 then 1 else 0)) * Qz ^ 2) +
      F5 rz * ((z 2 * (z b * (if m = 2 then 1 else 0) + z m * (if b = 2 then 1 else 0))) * Qz)
    have hev : (fun z => axisymmetricK3 c_scale r d q0 B S z b m) =ᶠ[𝓝 x]
        fun z => N z / (radSqP3 z) ^ 3 := by
      filter_upwards [isOpen_puncturedSpace3.mem_nhds hx] with z hz
      have hQz : radSqP3 z ≠ 0 := (radSqP3_pos hz).ne'
      unfold axisymmetricK3
      simp only [Matrix.of_apply]
      dsimp only [N, F0, F1, F2, F3, F4, F5]
      field_simp [hQz]
    rw [pderiv3_eq_of_eventuallyEq hev a]
    have hd_F0 := differentiableAt_comp_isoRhoOfRadius_norm hc hode.admissible_r hx
      hdF0.differentiableAt
    have hd_F1 := differentiableAt_comp_isoRhoOfRadius_norm hc hode.admissible_r hx
      hdF1.differentiableAt
    have hd_F2 := differentiableAt_comp_isoRhoOfRadius_norm hc hode.admissible_r hx
      hdF2.differentiableAt
    have hd_F3 := differentiableAt_comp_isoRhoOfRadius_norm hc hode.admissible_r hx
      hdF3.differentiableAt
    have hd_F4 := differentiableAt_comp_isoRhoOfRadius_norm hc hode.admissible_r hx
      hdF4.differentiableAt
    have hd_F5 := differentiableAt_comp_isoRhoOfRadius_norm hc hode.admissible_r hx
      hdF5.differentiableAt
    have hdQ := differentiableAt_radSqP3 x
    have hdQ2 : DifferentiableAt ℝ (fun z => (radSqP3 z) ^ 2) x := hdQ.pow 2
    have hdz2 := (hasFDerivAt_coord3 2 x).differentiableAt
    have hdz2_sq : DifferentiableAt ℝ (fun z : Vec3 => (z 2) ^ 2) x := hdz2.pow 2
    have hdzb := (hasFDerivAt_coord3 b x).differentiableAt
    have hdzm := (hasFDerivAt_coord3 m x).differentiableAt
    have hd_bm : DifferentiableAt ℝ (fun z : Vec3 => z b * z m) x := hdzb.mul hdzm
    have hd_g0 : DifferentiableAt ℝ (fun z => (if b = m then (1 : ℝ) else 0) * (radSqP3 z) ^ 2) x :=
      hdQ2.const_mul _
    have hd_z2Q : DifferentiableAt ℝ (fun z : Vec3 => (z 2) ^ 2 * radSqP3 z) x :=
      hdz2_sq.mul hdQ
    have hd_g1 : DifferentiableAt ℝ
        (fun z : Vec3 => (if b = m then (1 : ℝ) else 0) * ((z 2) ^ 2 * radSqP3 z)) x :=
      hd_z2Q.const_mul _
    have hd_g2 : DifferentiableAt ℝ (fun z : Vec3 => (z b * z m) * radSqP3 z) x :=
      hd_bm.mul hdQ
    have hd_g3 : DifferentiableAt ℝ (fun z : Vec3 => (z 2) ^ 2 * (z b * z m)) x :=
      hdz2_sq.mul hd_bm
    have hd_g4 : DifferentiableAt ℝ
        (fun z => ((if b = 2 then (1 : ℝ) else 0) * (if m = 2 then 1 else 0)) * (radSqP3 z) ^ 2) x :=
      hdQ2.const_mul _
    have hd_lin5 : DifferentiableAt ℝ (fun z : Vec3 =>
        z b * (if m = 2 then (1 : ℝ) else 0) + z m * (if b = 2 then 1 else 0)) x :=
      (hdzb.mul_const _).fun_add (hdzm.mul_const _)
    have hd_z2lin5 : DifferentiableAt ℝ (fun z : Vec3 =>
        z 2 * (z b * (if m = 2 then (1 : ℝ) else 0) + z m * (if b = 2 then 1 else 0))) x :=
      hdz2.mul hd_lin5
    have hd_g5 : DifferentiableAt ℝ (fun z : Vec3 =>
        (z 2 * (z b * (if m = 2 then (1 : ℝ) else 0) + z m * (if b = 2 then 1 else 0))) *
          radSqP3 z) x :=
      hd_z2lin5.mul hdQ
    have t0 : DifferentiableAt ℝ (fun z => F0 (isoRhoOfRadius c_scale r ‖z‖) *
        ((if b = m then (1 : ℝ) else 0) * (radSqP3 z) ^ 2)) x := hd_F0.mul hd_g0
    have t1 : DifferentiableAt ℝ (fun z => F1 (isoRhoOfRadius c_scale r ‖z‖) *
        ((if b = m then (1 : ℝ) else 0) * ((z 2) ^ 2 * radSqP3 z))) x := hd_F1.mul hd_g1
    have t2 : DifferentiableAt ℝ (fun z => F2 (isoRhoOfRadius c_scale r ‖z‖) *
        ((z b * z m) * radSqP3 z)) x := hd_F2.mul hd_g2
    have t3 : DifferentiableAt ℝ (fun z => F3 (isoRhoOfRadius c_scale r ‖z‖) *
        ((z 2) ^ 2 * (z b * z m))) x := hd_F3.mul hd_g3
    have t4 : DifferentiableAt ℝ (fun z => F4 (isoRhoOfRadius c_scale r ‖z‖) *
        (((if b = 2 then (1 : ℝ) else 0) * (if m = 2 then 1 else 0)) * (radSqP3 z) ^ 2)) x :=
      hd_F4.mul hd_g4
    have t5 : DifferentiableAt ℝ (fun z => F5 (isoRhoOfRadius c_scale r ‖z‖) *
        ((z 2 * (z b * (if m = 2 then (1 : ℝ) else 0) + z m * (if b = 2 then 1 else 0))) *
          radSqP3 z)) x := hd_F5.mul hd_g5
    have s01 := t0.fun_add t1
    have s02 := s01.fun_add t2
    have s03 := s02.fun_add t3
    have s04 := s03.fun_add t4
    have hdN : DifferentiableAt ℝ N x := s04.fun_add t5
    rw [pderiv3_div_pow_radSqP3 a hx hdN 3]
    -- Compute `pderiv3 a N x`
    have hpQ2 : pderiv3 a (fun z => (radSqP3 z) ^ 2) x = 4 * radSqP3 x * x a := by
      have h1 : (fun z => (radSqP3 z) ^ 2) = fun z => radSqP3 z * radSqP3 z := by
        ext z; ring
      rw [h1, pderiv3_mul hdQ hdQ a, pderiv3_radSqP3]
      ring
    have hpz2_sq : pderiv3 a (fun z : Vec3 => (z 2) ^ 2) x =
        2 * x 2 * (if (2 : Fin 3) = a then 1 else 0) := by
      have h1 : (fun z : Vec3 => (z 2) ^ 2) = fun z => z 2 * z 2 := by ext z; ring
      rw [h1, pderiv3_mul hdz2 hdz2 a, pderiv3_coord]
      ring
    have hp_bm : pderiv3 a (fun z : Vec3 => z b * z m) x =
        (if b = a then 1 else 0) * x m + x b * (if m = a then 1 else 0) := by
      rw [pderiv3_mul hdzb hdzm a, pderiv3_coord, pderiv3_coord]
    have hp_lin5 : pderiv3 a (fun z : Vec3 =>
        z b * (if m = 2 then 1 else 0) + z m * (if b = 2 then 1 else 0)) x =
        (if b = a then 1 else 0) * (if m = 2 then 1 else 0) +
        (if m = a then 1 else 0) * (if b = 2 then 1 else 0) := by
      have h1 := hdzb.mul_const (if m = 2 then (1 : ℝ) else 0)
      have h2 := hdzm.mul_const (if b = 2 then (1 : ℝ) else 0)
      have hrw1 : (fun z : Vec3 => z b * (if m = 2 then 1 else 0)) =
          fun z => (if m = 2 then (1 : ℝ) else 0) * z b := by ext z; ring
      have hrw2 : (fun z : Vec3 => z m * (if b = 2 then 1 else 0)) =
          fun z => (if b = 2 then (1 : ℝ) else 0) * z m := by ext z; ring
      rw [pderiv3_add h1 h2 a, hrw1, hrw2,
        pderiv3_const_mul hdzb _ a, pderiv3_const_mul hdzm _ a,
        pderiv3_coord, pderiv3_coord]
      ring
    have hpN : pderiv3 a N x =
        (F0' * r ρ * x a / radSqP3 x) * (if b = m then 1 else 0) * (radSqP3 x) ^ 2 +
        F0 ρ * (if b = m then 1 else 0) * (4 * radSqP3 x * x a) +
        (F1' * r ρ * x a / radSqP3 x) * ((x 2) ^ 2 * (if b = m then 1 else 0) * radSqP3 x) +
        F1 ρ * (if b = m then 1 else 0) *
          (2 * x 2 * (if (2 : Fin 3) = a then 1 else 0) * radSqP3 x + (x 2) ^ 2 * (2 * x a)) +
        (F2' * r ρ * x a / radSqP3 x) * (x b * x m * radSqP3 x) +
        F2 ρ * (((if b = a then 1 else 0) * x m + x b * (if m = a then 1 else 0)) * radSqP3 x +
          x b * x m * (2 * x a)) +
        (F3' * r ρ * x a / radSqP3 x) * ((x 2) ^ 2 * x b * x m) +
        F3 ρ * (2 * x 2 * (if (2 : Fin 3) = a then 1 else 0) * x b * x m +
          (x 2) ^ 2 * ((if b = a then 1 else 0) * x m + x b * (if m = a then 1 else 0))) +
        (F4' * r ρ * x a / radSqP3 x) *
          ((if b = 2 then 1 else 0) * (if m = 2 then 1 else 0)) * (radSqP3 x) ^ 2 +
        F4 ρ * ((if b = 2 then 1 else 0) * (if m = 2 then 1 else 0)) * (4 * radSqP3 x * x a) +
        (F5' * r ρ * x a / radSqP3 x) *
          (x 2 * (x b * (if m = 2 then 1 else 0) + x m * (if b = 2 then 1 else 0)) *
            radSqP3 x) +
        F5 ρ * (((if (2 : Fin 3) = a then 1 else 0) *
            (x b * (if m = 2 then 1 else 0) + x m * (if b = 2 then 1 else 0)) +
          x 2 * ((if b = a then 1 else 0) * (if m = 2 then 1 else 0) +
            (if m = a then 1 else 0) * (if b = 2 then 1 else 0))) * radSqP3 x +
          x 2 * (x b * (if m = 2 then 1 else 0) + x m * (if b = 2 then 1 else 0)) *
            (2 * x a)) := by
      dsimp only [N]
      rw [pderiv3_add s04 t5 a,
        pderiv3_add s03 t4 a,
        pderiv3_add s02 t3 a,
        pderiv3_add s01 t2 a,
        pderiv3_add t0 t1 a,
        pderiv3_mul hd_F0 hd_g0 a,
        pderiv3_mul hd_F1 hd_g1 a,
        pderiv3_mul hd_F2 hd_g2 a,
        pderiv3_mul hd_F3 hd_g3 a,
        pderiv3_mul hd_F4 hd_g4 a,
        pderiv3_mul hd_F5 hd_g5 a,
        pderiv3_comp_isoRhoOfRadius_norm a hc hode.admissible_r hx hdF0,
        pderiv3_comp_isoRhoOfRadius_norm a hc hode.admissible_r hx hdF1,
        pderiv3_comp_isoRhoOfRadius_norm a hc hode.admissible_r hx hdF2,
        pderiv3_comp_isoRhoOfRadius_norm a hc hode.admissible_r hx hdF3,
        pderiv3_comp_isoRhoOfRadius_norm a hc hode.admissible_r hx hdF4,
        pderiv3_comp_isoRhoOfRadius_norm a hc hode.admissible_r hx hdF5,
        pderiv3_const_mul hdQ2 _ a, hpQ2,
        pderiv3_const_mul hd_z2Q _ a,
        pderiv3_mul hdz2_sq hdQ a, hpz2_sq, pderiv3_radSqP3,
        pderiv3_mul hd_bm hdQ a, hp_bm, pderiv3_radSqP3,
        pderiv3_mul hdz2_sq hd_bm a, hpz2_sq, hp_bm,
        pderiv3_const_mul hdQ2 _ a, hpQ2,
        pderiv3_mul hd_z2lin5 hdQ a,
        pderiv3_mul hdz2 hd_lin5 a, pderiv3_coord, hp_lin5, pderiv3_radSqP3]
      dsimp only [ρ]
      ring
    rw [hpN]
    dsimp only [N, ρ]
    field_simp [hQ.ne']
    ring
  -- Evaluate `pderiv3 idx (covTrace3 g k) x` with a division-free numerator over `Q^2`
  let T0 : ℝ → ℝ := fun s => axA0 (d s) (q0 s) (B s) (S s) + q0 s
  let T2 : ℝ → ℝ := fun s => axA2 (B s) (S s) * d s + d s
  let T0' := ((-(2 * S ρ * Sp0 - 8 * B ρ * Bp0) / 4) * q0 ρ +
      (-axA2 (B ρ) (S ρ) - 1 / 2) * q0p0 +
      (2 * B ρ * Bp0 - S ρ * Sp0) * d ρ +
      ((B ρ) ^ 2 - (S ρ) ^ 2 / 2) * dp0) + q0p0
  let T2' := (((2 * S ρ * Sp0 - 8 * B ρ * Bp0) / 4) * d ρ +
      axA2 (B ρ) (S ρ) * dp0) + dp0
  have hdT0 : HasDerivAt T0 T0' ρ := hA0_d.add (hode.deriv_q0 ρ)
  have hdT2 : HasDerivAt T2 T2' ρ := (hA2_d.mul (hode.deriv_d ρ)).add (hode.deriv_d ρ)
  have hptr : pderiv3 idx (covTrace3 (axisymmetricG3 c_scale r)
      (axisymmetricK3 c_scale r d q0 B S)) x =
      ((T0' * r ρ * x idx * radSqP3 x + T2' * r ρ * x idx * (x 2) ^ 2) +
       (T0 ρ * (2 * x idx) + T2 ρ * (2 * x 2 * (if (2 : Fin 3) = idx then 1 else 0))) *
         radSqP3 x -
       (T0 ρ * radSqP3 x + T2 ρ * (x 2) ^ 2) * (2 * x idx)) / (radSqP3 x) ^ 2 := by
    let Ntr : Vec3 → ℝ := fun z =>
      let rz := isoRhoOfRadius c_scale r ‖z‖
      T0 rz * radSqP3 z + T2 rz * (z 2) ^ 2
    have hev_tr : covTrace3 (axisymmetricG3 c_scale r) (axisymmetricK3 c_scale r d q0 B S) =ᶠ[𝓝 x]
        fun z => Ntr z / (radSqP3 z) ^ 1 := by
      filter_upwards [isOpen_puncturedSpace3.mem_nhds hx] with z hz
      have hQz : radSqP3 z ≠ 0 := (radSqP3_pos hz).ne'
      rw [covTrace3_axisymmetric c_scale hode.admissible_r d q0 B S hz]
      dsimp only [Ntr, T0, T2]
      rw [pow_one]
      field_simp [hQz]
    rw [pderiv3_eq_of_eventuallyEq hev_tr idx]
    have hd_T0 := differentiableAt_comp_isoRhoOfRadius_norm hc hode.admissible_r hx
      hdT0.differentiableAt
    have hd_T2 := differentiableAt_comp_isoRhoOfRadius_norm hc hode.admissible_r hx
      hdT2.differentiableAt
    have hdQ := differentiableAt_radSqP3 x
    have hdz2 := (hasFDerivAt_coord3 2 x).differentiableAt
    have hdz2_sq : DifferentiableAt ℝ (fun z : Vec3 => (z 2) ^ 2) x := hdz2.pow 2
    have tr0 : DifferentiableAt ℝ (fun z => T0 (isoRhoOfRadius c_scale r ‖z‖) * radSqP3 z) x :=
      hd_T0.mul hdQ
    have tr2 : DifferentiableAt ℝ (fun z => T2 (isoRhoOfRadius c_scale r ‖z‖) * (z 2) ^ 2) x :=
      hd_T2.mul hdz2_sq
    have hdNtr : DifferentiableAt ℝ Ntr x := tr0.fun_add tr2
    rw [pderiv3_div_pow_radSqP3 idx hx hdNtr 1]
    have hpz2_sq : pderiv3 idx (fun z : Vec3 => (z 2) ^ 2) x =
        2 * x 2 * (if (2 : Fin 3) = idx then 1 else 0) := by
      have h1 : (fun z : Vec3 => (z 2) ^ 2) = fun z => z 2 * z 2 := by ext z; ring
      rw [h1, pderiv3_mul hdz2 hdz2 idx, pderiv3_coord]
      ring
    have hpNtr : pderiv3 idx Ntr x =
        (T0' * r ρ * x idx / radSqP3 x) * radSqP3 x + T0 ρ * (2 * x idx) +
        (T2' * r ρ * x idx / radSqP3 x) * (x 2) ^ 2 +
        T2 ρ * (2 * x 2 * (if (2 : Fin 3) = idx then 1 else 0)) := by
      dsimp only [Ntr]
      rw [pderiv3_add tr0 tr2 idx,
        pderiv3_mul hd_T0 hdQ idx,
        pderiv3_mul hd_T2 hdz2_sq idx,
        pderiv3_comp_isoRhoOfRadius_norm idx hc hode.admissible_r hx hdT0,
        pderiv3_comp_isoRhoOfRadius_norm idx hc hode.admissible_r hx hdT2,
        pderiv3_radSqP3, hpz2_sq]
      dsimp only [ρ]
      ring
    rw [hpNtr]
    dsimp only [Ntr, ρ]
    field_simp [hQ.ne']
    ring
  -- Combine `covDiv3` and `pderiv3 idx (covTrace3)`
  rw [hptr]
  clear hptr
  unfold covDiv3 axisymmetricG3
  have hk : ∀ b m : Fin 3, axisymmetricK3 c_scale r d q0 B S x b m =
         (F0 ρ * (if b = m then 1 else 0) * (radSqP3 x) ^ 2 +
          F1 ρ * ((x 2) ^ 2 * (if b = m then 1 else 0) * radSqP3 x) +
          F2 ρ * (x b * x m * radSqP3 x) +
          F3 ρ * ((x 2) ^ 2 * x b * x m) +
          F4 ρ * ((if b = 2 then 1 else 0) * (if m = 2 then 1 else 0)) * (radSqP3 x) ^ 2 +
          F5 ρ * (x 2 * (x b * (if m = 2 then 1 else 0) + x m * (if b = 2 then 1 else 0)) *
            radSqP3 x)) / (radSqP3 x) ^ 3 := by
    intro b m
    rw [axisymmetricK3_apply_div_Q3 c_scale r d q0 B S hx]
    dsimp only [F0,F1,F2,F3,F4,F5,ρ]
    ring
  simp_rw [conformalMetric3_inv_apply hΦ_pos.ne', hpk,
    christoffel3_conformalMetric3 hx hΦ_pos hdΦ,
    deriv_axisymmetricConformalFactor hc hode.admissible_r hode.deriv_r hu,
    hk]
  have hΦ_u : axisymmetricConformalFactor c_scale r ‖x‖ =
      (r (isoRhoOfRadius c_scale r ‖x‖)) ^ 2 / radSqP3 x :=
    axisymmetricConformalFactor_norm_eq r
  have hr_ne_u : r (isoRhoOfRadius c_scale r ‖x‖) ≠ 0 := hr_pos.ne'
  have hnorm_div :
      (2 * (r (isoRhoOfRadius c_scale r ‖x‖)) ^ 2 *
        (rp (isoRhoOfRadius c_scale r ‖x‖) - 1) / ‖x‖ ^ 3) /
        (2 * ‖x‖ * ((r (isoRhoOfRadius c_scale r ‖x‖)) ^ 2 / radSqP3 x)) =
      (rp (isoRhoOfRadius c_scale r ‖x‖) - 1) / radSqP3 x := by
    have hnorm4 : ‖x‖ ^ 4 = (radSqP3 x) ^ 2 := by
      rw [radSqP3_eq_norm_sq]; ring
    field_simp [hu.ne', hr_ne_u, hQ.ne']
    rw [hnorm4]
  simp_rw [hΦ_u, hnorm_div]
  have hred := momentum_reduce x (radSqP3 x) (r ρ) (rp ρ)
    (F0 ρ) (F1 ρ) (F2 ρ) (F3 ρ) (F4 ρ) (F5 ρ) F0' F1' F2' F3' F4' F5'
    (T0 ρ) (T2 ρ) T0' T2' hQ.ne' hr_pos.ne' rfl idx
  refine hred.trans ?_
  dsimp only [F0, F1, F2, F3, F4, F5, F0', F1', F2', F3', F4', F5', T0, T2, T0', T2',
    dp0, q0p0, Bp0]
  unfold axK0 axK1 axK2 axK3 axK4 axK5 axA0 axA2
  apply div_eq_zero_iff.mpr
  left
  field_simp [hr_pos.ne']
  ring

theorem satisfiesVacuumConstraints3_axisymmetric {c_scale : ℝ} (hc : 0 < c_scale)
    {r rp d q0 B S : ℝ → ℝ} (hode : SatisfiesAxisymmetricVacuumODE r rp d q0 B S) :
    SatisfiesVacuumConstraints3 (axisymmetricG3 c_scale r)
      (axisymmetricK3 c_scale r d q0 B S) puncturedSpace3 where
  riemannian x hx :=
    conformalMetric3_posDef
      (axisymmetricConformalFactor_pos hode.admissible_r (norm_pos_iff.mpr hx))
  symExtrinsic x _ := axisymmetricK3_isSymm c_scale r d q0 B S x
  hamiltonian x hx := by
    rw [scalarCurvature3_axisymmetricG3 hc hode hx]
    have htr := covTraceSq_sub_covNormSq_axisymmetric c_scale hode.admissible_r d q0 B S hx
    linarith
  momentum x hx idx := momentum_axisymmetric_eq_zero hc hode hx idx

end TruthMines.VacuumApparentHorizonPenrose
