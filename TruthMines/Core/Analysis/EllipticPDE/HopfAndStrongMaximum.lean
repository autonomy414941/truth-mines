/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Topology.Connected.Basic
public import TruthMines.Core.Analysis.EllipticPDE.Operator

/-!
# Hopf Boundary-Point Lemma and the Strong Maximum Principle

This module formalizes the Hopf boundary-point lemma and the strong maximum principle for
second-order linear uniformly elliptic operators in non-divergence form, following Gilbarg and
Trudinger, *Elliptic Partial Differential Equations of Second Order* (Chapter 3, Lemma 3.4 and
Theorem 3.5).

## Main results

* `HasInteriorBallCondition`: interior ball condition `Metric.ball y R ⊆ Ω` with `0 < R` and
  `x₀ ∈ Metric.sphere y R`.
* `hopf_lemma` (Gilbarg–Trudinger, Lemma 3.4): strict positive lower bound on outward difference
  quotients `(u x₀ - u (x₀ - t • ν)) / t` as `t → 0⁺` for every outward direction `ν` with
  `0 < ⟨ν, x₀ - y⟩`, proved via the radial exponential barrier
  `v(x) = exp (-α * ‖x - y‖²) - exp (-α * R²)` on the annulus `R / 2 < ‖x - y‖ < R`.
* `hopf_lemma_fderiv`: corollary giving `0 < D ν` whenever `HasFDerivAt u D x₀`.
* `strong_maximum_principle_local` and `strong_maximum_principle` (Gilbarg–Trudinger, Theorem 3.5):
  on any connected open set `Ω` (without assuming boundedness), if `L u ≥ 0` and `u` attains a
  maximum at an interior point `x₀ ∈ Ω` (with `0 ≤ u x₀` or `c = 0`), then `u` is constant on `Ω`.
* `strong_minimum_principle`: dual result for supersolutions `L u ≤ 0`.
* Direct specializations `harmonicOnNhd_hopf_lemma`, `harmonicOnNhd_hopf_lemma_fderiv`,
  `harmonicOnNhd_strong_maximum_principle`, and `harmonicOnNhd_strong_minimum_principle` for
  Mathlib's `InnerProductSpace.HarmonicOnNhd`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter InnerProductSpace Laplacian Metric Set
open scoped InnerProductSpace Topology

namespace TruthMines.Core.Analysis.EllipticPDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `Ω` satisfies the interior ball condition at `x₀` if there exists an open ball
`Metric.ball y R ⊆ Ω` of positive radius `0 < R` with `x₀ ∈ Metric.sphere y R`. -/
def HasInteriorBallCondition (Ω : Set E) (x₀ : E) : Prop :=
  ∃ y : E, ∃ R : ℝ, 0 < R ∧ Metric.ball y R ⊆ Ω ∧ x₀ ∈ Metric.sphere y R

/-- Strict nonpositive-`c` maximum principle helper: if `L w > 0` on a bounded open set `A` with
symmetric positive semidefinite principal part, `c ≤ 0`, and `w ≤ 0` on `frontier A`, then
`w ≤ 0` on `closure A`. -/
private theorem nonpos_of_strict_apply_pos_nonpos_c (L : SecondOrderLinearOperator E) {A : Set E}
    {w : E → ℝ}
    (hA : IsOpen A) (hbd : Bornology.IsBounded A)
    (hcont : ContinuousOn w (closure A)) (hw : ContDiffOn ℝ 2 w A)
    (hsym : ∀ x ∈ A, (L.A x).IsSymmetric)
    (hpsd : ∀ x ∈ A, ∀ ξ : E, 0 ≤ ⟪L.A x ξ, ξ⟫_ℝ)
    (hc : ∀ x ∈ A, L.c x ≤ 0)
    (hLw : ∀ x ∈ A, 0 < L.apply w x)
    (hbdry : ∀ y ∈ frontier A, w y ≤ 0) :
    ∀ x ∈ closure A, w x ≤ 0 := by
  intro x hx
  have hcomp : IsCompact (closure A) := hbd.isCompact_closure
  obtain ⟨xm, hxm_cl, hxm_max⟩ := hcomp.exists_isMaxOn ⟨x, hx⟩ hcont
  by_cases hxm_in : xm ∈ A
  · by_contra hgt
    push Not at hgt
    have hxm_pos : 0 < w xm := lt_of_lt_of_le hgt (hxm_max hx)
    have hlocal : IsLocalMax w xm :=
      hxm_max.isLocalMax (Filter.mem_of_superset (hA.mem_nhds hxm_in) subset_closure)
    have hcd : ContDiffAt ℝ 2 w xm := hw.contDiffAt (hA.mem_nhds hxm_in)
    have hle := L.apply_le_zeroOrder_of_isLocalMax hcd hlocal (hsym xm hxm_in) (hpsd xm hxm_in)
    have hcw : L.c xm * w xm ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hc xm hxm_in) hxm_pos.le
    linarith [hLw xm hxm_in]
  · have hxm_fr : xm ∈ frontier A := by
      rw [frontier, hA.interior_eq]
      exact ⟨hxm_cl, hxm_in⟩
    exact le_trans (hxm_max hx) (hbdry xm hxm_fr)

/-! ### Hopf Boundary-Point Lemma (Gilbarg–Trudinger, Lemma 3.4) -/

/-- **Hopf Boundary-Point Lemma (Gilbarg–Trudinger, Lemma 3.4):**
Let `Metric.ball y R` (`0 < R`) be an open ball with `x₀ ∈ Metric.sphere y R`, and let `u` be
continuous on `Metric.closedBall y R` and `C²` on `Metric.ball y R` with `u x < u x₀` for all
`x ∈ Metric.ball y R`. Suppose `L` is two-sided uniformly elliptic on `Metric.ball y R` with
bounded drift `‖b‖ ≤ B`, bounded zeroth-order coefficient `-C ≤ c ≤ 0`, `L u ≥ 0` on
`Metric.ball y R`, and either `0 ≤ u x₀` or `c = 0` on `Metric.ball y R`.

Then for every outward direction `ν : E` with `0 < ⟨ν, x₀ - y⟩`, there exists `δ > 0` such that
`δ ≤ (u x₀ - u (x₀ - t • ν)) / t` eventually as `t → 0⁺`. -/
theorem hopf_lemma (L : SecondOrderLinearOperator E) {y x₀ ν : E} {R lam Lam B C : ℝ}
    {u : E → ℝ}
    (hR : 0 < R) (hx₀ : x₀ ∈ Metric.sphere y R)
    (hcont : ContinuousOn u (Metric.closedBall y R))
    (hu : ContDiffOn ℝ 2 u (Metric.ball y R))
    (hell : L.IsUniformlyEllipticOn (Metric.ball y R) lam)
    (hLam : L.IsUpperBoundedPrincipalOn (Metric.ball y R) Lam)
    (hb : ∀ x ∈ Metric.ball y R, ‖L.b x‖ ≤ B)
    (hc_nonpos : ∀ x ∈ Metric.ball y R, L.c x ≤ 0)
    (hc_lower : ∀ x ∈ Metric.ball y R, -C ≤ L.c x)
    (hLu : ∀ x ∈ Metric.ball y R, 0 ≤ L.apply u x)
    (hstrict : ∀ x ∈ Metric.ball y R, u x < u x₀)
    (hsign : 0 ≤ u x₀ ∨ ∀ x ∈ Metric.ball y R, L.c x = 0)
    (hν : 0 < ⟪ν, x₀ - y⟫_ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, δ ≤ (u x₀ - u (x₀ - t • ν)) / t := by
  have hx₀_norm : ‖x₀ - y‖ = R := by
    rwa [Metric.mem_sphere, dist_eq_norm] at hx₀
  have hle_closedBall : ∀ z ∈ Metric.closedBall y R, u z ≤ u x₀ := by
    intro z hz
    have hz_cl : z ∈ closure (Metric.ball y R) := by
      rwa [closure_ball y hR.ne']
    have hcont_at : ContinuousWithinAt u (Metric.closedBall y R) z := hcont z hz
    have htend : Tendsto u (𝓝[Metric.ball y R] z) (𝓝 (u z)) :=
      hcont_at.mono ball_subset_closedBall
    have : (𝓝[Metric.ball y R] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (hstrict w hw).le
  let A : Set E := Metric.ball y R \ Metric.closedBall y (R / 2)
  have hA_open : IsOpen A := isOpen_ball.sdiff isClosed_closedBall
  have hA_bd : Bornology.IsBounded A := isBounded_ball.subset sdiff_subset
  have hA_sub_ball : A ⊆ Metric.ball y R := sdiff_subset
  have hclA_sub : closure A ⊆ Metric.closedBall y R :=
    closure_minimal (hA_sub_ball.trans ball_subset_closedBall) isClosed_closedBall
  have hfrA_sub : frontier A ⊆ Metric.sphere y R ∪ Metric.sphere y (R / 2) := by
    intro z hz
    rw [frontier, hA_open.interior_eq] at hz
    have hz_le : dist z y ≤ R := hclA_sub hz.1
    have hz_ge : R / 2 ≤ dist z y := by
      have hsub_ge : A ⊆ {w : E | R / 2 ≤ dist w y} := by
        intro w hw
        have hnot : ¬ dist w y ≤ R / 2 := hw.2
        exact (not_le.mp hnot).le
      have hclosed_ge : IsClosed {w : E | R / 2 ≤ dist w y} :=
        isClosed_le continuous_const (continuous_id.dist continuous_const)
      exact closure_minimal hsub_ge hclosed_ge hz.1
    by_cases hlt : dist z y < R
    · right
      rw [Metric.mem_sphere]
      have hle_half : dist z y ≤ R / 2 := by
        by_contra hgt
        exact hz.2 ⟨hlt, hgt⟩
      linarith
    · left
      rw [Metric.mem_sphere]
      linarith
  have hlam : 0 < lam := hell.1
  let MA : ℝ := max ((Module.finrank ℝ E : ℝ) * Lam) 0
  let B' : ℝ := max B 0
  let C' : ℝ := max C 0
  have hMA_nonneg : 0 ≤ MA := le_max_right _ _
  have hB'_nonneg : 0 ≤ B' := le_max_right _ _
  have hC'_nonneg : 0 ≤ C' := le_max_right _ _
  let α : ℝ := (2 * (MA + B' * R) + C' + 1) / (lam * R ^ 2) + 1
  have hα_ge_one : 1 ≤ α := by
    have hnum : 0 ≤ 2 * (MA + B' * R) + C' + 1 := by positivity
    have hden : 0 < lam * R ^ 2 := by positivity
    have hdiv : 0 ≤ (2 * (MA + B' * R) + C' + 1) / (lam * R ^ 2) := div_nonneg hnum hden.le
    linarith
  have hα_pos : 0 < α := by linarith
  let v : E → ℝ := fun z => Real.exp (-α * ‖z - y‖ ^ 2) - Real.exp (-α * R ^ 2)
  have hv_cd : ContDiff ℝ 2 v :=
    (SecondOrderLinearOperator.contDiff_exp_neg_norm_sq α y).sub contDiff_const
  have hLv_pos : ∀ z ∈ A, 0 < L.apply v z := by
    intro z hz
    have hz_ball : z ∈ Metric.ball y R := hA_sub_ball hz
    have hz_lt : ‖z - y‖ < R := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz_ball
    have hz_gt : R / 2 < ‖z - y‖ := by
      have hnot : ¬ dist z y ≤ R / 2 := hz.2
      rw [dist_eq_norm] at hnot
      linarith
    have hcd1 : ContDiffAt ℝ 2 (fun w : E => Real.exp (-α * ‖w - y‖ ^ 2)) z :=
      (SecondOrderLinearOperator.contDiff_exp_neg_norm_sq α y).contDiffAt
    have hcd2 : ContDiffAt ℝ 2 (fun _ : E => Real.exp (-α * R ^ 2)) z := contDiffAt_const
    have hv_eq : v = (fun w => Real.exp (-α * ‖w - y‖ ^ 2)) - fun _ => Real.exp (-α * R ^ 2) := rfl
    rw [hv_eq, L.apply_sub hcd1 hcd2, L.apply_const,
      L.apply_exp_neg_norm_sq α y z (hell.isSymmetric_at hz_ball)]
    have hquad : lam * (R / 2) ^ 2 ≤ ⟪L.A z (z - y), z - y⟫_ℝ := by
      have h1 : lam * ‖z - y‖ ^ 2 ≤ ⟪L.A z (z - y), z - y⟫_ℝ := (hell.2 z hz_ball).2 (z - y)
      have hsq : (R / 2) ^ 2 ≤ ‖z - y‖ ^ 2 := by nlinarith
      nlinarith
    have htr : (L.A z).trace ℝ E ≤ MA :=
      le_trans (SecondOrderLinearOperator.trace_le_finrank_mul (hLam z hz_ball)) (le_max_left _ _)
    have hdrift : ⟪z - y, L.b z⟫_ℝ ≤ B' * R := by
      calc
        ⟪z - y, L.b z⟫_ℝ ≤ |⟪z - y, L.b z⟫_ℝ| := le_abs_self _
        _ ≤ ‖z - y‖ * ‖L.b z‖ := abs_real_inner_le_norm (z - y) (L.b z)
        _ ≤ R * B' := by
          have hb1 : ‖L.b z‖ ≤ B' := le_trans (hb z hz_ball) (le_max_left _ _)
          exact mul_le_mul hz_lt.le hb1 (norm_nonneg _) hR.le
        _ = B' * R := mul_comm _ _
    have hc_ge : -C' ≤ L.c z := by
      have h1 : -C ≤ L.c z := hc_lower z hz_ball
      have h2 : C ≤ C' := le_max_left C 0
      linarith
    have htail_nonneg : 0 ≤ -(L.c z * Real.exp (-α * R ^ 2)) := by
      have h1 : L.c z * Real.exp (-α * R ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (hc_nonpos z hz_ball) (Real.exp_pos _).le
      linarith
    have hbrack_pos : 0 < 4 * α ^ 2 * ⟪L.A z (z - y), z - y⟫_ℝ -
        2 * α * ((L.A z).trace ℝ E + ⟪z - y, L.b z⟫_ℝ) + L.c z := by
      have h1 : α ^ 2 * (lam * R ^ 2) ≤ 4 * α ^ 2 * ⟪L.A z (z - y), z - y⟫_ℝ := by
        have h4 : 4 * (R / 2) ^ 2 = R ^ 2 := by ring
        nlinarith [sq_nonneg α]
      have h2 : 2 * α * ((L.A z).trace ℝ E + ⟪z - y, L.b z⟫_ℝ) ≤ 2 * α * (MA + B' * R) := by
        nlinarith
      have hα_mul : 2 * (MA + B' * R) + C' + 1 ≤ α * (lam * R ^ 2) := by
        have hden : 0 < lam * R ^ 2 := by positivity
        dsimp only [α]
        rw [add_mul, div_mul_cancel₀ _ hden.ne']
        linarith
      have hα_sq : α * (2 * (MA + B' * R) + C' + 1) ≤ α ^ 2 * (lam * R ^ 2) := by
        nlinarith
      nlinarith
    have hprod_pos : 0 < Real.exp (-α * ‖z - y‖ ^ 2) *
        (4 * α ^ 2 * ⟪L.A z (z - y), z - y⟫_ℝ -
          2 * α * ((L.A z).trace ℝ E + ⟪z - y, L.b z⟫_ℝ) + L.c z) :=
      mul_pos (Real.exp_pos _) hbrack_pos
    linarith
  have hhalf_ne : (Metric.sphere y (R / 2)).Nonempty := by
    refine ⟨y + (1 / 2 : ℝ) • (x₀ - y), ?_⟩
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hx₀_norm]
    ring
  have hhalf_sub : Metric.sphere y (R / 2) ⊆ Metric.ball y R := by
    intro z hz
    rw [Metric.mem_sphere] at hz
    rw [Metric.mem_ball, hz]
    linarith
  have hhalf_comp : IsCompact (Metric.sphere y (R / 2)) := isCompact_sphere y (R / 2)
  obtain ⟨zs, hzs_sph, hzs_max⟩ :=
    hhalf_comp.exists_isMaxOn hhalf_ne (hcont.mono (hhalf_sub.trans ball_subset_closedBall))
  have hη_pos : 0 < u x₀ - u zs := sub_pos.mpr (hstrict zs (hhalf_sub hzs_sph))
  let V0 : ℝ := Real.exp (-α * (R / 2) ^ 2) - Real.exp (-α * R ^ 2)
  have hV0_pos : 0 < V0 := by
    dsimp only [V0]
    have hsq : (R / 2) ^ 2 < R ^ 2 := by nlinarith
    have hexp : Real.exp (-α * R ^ 2) < Real.exp (-α * (R / 2) ^ 2) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    linarith
  let ε : ℝ := (u x₀ - u zs) / V0
  have hε_pos : 0 < ε := div_pos hη_pos hV0_pos
  let w : E → ℝ := fun z => u z - u x₀ + ε * v z
  have hw_cont : ContinuousOn w (closure A) :=
    ((hcont.mono hclA_sub).sub continuousOn_const).add
      (continuousOn_const.mul hv_cd.continuous.continuousOn)
  have hw_cd : ContDiffOn ℝ 2 w A :=
    ((hu.mono hA_sub_ball).sub contDiffOn_const).add (contDiffOn_const.mul hv_cd.contDiffOn)
  have hLw_pos : ∀ z ∈ A, 0 < L.apply w z := by
    intro z hz
    have hz_ball : z ∈ Metric.ball y R := hA_sub_ball hz
    have huz : ContDiffAt ℝ 2 u z := hu.contDiffAt (isOpen_ball.mem_nhds hz_ball)
    have hcz : ContDiffAt ℝ 2 (fun _ : E => u x₀) z := contDiffAt_const
    have hvz : ContDiffAt ℝ 2 v z := hv_cd.contDiffAt
    have hεvz : ContDiffAt ℝ 2 (ε • v) z := hvz.const_smul ε
    have huc : ContDiffAt ℝ 2 (u - fun _ => u x₀) z := huz.sub hcz
    have hw_eq : w = (u - fun _ => u x₀) + ε • v := rfl
    rw [hw_eq, L.apply_add huc hεvz, L.apply_sub huz hcz, L.apply_const,
      L.apply_smul ε hvz]
    have hterm_c : 0 ≤ -(L.c z * u x₀) := by
      rcases hsign with hu0 | hc0
      · have h1 : L.c z * u x₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hc_nonpos z hz_ball) hu0
        linarith
      · rw [hc0 z hz_ball, zero_mul, neg_zero]
    have h1 : 0 ≤ L.apply u z := hLu z hz_ball
    have h2 : 0 < ε * L.apply v z := mul_pos hε_pos (hLv_pos z hz)
    linarith
  have hw_bdry : ∀ z ∈ frontier A, w z ≤ 0 := by
    intro z hz
    rcases hfrA_sub hz with hzR | hzHalf
    · have hz_norm : ‖z - y‖ = R := by rwa [Metric.mem_sphere, dist_eq_norm] at hzR
      have hvz : v z = 0 := by simp [v, hz_norm]
      have huz : u z ≤ u x₀ := hle_closedBall z (sphere_subset_closedBall hzR)
      dsimp only [w]
      rw [hvz, mul_zero, add_zero]
      linarith
    · have hz_norm : ‖z - y‖ = R / 2 := by rwa [Metric.mem_sphere, dist_eq_norm] at hzHalf
      have hvz : v z = V0 := by simp [v, V0, hz_norm]
      have huz : u z ≤ u zs := hzs_max hzHalf
      dsimp only [w]
      rw [hvz]
      have hεV : ε * V0 = u x₀ - u zs := div_mul_cancel₀ _ hV0_pos.ne'
      linarith
  have hw_nonpos : ∀ z ∈ closure A, w z ≤ 0 :=
    nonpos_of_strict_apply_pos_nonpos_c L hA_open hA_bd hw_cont hw_cd
      (fun z hz => hell.isSymmetric_at (hA_sub_ball hz))
      (fun z hz => hell.nonneg_quadratic (hA_sub_ball hz))
      (fun z hz => hc_nonpos z (hA_sub_ball hz))
      hLw_pos hw_bdry
  have hmem_A_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, x₀ - t • ν ∈ A := by
    have hcont_d : Continuous (fun t : ℝ => dist (x₀ - t • ν) y) :=
      (continuous_const.sub (continuous_id.smul continuous_const)).dist continuous_const
    have hgt_half : ∀ᶠ t : ℝ in 𝓝[>] 0, R / 2 < dist (x₀ - t • ν) y := by
      have h0 : R / 2 < dist (x₀ - (0 : ℝ) • ν) y := by
        simp only [zero_smul, sub_zero, dist_eq_norm, hx₀_norm]
        linarith
      exact ((hcont_d.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds h0)
    have hlt_R : ∀ᶠ t : ℝ in 𝓝[>] 0, dist (x₀ - t • ν) y < R := by
      have hν_ne : ν ≠ 0 := by
        intro h0
        rw [h0, inner_zero_left] at hν
        exact lt_irrefl 0 hν
      have hν_sq_pos : 0 < ‖ν‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hν_ne)
      let T : ℝ := 2 * ⟪ν, x₀ - y⟫_ℝ / ‖ν‖ ^ 2
      have hT_pos : 0 < T := div_pos (by linarith) hν_sq_pos
      have hIoo : Ioo 0 T ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hT_pos
      filter_upwards [hIoo] with t ht
      rw [dist_eq_norm]
      have hsq_lt : ‖x₀ - t • ν - y‖ ^ 2 < R ^ 2 := by
        have hrew : x₀ - t • ν - y = (x₀ - y) - t • ν := by abel
        rw [hrew, norm_sub_sq_real, hx₀_norm, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1,
          real_inner_smul_right, real_inner_comm ν (x₀ - y)]
        have ht_lt : t * ‖ν‖ ^ 2 < 2 * ⟪ν, x₀ - y⟫_ℝ := (lt_div_iff₀ hν_sq_pos).mp ht.2
        nlinarith [ht.1]
      nlinarith [norm_nonneg (x₀ - t • ν - y)]
    filter_upwards [hgt_half, hlt_R] with t hgt hlt
    exact ⟨hlt, by simpa [Metric.mem_closedBall] using not_le.mpr hgt⟩
  let g : ℝ → ℝ := fun t => v (x₀ - t • ν)
  have hg0 : g 0 = 0 := by
    simp [g, v, hx₀_norm]
  have hg_deriv : HasDerivAt g (2 * α * Real.exp (-α * R ^ 2) * ⟪ν, x₀ - y⟫_ℝ) 0 := by
    have hpath : HasDerivAt (fun t : ℝ => x₀ - t • ν) (-ν) (0 : ℝ) := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const ν).const_sub x₀
    have hv_fderiv : HasFDerivAt v
        ((-2 * α * Real.exp (-α * R ^ 2)) • innerSL ℝ (x₀ - y)) (x₀ - (0 : ℝ) • ν) := by
      have h1 := SecondOrderLinearOperator.hasFDerivAt_exp_neg_norm_sq α y x₀
      rw [hx₀_norm] at h1
      simpa [v] using h1.sub_const (Real.exp (-α * R ^ 2))
    have hval : ((-2 * α * Real.exp (-α * R ^ 2)) • innerSL ℝ (x₀ - y)) (-ν) =
        2 * α * Real.exp (-α * R ^ 2) * ⟪ν, x₀ - y⟫_ℝ := by
      simp only [smul_apply, innerSL_apply_apply, inner_neg_right, smul_eq_mul, real_inner_comm]
      ring
    rw [← hval]
    exact hv_fderiv.comp_hasDerivAt (0 : ℝ) hpath
  have hslope : Tendsto (fun t : ℝ => ε * (g t / t)) (𝓝[>] 0)
      (𝓝 (ε * (2 * α * Real.exp (-α * R ^ 2) * ⟪ν, x₀ - y⟫_ℝ))) := by
    have h1 := hg_deriv.tendsto_slope_zero_right
    have h2 : Tendsto (fun t : ℝ => g t / t) (𝓝[>] 0)
        (𝓝 (2 * α * Real.exp (-α * R ^ 2) * ⟪ν, x₀ - y⟫_ℝ)) := by
      refine h1.congr fun t => ?_
      simp [hg0]
      ring
    exact h2.const_mul ε
  have hlim_pos : 0 < ε * (2 * α * Real.exp (-α * R ^ 2) * ⟪ν, x₀ - y⟫_ℝ) := by
    positivity
  let δ : ℝ := ε * (2 * α * Real.exp (-α * R ^ 2) * ⟪ν, x₀ - y⟫_ℝ) / 2
  have hδ_pos : 0 < δ := half_pos hlim_pos
  refine ⟨δ, hδ_pos, ?_⟩
  have hδ_lt : δ < ε * (2 * α * Real.exp (-α * R ^ 2) * ⟪ν, x₀ - y⟫_ℝ) := half_lt_self hlim_pos
  have hev_slope : ∀ᶠ t : ℝ in 𝓝[>] 0, δ < ε * (g t / t) :=
    hslope.eventually (Ioi_mem_nhds hδ_lt)
  filter_upwards [hmem_A_ev, hev_slope, self_mem_nhdsWithin] with t htA htslope htpos
  have hwt : w (x₀ - t • ν) ≤ 0 := hw_nonpos (x₀ - t • ν) (subset_closure htA)
  dsimp only [w] at hwt
  have hquot : ε * (g t / t) ≤ (u x₀ - u (x₀ - t • ν)) / t := by
    have hmul : ε * g t ≤ u x₀ - u (x₀ - t • ν) := by
      dsimp only [g]
      linarith
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hmul htpos.le
  linarith

/-- **Hopf Boundary-Point Lemma (derivative form, Gilbarg–Trudinger Lemma 3.4):**
Under the hypotheses of `hopf_lemma`, if `u` is Fréchet differentiable at `x₀` with derivative `D`,
then `0 < D ν` for every outward direction `ν` with `0 < ⟨ν, x₀ - y⟩`. -/
theorem hopf_lemma_fderiv (L : SecondOrderLinearOperator E) {y x₀ ν : E} {R lam Lam B C : ℝ}
    {u : E → ℝ} {D : E →L[ℝ] ℝ}
    (hR : 0 < R) (hx₀ : x₀ ∈ Metric.sphere y R)
    (hcont : ContinuousOn u (Metric.closedBall y R))
    (hu : ContDiffOn ℝ 2 u (Metric.ball y R))
    (hell : L.IsUniformlyEllipticOn (Metric.ball y R) lam)
    (hLam : L.IsUpperBoundedPrincipalOn (Metric.ball y R) Lam)
    (hb : ∀ x ∈ Metric.ball y R, ‖L.b x‖ ≤ B)
    (hc_nonpos : ∀ x ∈ Metric.ball y R, L.c x ≤ 0)
    (hc_lower : ∀ x ∈ Metric.ball y R, -C ≤ L.c x)
    (hLu : ∀ x ∈ Metric.ball y R, 0 ≤ L.apply u x)
    (hstrict : ∀ x ∈ Metric.ball y R, u x < u x₀)
    (hsign : 0 ≤ u x₀ ∨ ∀ x ∈ Metric.ball y R, L.c x = 0)
    (hν : 0 < ⟪ν, x₀ - y⟫_ℝ)
    (hD : HasFDerivAt u D x₀) :
    0 < D ν := by
  obtain ⟨δ, hδ_pos, hev⟩ :=
    hopf_lemma L hR hx₀ hcont hu hell hLam hb hc_nonpos hc_lower hLu hstrict hsign hν
  have hpath : HasDerivAt (fun t : ℝ => x₀ - t • ν) (-ν) (0 : ℝ) := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const ν).const_sub x₀
  have hD' : HasFDerivAt u D (x₀ - (0 : ℝ) • ν) := by simpa using hD
  have hcomp := hD'.comp_hasDerivAt (0 : ℝ) hpath
  rw [map_neg] at hcomp
  have htend : Tendsto (fun t : ℝ => (u x₀ - u (x₀ - t • ν)) / t) (𝓝[>] 0) (𝓝 (D ν)) := by
    have h1 := hcomp.tendsto_slope_zero_right.neg
    have h2 : -(-D ν) = D ν := neg_neg _
    rw [h2] at h1
    refine h1.congr fun t => ?_
    simp only [Function.comp_apply, zero_add, zero_smul, sub_zero, smul_eq_mul]
    ring
  have hle : δ ≤ D ν := ge_of_tendsto htend hev
  linarith

/-- Packaged Hopf Boundary-Point Lemma via `HasInteriorBallCondition`:
if `Ω` satisfies the interior ball condition at `x₀`, `u` is continuous on `closure Ω` and `C²` on
`Ω` with `u x < u x₀` on `Ω`, `L u ≥ 0` on `Ω` under two-sided uniform ellipticity with bounded
`‖b‖` and bounded `c ≤ 0`, and `0 ≤ u x₀` or `c = 0`, then there exists an interior ball
`Metric.ball y R ⊆ Ω` with `x₀ ∈ Metric.sphere y R` such that `0 < D ν` for every outward
direction `ν` with `0 < ⟨ν, x₀ - y⟩` whenever `HasFDerivAt u D x₀`. -/
theorem hopf_lemma_of_interiorBallCondition (L : SecondOrderLinearOperator E) {Ω : Set E}
    {x₀ : E} {lam Lam B C : ℝ} {u : E → ℝ} {D : E →L[ℝ] ℝ}
    (hball : HasInteriorBallCondition Ω x₀)
    (hcont : ContinuousOn u (closure Ω))
    (hu : ContDiffOn ℝ 2 u Ω)
    (hell : L.IsUniformlyEllipticOn Ω lam)
    (hLam : L.IsUpperBoundedPrincipalOn Ω Lam)
    (hb : ∀ x ∈ Ω, ‖L.b x‖ ≤ B)
    (hc_nonpos : ∀ x ∈ Ω, L.c x ≤ 0)
    (hc_lower : ∀ x ∈ Ω, -C ≤ L.c x)
    (hLu : ∀ x ∈ Ω, 0 ≤ L.apply u x)
    (hstrict : ∀ x ∈ Ω, u x < u x₀)
    (hsign : 0 ≤ u x₀ ∨ ∀ x ∈ Ω, L.c x = 0)
    (hD : HasFDerivAt u D x₀) :
    ∃ y : E, ∃ R : ℝ, 0 < R ∧ Metric.ball y R ⊆ Ω ∧ x₀ ∈ Metric.sphere y R ∧
      ∀ ν : E, 0 < ⟪ν, x₀ - y⟫_ℝ → 0 < D ν := by
  obtain ⟨y, R, hR, hsub, hx₀⟩ := hball
  have hcb_sub : Metric.closedBall y R ⊆ closure Ω := by
    rw [← closure_ball y hR.ne']
    exact closure_mono hsub
  refine ⟨y, R, hR, hsub, hx₀, fun ν hν => ?_⟩
  exact hopf_lemma_fderiv L hR hx₀ (hcont.mono hcb_sub) (hu.mono hsub)
    (hell.mono hsub) (hLam.mono hsub)
    (fun x hx => hb x (hsub hx))
    (fun x hx => hc_nonpos x (hsub hx))
    (fun x hx => hc_lower x (hsub hx))
    (fun x hx => hLu x (hsub hx))
    (fun x hx => hstrict x (hsub hx))
    (hsign.imp id fun hc0 x hx => hc0 x (hsub hx))
    hν hD

/-! ### Strong Maximum Principle (Gilbarg–Trudinger, Theorem 3.5) -/

/-- **Strong Maximum Principle (local-bounds version, Gilbarg–Trudinger Theorem 3.5):**
Let `Ω ⊆ E` be a connected open set (not necessarily bounded) and `u ∈ C²(Ω)` satisfy `L u ≥ 0` on
`Ω`. Assume that on every closed ball `Metric.closedBall y R ⊆ Ω` (`0 < R`), `L` is two-sided
uniformly elliptic with bounded `‖b‖` and bounded `c ≤ 0`. If `u` attains a maximum on `Ω` at some
`x₀ ∈ Ω` and either `0 ≤ u x₀` or `c = 0` on `Ω`, then `u` is constant on `Ω`. -/
theorem strong_maximum_principle_local (L : SecondOrderLinearOperator E) {Ω : Set E}
    {u : E → ℝ} {x₀ : E}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hu : ContDiffOn ℝ 2 u Ω)
    (hlocal : ∀ y : E, ∀ R : ℝ, 0 < R → Metric.closedBall y R ⊆ Ω →
      ∃ lam Lam B C : ℝ,
        L.IsUniformlyEllipticOn (Metric.ball y R) lam ∧
        L.IsUpperBoundedPrincipalOn (Metric.ball y R) Lam ∧
        (∀ x ∈ Metric.ball y R, ‖L.b x‖ ≤ B) ∧
        (∀ x ∈ Metric.ball y R, L.c x ≤ 0) ∧
        (∀ x ∈ Metric.ball y R, -C ≤ L.c x))
    (hLu : ∀ x ∈ Ω, 0 ≤ L.apply u x)
    (hx₀ : x₀ ∈ Ω) (hmax : IsMaxOn u Ω x₀)
    (hsign : 0 ≤ u x₀ ∨ ∀ x ∈ Ω, L.c x = 0) :
    ∀ x ∈ Ω, u x = u x₀ := by
  let M : ℝ := u x₀
  let S : Set E := {x ∈ Ω | u x = M}
  let U : Set E := {x ∈ Ω | u x < M}
  have hcont_Ω : ContinuousOn u Ω := hu.continuousOn
  have hU_open : IsOpen U := hcont_Ω.isOpen_inter_preimage hΩ isOpen_Iio
  by_contra hnot
  push Not at hnot
  obtain ⟨z₀, hz₀_Ω, hz₀_ne⟩ := hnot
  have hU_ne : U.Nonempty := ⟨z₀, hz₀_Ω, lt_of_le_of_ne (hmax hz₀_Ω) hz₀_ne⟩
  have hS_ne : S.Nonempty := ⟨x₀, hx₀, rfl⟩
  have hclU_inter_S : (closure U ∩ S).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcover : Ω ⊆ U ∪ (closure U)ᶜ := by
      intro x hx
      by_cases hxU : x ∈ U
      · exact Or.inl hxU
      · right
        intro hxcl
        have hxS : x ∈ S := ⟨hx, le_antisymm (hmax hx) (not_lt.mp fun hlt => hxU ⟨hx, hlt⟩)⟩
        have hmem : x ∈ closure U ∩ S := ⟨hxcl, hxS⟩
        rw [hemp] at hmem
        exact hmem
    have hne1 : (Ω ∩ U).Nonempty := ⟨z₀, hz₀_Ω, hz₀_Ω, lt_of_le_of_ne (hmax hz₀_Ω) hz₀_ne⟩
    have hne2 : (Ω ∩ (closure U)ᶜ).Nonempty := by
      refine ⟨x₀, hx₀, ?_⟩
      intro hxcl
      have hmem : x₀ ∈ closure U ∩ S := ⟨hxcl, hx₀, rfl⟩
      rw [hemp] at hmem
      exact hmem
    obtain ⟨w, _, hwU, hwnc⟩ := hconn U (closure U)ᶜ hU_open isClosed_closure.isOpen_compl
      hcover hne1 hne2
    exact hwnc (subset_closure hwU)
  obtain ⟨p, hp_clU, hp_S⟩ := hclU_inter_S
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hΩ p hp_S.1
  have hball_U_ne : (Metric.ball p (δ / 3) ∩ U).Nonempty :=
    Metric.mem_closure_iff.mp hp_clU (δ / 3) (by positivity) |> fun ⟨y, hyU, hyd⟩ =>
      ⟨y, by rwa [Metric.mem_ball, dist_comm], hyU⟩
  obtain ⟨y, hy_ball, hy_U⟩ := hball_U_ne
  let K : Set E := Metric.closedBall y (dist y p)
  have hK_sub : K ⊆ Ω := by
    intro w hw
    apply hδ_ball
    rw [Metric.mem_ball]
    have h1 : dist w y ≤ dist y p := hw
    have h2 : dist y p < δ / 3 := hy_ball
    have h3 : dist w p ≤ dist w y + dist y p := dist_triangle w y p
    linarith
  have hKS_ne : (K ∩ S).Nonempty := ⟨p, by simp [K, dist_comm], hp_S⟩
  have hKS_closed : IsClosed (K ∩ S) := by
    have heq : K ∩ S = K ∩ (u ⁻¹' {M}) := by
      ext w
      constructor
      · rintro ⟨hwK, _, hwu⟩
        exact ⟨hwK, hwu⟩
      · rintro ⟨hwK, hwu⟩
        exact ⟨hwK, hK_sub hwK, hwu⟩
    rw [heq]
    exact (hcont_Ω.mono hK_sub).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton
  have hKS_comp : IsCompact (K ∩ S) :=
    (isCompact_closedBall y (dist y p)).of_isClosed_subset hKS_closed inter_subset_left
  obtain ⟨xs, hxs_KS, hxs_min⟩ :=
    hKS_comp.exists_isMinOn hKS_ne (continuous_const.dist continuous_id).continuousOn
  let R : ℝ := dist y xs
  have hR_pos : 0 < R := by
    refine dist_pos.mpr ?_
    intro hyeq
    have hyM : u y = M := hyeq ▸ hxs_KS.2.2
    linarith [hy_U.2]
  have hcb_sub : Metric.closedBall y R ⊆ Ω := by
    intro w hw
    apply hK_sub
    have hxs_le : R ≤ dist y p := by
      have h1 : dist xs y ≤ dist y p := hxs_KS.1
      rwa [dist_comm] at h1
    exact le_trans hw hxs_le
  have hstrict : ∀ w ∈ Metric.ball y R, u w < u xs := by
    intro w hw
    have hw_Ω : w ∈ Ω := hcb_sub (ball_subset_closedBall hw)
    have hwu_le : u w ≤ M := hmax hw_Ω
    have hwu_ne : u w ≠ M := by
      intro heq
      have hw_K : w ∈ K := by
        have hxs_le : R ≤ dist y p := by
          have h1 : dist xs y ≤ dist y p := hxs_KS.1
          rwa [dist_comm] at h1
        exact le_trans (le_of_lt hw) hxs_le
      have hmin_le : dist y xs ≤ dist y w := hxs_min ⟨hw_K, hw_Ω, heq⟩
      have hw_lt : dist y w < dist y xs := by rwa [Metric.mem_ball, dist_comm] at hw
      linarith
    rw [hxs_KS.2.2]
    exact lt_of_le_of_ne hwu_le hwu_ne
  obtain ⟨lam, Lam, B, C, hell, hLam, hb, hc_nonpos, hc_lower⟩ := hlocal y R hR_pos hcb_sub
  have hxs_sph : xs ∈ Metric.sphere y R := by
    rw [Metric.mem_sphere, dist_comm]
  have hsign' : 0 ≤ u xs ∨ ∀ w ∈ Metric.ball y R, L.c w = 0 := by
    rw [hxs_KS.2.2]
    exact hsign.imp id fun hc0 w hw => hc0 w (hcb_sub (ball_subset_closedBall hw))
  have hν_pos : 0 < ⟪xs - y, xs - y⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, dist_comm]
    exact sq_pos_of_pos hR_pos
  have hxs_diff : HasFDerivAt u (fderiv ℝ u xs) xs :=
    ((hu.contDiffAt (hΩ.mem_nhds hxs_KS.2.1)).differentiableAt two_ne_zero).hasFDerivAt
  have hhopf : 0 < fderiv ℝ u xs (xs - y) :=
    hopf_lemma_fderiv L hR_pos hxs_sph (hcont_Ω.mono hcb_sub)
      (hu.mono (ball_subset_closedBall.trans hcb_sub))
      hell hLam hb hc_nonpos hc_lower
      (fun w hw => hLu w (hcb_sub (ball_subset_closedBall hw)))
      hstrict hsign' hν_pos hxs_diff
  have hxs_localMax : IsLocalMax u xs := by
    have hmax_xs : IsMaxOn u Ω xs := fun w hw => by
      rw [hxs_KS.2.2]
      exact hmax hw
    exact hmax_xs.isLocalMax (hΩ.mem_nhds hxs_KS.2.1)
  have hfd_zero : fderiv ℝ u xs = 0 := hxs_localMax.fderiv_eq_zero
  rw [hfd_zero, zero_apply] at hhopf
  exact lt_irrefl 0 hhopf

/-- **Strong Maximum Principle (global-bounds version, Gilbarg–Trudinger Theorem 3.5):**
On any connected open set `Ω`, if `L` is two-sided uniformly elliptic with bounded `‖b‖` and
bounded `c ≤ 0`, `L u ≥ 0`, and `u` attains a maximum at `x₀ ∈ Ω` (with `0 ≤ u x₀` or `c = 0`),
then `u` is constant on `Ω`. -/
theorem strong_maximum_principle (L : SecondOrderLinearOperator E) {Ω : Set E}
    {u : E → ℝ} {x₀ : E} {lam Lam B C : ℝ}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hu : ContDiffOn ℝ 2 u Ω)
    (hell : L.IsUniformlyEllipticOn Ω lam)
    (hLam : L.IsUpperBoundedPrincipalOn Ω Lam)
    (hb : ∀ x ∈ Ω, ‖L.b x‖ ≤ B)
    (hc_nonpos : ∀ x ∈ Ω, L.c x ≤ 0)
    (hc_lower : ∀ x ∈ Ω, -C ≤ L.c x)
    (hLu : ∀ x ∈ Ω, 0 ≤ L.apply u x)
    (hx₀ : x₀ ∈ Ω) (hmax : IsMaxOn u Ω x₀)
    (hsign : 0 ≤ u x₀ ∨ ∀ x ∈ Ω, L.c x = 0) :
    ∀ x ∈ Ω, u x = u x₀ :=
  strong_maximum_principle_local L hΩ hconn hu
    (fun _ _ _ hcb =>
      ⟨lam, Lam, B, C,
        hell.mono (ball_subset_closedBall.trans hcb),
        hLam.mono (ball_subset_closedBall.trans hcb),
        fun x hx => hb x (hcb (ball_subset_closedBall hx)),
        fun x hx => hc_nonpos x (hcb (ball_subset_closedBall hx)),
        fun x hx => hc_lower x (hcb (ball_subset_closedBall hx))⟩)
    hLu hx₀ hmax hsign

/-- **Strong Minimum Principle (Gilbarg–Trudinger, Theorem 3.5 dual):**
On any connected open set `Ω`, if `L` is two-sided uniformly elliptic with bounded `‖b‖` and
bounded `c ≤ 0`, `L u ≤ 0`, and `u` attains a minimum at `x₀ ∈ Ω` (with `u x₀ ≤ 0` or `c = 0`),
then `u` is constant on `Ω`. -/
theorem strong_minimum_principle (L : SecondOrderLinearOperator E) {Ω : Set E}
    {u : E → ℝ} {x₀ : E} {lam Lam B C : ℝ}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hu : ContDiffOn ℝ 2 u Ω)
    (hell : L.IsUniformlyEllipticOn Ω lam)
    (hLam : L.IsUpperBoundedPrincipalOn Ω Lam)
    (hb : ∀ x ∈ Ω, ‖L.b x‖ ≤ B)
    (hc_nonpos : ∀ x ∈ Ω, L.c x ≤ 0)
    (hc_lower : ∀ x ∈ Ω, -C ≤ L.c x)
    (hLu : ∀ x ∈ Ω, L.apply u x ≤ 0)
    (hx₀ : x₀ ∈ Ω) (hmin : IsMinOn u Ω x₀)
    (hsign : u x₀ ≤ 0 ∨ ∀ x ∈ Ω, L.c x = 0) :
    ∀ x ∈ Ω, u x = u x₀ := by
  intro x hx
  have h := strong_maximum_principle L (u := -u) hΩ hconn hu.neg hell hLam hb hc_nonpos hc_lower
    (fun z hz => by rw [L.apply_neg]; linarith [hLu z hz])
    hx₀ hmin.neg (hsign.imp (fun h0 => by simp only [Pi.neg_apply]; linarith) id) x hx
  simp only [Pi.neg_apply] at h
  linarith

/-! ### Direct Specializations to Mathlib's `InnerProductSpace.HarmonicOnNhd` -/

/-- Hopf Boundary-Point Lemma for harmonic functions (`InnerProductSpace.HarmonicOnNhd`). -/
theorem harmonicOnNhd_hopf_lemma {y x₀ ν : E} {R : ℝ} {u : E → ℝ}
    (hR : 0 < R) (hx₀ : x₀ ∈ Metric.sphere y R)
    (hcont : ContinuousOn u (Metric.closedBall y R))
    (hu : HarmonicOnNhd u (Metric.ball y R))
    (hstrict : ∀ x ∈ Metric.ball y R, u x < u x₀)
    (hν : 0 < ⟪ν, x₀ - y⟫_ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, δ ≤ (u x₀ - u (x₀ - t • ν)) / t :=
  hopf_lemma (laplacianOperator E) (lam := 1) (Lam := 1) (B := 0) (C := 0)
    hR hx₀ hcont hu.contDiffOn
    (SecondOrderLinearOperator.laplacianOperator_isUniformlyEllipticOn _)
    (SecondOrderLinearOperator.laplacianOperator_isUpperBoundedPrincipalOn _)
    (fun _ _ => by simp [laplacianOperator])
    (fun _ _ => le_rfl)
    (fun _ _ => by simp [laplacianOperator])
    (fun z hz => by
      rw [SecondOrderLinearOperator.laplacianOperator_apply, (hu z hz).2.self_of_nhds]
      simp)
    hstrict (Or.inr fun _ _ => rfl) hν

/-- Hopf Boundary-Point Lemma (derivative form) for harmonic functions. -/
theorem harmonicOnNhd_hopf_lemma_fderiv {y x₀ ν : E} {R : ℝ} {u : E → ℝ} {D : E →L[ℝ] ℝ}
    (hR : 0 < R) (hx₀ : x₀ ∈ Metric.sphere y R)
    (hcont : ContinuousOn u (Metric.closedBall y R))
    (hu : HarmonicOnNhd u (Metric.ball y R))
    (hstrict : ∀ x ∈ Metric.ball y R, u x < u x₀)
    (hν : 0 < ⟪ν, x₀ - y⟫_ℝ)
    (hD : HasFDerivAt u D x₀) :
    0 < D ν :=
  hopf_lemma_fderiv (laplacianOperator E) (lam := 1) (Lam := 1) (B := 0) (C := 0)
    hR hx₀ hcont hu.contDiffOn
    (SecondOrderLinearOperator.laplacianOperator_isUniformlyEllipticOn _)
    (SecondOrderLinearOperator.laplacianOperator_isUpperBoundedPrincipalOn _)
    (fun _ _ => by simp [laplacianOperator])
    (fun _ _ => le_rfl)
    (fun _ _ => by simp [laplacianOperator])
    (fun z hz => by
      rw [SecondOrderLinearOperator.laplacianOperator_apply, (hu z hz).2.self_of_nhds]
      simp)
    hstrict (Or.inr fun _ _ => rfl) hν hD

/-- **Strong Maximum Principle for harmonic functions (`InnerProductSpace.HarmonicOnNhd`):**
A real-valued harmonic function on a connected open set `Ω` that attains a maximum at an interior
point `x₀ ∈ Ω` is constant on `Ω`. -/
theorem harmonicOnNhd_strong_maximum_principle {Ω : Set E} {u : E → ℝ} {x₀ : E}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hu : HarmonicOnNhd u Ω)
    (hx₀ : x₀ ∈ Ω) (hmax : IsMaxOn u Ω x₀) :
    ∀ x ∈ Ω, u x = u x₀ :=
  strong_maximum_principle (laplacianOperator E) (lam := 1) (Lam := 1) (B := 0) (C := 0)
    hΩ hconn hu.contDiffOn
    (SecondOrderLinearOperator.laplacianOperator_isUniformlyEllipticOn Ω)
    (SecondOrderLinearOperator.laplacianOperator_isUpperBoundedPrincipalOn Ω)
    (fun _ _ => by simp [laplacianOperator])
    (fun _ _ => le_rfl)
    (fun _ _ => by simp [laplacianOperator])
    (fun z hz => by
      rw [SecondOrderLinearOperator.laplacianOperator_apply, (hu z hz).2.self_of_nhds]
      simp)
    hx₀ hmax (Or.inr fun _ _ => rfl)

/-- **Strong Minimum Principle for harmonic functions (`InnerProductSpace.HarmonicOnNhd`):**
A real-valued harmonic function on a connected open set `Ω` that attains a minimum at an interior
point `x₀ ∈ Ω` is constant on `Ω`. -/
theorem harmonicOnNhd_strong_minimum_principle {Ω : Set E} {u : E → ℝ} {x₀ : E}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hu : HarmonicOnNhd u Ω)
    (hx₀ : x₀ ∈ Ω) (hmin : IsMinOn u Ω x₀) :
    ∀ x ∈ Ω, u x = u x₀ :=
  strong_minimum_principle (laplacianOperator E) (lam := 1) (Lam := 1) (B := 0) (C := 0)
    hΩ hconn hu.contDiffOn
    (SecondOrderLinearOperator.laplacianOperator_isUniformlyEllipticOn Ω)
    (SecondOrderLinearOperator.laplacianOperator_isUpperBoundedPrincipalOn Ω)
    (fun _ _ => by simp [laplacianOperator])
    (fun _ _ => le_rfl)
    (fun _ _ => by simp [laplacianOperator])
    (fun z hz => by
      rw [SecondOrderLinearOperator.laplacianOperator_apply, (hu z hz).2.self_of_nhds]
      simp)
    hx₀ hmin (Or.inr fun _ _ => rfl)

end TruthMines.Core.Analysis.EllipticPDE
