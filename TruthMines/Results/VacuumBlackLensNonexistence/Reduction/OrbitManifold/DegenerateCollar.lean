module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.DegenerateCollarBase
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Tactic.Ring

/-!
# Degenerate (`κ = 0`) Circular Gaussian-Null Collar Package (`DegenerateCollar.lean`)

Completes the construction of `DegenerateCollarData S vL vR hm.shrinkEps` from `DegenerateCollarBase`:

1. **`HorizonMeridianData.shrinkEps`** and 2D double Hadamard division helpers
   (`hadamardDivSnd_eq_deriv`, `double_hadamardDivSnd_even`, `double_hadamardDivSnd_odd`).
2. **Pole derivative vanishing `pole_fC_deriv_zero`** (`∂_s (v · fC_raw) = 0` at both poles) via
   `AtlasChart.projected_covariant_action_vec`, `hasDerivAt_bilinear_comp`, and the Killing
   equations `Φ₁_killing_DM` / `Φ₂_killing_DM`.
3. **Unit polar curvature `pole_phi00_eq_one`** (`(vᵀ f v) / (s - s₀)² → 1` at `l = 0, s → s₀`)
   via `horizonPoleChart_exists`, `local_diffeo_of_bijective_mfderiv`, and
   `HasDerivAt.tendsto_slope_zero`.
4. **Two-strip reduced Cramer gluing** producing smooth globally well-defined `a`, `C`, `β` on
   `(-ε_l, l₀ + ε_l) × (-hm'.ε, hm'.L_H + hm'.ε)` with exact pole parities and `β > 0`, `det f > 0`.
5. **5D pure-vacuum coordinate Ricci bridge `coordinate_ricci5_of_chart`** transferring `S.vacuum`
   to `ricci5 gn.metricGN (l, s) i j = 0` via `AtlasChart.metricInChart_compatible_rate`,
   `AtlasChart.connectionSymbol_symmetric`, and `AtlasChart.ricciTensor_basis`.
6. **Final export `degenerateCollarData_exists`** assembling `SmoothGaussianNullCollar` and
   `DegenerateCollarData S vL vR hm.shrinkEps`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle Filter Manifold Matrix Metric Set Topology
open scoped ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction

noncomputable section

/-- Shrink `hm.ε` to `min (hm.ε / 2) (hm.L_H / 4)` so that `[-ε', L_H + ε']` lies compactly inside
the original meridian domain `(-hm.ε, hm.L_H + hm.ε)` and pole reflection neighborhoods of width
`ε'` stay strictly separated across `L_H / 2`. Leaves `L_H`, `s`, and `γ` definitionally equal. -/
def HorizonMeridianData.shrinkEps {S : SmoothVacuumBlackHoleExterior} {vL vR : ℤ × ℤ}
    (hm : HorizonMeridianData S vL vR) : HorizonMeridianData S vL vR where
  L_H := hm.L_H
  L_H_pos := hm.L_H_pos
  ε := min (hm.ε / 2) (hm.L_H / 4)
  ε_pos := lt_min (half_pos hm.ε_pos) (by linarith [hm.L_H_pos])
  s := hm.s
  s_cont := hm.s_cont
  s_mem := hm.s_mem
  s_smooth_open := hm.s_smooth_open
  s_axial := hm.s_axial
  s_pole_left := hm.s_pole_left
  s_pole_right := hm.s_pole_right
  s_open_regular := hm.s_open_regular
  γ := hm.γ
  γ_smooth := hm.γ_smooth.mono fun t ht => by
    have hlt : min (hm.ε / 2) (hm.L_H / 4) < hm.ε :=
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self hm.ε_pos)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  s_γ := hm.s_γ
  orbit_surj := hm.orbit_surj
  γ_orth₁ := fun t ht => hm.γ_orth₁ t <| by
    have hlt : min (hm.ε / 2) (hm.L_H / 4) < hm.ε :=
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self hm.ε_pos)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  γ_orth₂ := fun t ht => hm.γ_orth₂ t <| by
    have hlt : min (hm.ε / 2) (hm.L_H / 4) < hm.ε :=
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self hm.ε_pos)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  γ_unit_speed := fun t ht => hm.γ_unit_speed t <| by
    have hlt : min (hm.ε / 2) (hm.L_H / 4) < hm.ε :=
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self hm.ε_pos)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  γ_reflect_left := fun t ht => hm.γ_reflect_left t <|
    lt_of_lt_of_le ht ((min_le_left _ _).trans (half_lt_self hm.ε_pos).le)
  γ_reflect_right := fun t ht => hm.γ_reflect_right t <|
    lt_of_lt_of_le ht ((min_le_left _ _).trans (half_lt_self hm.ε_pos).le)

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold

noncomputable section

/-! ## Section 1: 2D Double Hadamard Division Helpers -/

section HadamardHelpers

theorem hadamardDivSnd_eq_deriv {a b c d s₀ : ℝ} (hs₀ : s₀ ∈ Ioo c d)
    {g : ℝ → ℝ → ℝ} (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2) (Ioo a b ×ˢ Ioo c d))
    {l D : ℝ} (hl : l ∈ Ioo a b) (hD : HasDerivAt (fun u => g l u) D s₀) :
    hadamardDivSnd s₀ g l s₀ = D := by
  have h1 : hadamardDivSnd s₀ g l s₀ =
      fderiv ℝ (fun p : ℝ × ℝ => g p.2 (s₀ + p.1)) (0, l) (1, 0) := by
    unfold hadamardDivSnd
    rw [sub_self, hadamardDivFst_zero]
  rw [h1]
  have hgd : DifferentiableAt ℝ (fun p : ℝ × ℝ => g p.1 p.2) (l, s₀) :=
    (hg.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hl, hs₀⟩)).differentiableAt (by simp)
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hφ : HasFDerivAt (fun p : ℝ × ℝ => (p.2, s₀ + p.1)) L (0, l) := by
    have hfst : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, l) :=
      hasFDerivAt_snd
    have hsnd : HasFDerivAt (fun p : ℝ × ℝ => s₀ + p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, l) := by
      simpa using (hasFDerivAt_const s₀ ((0 : ℝ), l)).fun_add (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    exact hfst.prodMk hsnd
  have hcomp : HasFDerivAt (fun p : ℝ × ℝ => g p.2 (s₀ + p.1))
      ((fderiv ℝ (fun p : ℝ × ℝ => g p.1 p.2) (l, s₀)).comp L) (0, l) := by
    have hgd' : HasFDerivAt (fun p : ℝ × ℝ => g p.1 p.2)
        (fderiv ℝ (fun p : ℝ × ℝ => g p.1 p.2) (l, s₀)) (l, s₀ + 0) := by
      simpa only [add_zero] using hgd.hasFDerivAt
    exact hgd'.comp (0, l) hφ
  rw [hcomp.fderiv]
  have hL10 : L (1, 0) = ((0 : ℝ), (1 : ℝ)) := rfl
  change fderiv ℝ (fun p : ℝ × ℝ => g p.1 p.2) (l, s₀) (L (1, 0)) = D
  rw [hL10]
  have hd_u : HasDerivAt (fun u => g l u)
      (fderiv ℝ (fun p : ℝ × ℝ => g p.1 p.2) (l, s₀) (0, 1)) s₀ :=
    hgd.hasFDerivAt.comp_hasDerivAt s₀ ((hasDerivAt_const s₀ l).prodMk (hasDerivAt_id' s₀))
  exact hd_u.unique hD

theorem double_hadamardDivSnd_even {a b c d s₀ ε : ℝ} (hs₀ : s₀ ∈ Ioo c d) (hε : 0 < ε)
    (hεc : c ≤ s₀ - ε) (hεd : s₀ + ε ≤ d)
    {g : ℝ → ℝ → ℝ} (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2) (Ioo a b ×ˢ Ioo c d))
    (h0 : ∀ l ∈ Ioo a b, g l s₀ = 0)
    (heven : ∀ l ∈ Ioo a b, ∀ t, |t| < ε → g l (s₀ - t) = g l (s₀ + t)) :
    let g₂ := hadamardDivSnd s₀ (hadamardDivSnd s₀ g)
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g₂ p.1 p.2) (Ioo a b ×ˢ Ioo c d) ∧
    (∀ l ∈ Ioo a b, ∀ s ∈ Ioo c d, (s - s₀) ^ 2 * g₂ l s = g l s) ∧
    (∀ l ∈ Ioo a b, ∀ t, |t| < ε → g₂ l (s₀ - t) = g₂ l (s₀ + t)) := by
  let g₁ := hadamardDivSnd s₀ g
  let g₂ := hadamardDivSnd s₀ g₁
  have hg₁_sm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g₁ p.1 p.2) (Ioo a b ×ˢ Ioo c d) :=
    hadamardDivSnd_smooth hs₀ hg
  have hg₁_odd : ∀ l ∈ Ioo a b, ∀ t, |t| < ε → g₁ l (s₀ - t) = -g₁ l (s₀ + t) := fun l hl t ht => by
    have h := hadamardDivSnd_parity (σ := 1) hs₀ hε hεc hεd hg hl
      (fun u hu => by simpa only [one_mul] using heven l hl u hu) ht
    simpa using h
  have hg₁_0 : ∀ l ∈ Ioo a b, g₁ l s₀ = 0 := fun l hl => by
    have h := hg₁_odd l hl 0 (by simpa using hε)
    simp only [sub_zero, add_zero] at h
    linarith
  refine ⟨hadamardDivSnd_smooth hs₀ hg₁_sm, fun l hl s hs => ?_, fun l hl t ht => ?_⟩
  · have h1 := hadamardDivSnd_mul hs₀ hg hl hs (h0 l hl)
    have h2 := hadamardDivSnd_mul hs₀ hg₁_sm hl hs (hg₁_0 l hl)
    calc (s - s₀) ^ 2 * g₂ l s = (s - s₀) * ((s - s₀) * g₂ l s) := by ring
      _ = (s - s₀) * g₁ l s := by rw [h2]
      _ = g l s := h1
  · have h := hadamardDivSnd_parity (σ := -1) hs₀ hε hεc hεd hg₁_sm hl
      (fun u hu => by simpa using hg₁_odd l hl u hu) ht
    simpa using h

theorem double_hadamardDivSnd_odd {a b c d s₀ ε : ℝ} (hs₀ : s₀ ∈ Ioo c d) (hε : 0 < ε)
    (hεc : c ≤ s₀ - ε) (hεd : s₀ + ε ≤ d)
    {g : ℝ → ℝ → ℝ} (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2) (Ioo a b ×ˢ Ioo c d))
    (hodd : ∀ l ∈ Ioo a b, ∀ t, |t| < ε → g l (s₀ - t) = -g l (s₀ + t))
    (hd0 : ∀ l ∈ Ioo a b, HasDerivAt (fun u => g l u) 0 s₀) :
    let g₂ := hadamardDivSnd s₀ (hadamardDivSnd s₀ g)
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g₂ p.1 p.2) (Ioo a b ×ˢ Ioo c d) ∧
    (∀ l ∈ Ioo a b, ∀ s ∈ Ioo c d, (s - s₀) ^ 2 * g₂ l s = g l s) ∧
    (∀ l ∈ Ioo a b, ∀ t, |t| < ε → g₂ l (s₀ - t) = -g₂ l (s₀ + t)) := by
  let g₁ := hadamardDivSnd s₀ g
  let g₂ := hadamardDivSnd s₀ g₁
  have hg₀ : ∀ l ∈ Ioo a b, g l s₀ = 0 := fun l hl => by
    have h := hodd l hl 0 (by simpa using hε)
    simp only [sub_zero, add_zero] at h
    linarith
  have hg₁_sm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g₁ p.1 p.2) (Ioo a b ×ˢ Ioo c d) :=
    hadamardDivSnd_smooth hs₀ hg
  have hg₁_even : ∀ l ∈ Ioo a b, ∀ t, |t| < ε → g₁ l (s₀ - t) = g₁ l (s₀ + t) := fun l hl t ht => by
    have h := hadamardDivSnd_parity (σ := -1) hs₀ hε hεc hεd hg hl
      (fun u hu => by simpa using hodd l hl u hu) ht
    simpa using h
  have hg₁_0 : ∀ l ∈ Ioo a b, g₁ l s₀ = 0 := fun l hl =>
    hadamardDivSnd_eq_deriv hs₀ hg hl (hd0 l hl)
  refine ⟨hadamardDivSnd_smooth hs₀ hg₁_sm, fun l hl s hs => ?_, fun l hl t ht => ?_⟩
  · have h1 := hadamardDivSnd_mul hs₀ hg hl hs (hg₀ l hl)
    have h2 := hadamardDivSnd_mul hs₀ hg₁_sm hl hs (hg₁_0 l hl)
    calc (s - s₀) ^ 2 * g₂ l s = (s - s₀) * ((s - s₀) * g₂ l s) := by ring
      _ = (s - s₀) * g₁ l s := by rw [h2]
      _ = g l s := h1
  · have h := hadamardDivSnd_parity (σ := 1) hs₀ hε hεc hεd hg₁_sm hl
      (fun u hu => by simpa only [one_mul] using hg₁_even l hl u hu) ht
    simpa using h

end HadamardHelpers

/-! ## Section 2: Pole Derivative Vanishing `pole_fC_deriv_zero` -/

section PoleDerivativeAndCurvature

/-- Along any fixed radial parameter `l`, at a pole `s₀` where `v · Φ(collarSec l s₀) = 0`, the
Killing equation forces `∂_s (v.1 * G_raw l s 2 3 + v.2 * G_raw l s 2 4)|_{s = s₀} = 0`, so
`v · fC_raw` vanishes to order `O((s - s₀)³)`. -/
theorem pole_fC_deriv_zero (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hm : HorizonMeridianData S vL vR) {l_dom : ℝ}
    (hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S))
    {l s₀ : ℝ} (hl : l ∈ Ioo (-l_dom) l_dom) (hs₀ : s₀ ∈ Ioo (-hm.ε) (hm.L_H + hm.ε))
    (v : ℤ × ℤ)
    (hv : (v.1 : ℝ) • S.Φ₁ (collarSec S hm l s₀) + (v.2 : ℝ) • S.Φ₂ (collarSec S hm l s₀) = 0) :
    HasDerivAt (fun u => (v.1 : ℝ) * G_raw S hm l u 2 3 + (v.2 : ℝ) * G_raw S hm l u 2 4) 0 s₀ := by
  let p₀ : S.M := collarSec S hm l s₀
  let c := chartAt Coord5 p₀
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord5) ∞ S.M := IsManifold.chart_mem_maximalAtlas p₀
  have hp₀ : p₀ ∈ c.source := mem_chart_source Coord5 p₀
  let B := AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c
  have hB_sm : ContDiffOn ℝ ∞ B c.target :=
    AtlasChart.metricInChart_smooth S.g.toPseudoRiemannianMetric c hc
  let γ : ℝ → S.M := fun u => collarSec S hm l u
  have hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ γ (Ioo (-hm.ε) (hm.L_H + hm.ε)) :=
    (collarSec_smooth S hm hl_dom).comp
      (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun u : ℝ => (l, u))).contMDiff.contMDiffOn
      fun u hu => ⟨hl, hu⟩
  have hγ_at : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ γ s₀ :=
    hγ_sm.contMDiffAt (isOpen_Ioo.mem_nhds hs₀)
  have hγ_c : ∀ᶠ u in 𝓝 s₀, γ u ∈ c.source :=
    hγ_at.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hp₀)
  let X : ℝ → Coord5 := fun u => c (γ u)
  have hX_at : ContDiffAt ℝ ∞ X s₀ :=
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas hc hp₀).comp s₀ hγ_at)
  have hfderiv_one : ∀ u : ℝ, fderiv ℝ X u 1 = deriv X u := fun u => by
    by_cases h : DifferentiableAt ℝ X u
    · rw [h.hasDerivAt.hasFDerivAt.fderiv]; exact one_smul ℝ (deriv X u)
    · rw [fderiv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt h]; simp
  let W : ℝ → Coord5 := deriv X
  have hW_at : ContDiffAt ℝ ∞ W s₀ := by
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ X) s₀ := hX_at.fderiv_right (m := ∞) (by simp)
    have h1 : ContDiffAt ℝ ∞ (fun u => fderiv ℝ X u 1) s₀ :=
      (ContinuousLinearMap.apply ℝ Coord5 (1 : ℝ)).contDiff.contDiffAt.comp s₀ hfd
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => (hfderiv_one u).symm)
  have hdX : HasDerivAt X (W s₀) s₀ := (hX_at.differentiableAt (by simp)).hasDerivAt
  have hdW : HasDerivAt W (deriv W s₀) s₀ := (hW_at.differentiableAt (by simp)).hasDerivAt
  have hW_ev : ∀ᶠ u in 𝓝 s₀,
      W u = mvfderiv 𝓘(ℝ, Coord5) c (γ u) (curveVelocity (I := 𝓘(ℝ, Coord5)) γ u) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs₀, hγ_c] with u hu huc
    have hγu := (hγ_sm.contMDiffAt (isOpen_Ioo.mem_nhds hu)).mdifferentiableAt (by simp)
    have hcu := (contMDiffAt_of_mem_maximalAtlas hc huc).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp_apply u hcu hγu (1 : ℝ)
    have hXu : DifferentiableAt ℝ X u :=
      (contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas hc huc).comp u
        (hγ_sm.contMDiffAt (isOpen_Ioo.mem_nhds hu)))).differentiableAt (by simp)
    have hd_eq : W u = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) X u (1 : ℝ) := by
      dsimp only [W]
      rw [hXu.hasDerivAt.hasFDerivAt.hasMFDerivAt.mfderiv]
      exact (one_smul ℝ (deriv X u)).symm
    exact hd_eq.trans hcomp
  let Y₁ := AtlasConnection.coordinateVelocity c S.Φ₁
  let Y₂ := AtlasConnection.coordinateVelocity c S.Φ₂
  have hY₁_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ Y₁ p₀ :=
    AtlasConnection.coordinateVelocity_smooth c hc hp₀ S.Φ₁ (Φ₁_killing_DM S).1.contMDiffAt
  have hY₂_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ Y₂ p₀ :=
    AtlasConnection.coordinateVelocity_smooth c hc hp₀ S.Φ₂ (Φ₂_killing_DM S).1.contMDiffAt
  let w₀ : TangentSpace 𝓘(ℝ, Coord5) p₀ := curveVelocity (I := 𝓘(ℝ, Coord5)) γ s₀
  let K_cur : ℝ → Coord5 := fun u => (v.1 : ℝ) • Y₁ (γ u) + (v.2 : ℝ) • Y₂ (γ u)
  let K' : Coord5 := (v.1 : ℝ) • mvfderiv 𝓘(ℝ, Coord5) Y₁ p₀ w₀ +
    (v.2 : ℝ) • mvfderiv 𝓘(ℝ, Coord5) Y₂ p₀ w₀
  have hK0 : K_cur s₀ = 0 := by
    change (v.1 : ℝ) • mvfderiv 𝓘(ℝ, Coord5) c p₀ (S.Φ₁ p₀) +
      (v.2 : ℝ) • mvfderiv 𝓘(ℝ, Coord5) c p₀ (S.Φ₂ p₀) = 0
    rw [← map_smul, ← map_smul, ← map_add, hv, map_zero]
  have hdY : ∀ (Y : S.M → Coord5), ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ Y p₀ →
      HasDerivAt (fun u => Y (γ u)) (mvfderiv 𝓘(ℝ, Coord5) Y p₀ w₀) s₀ := by
    intro Y hY
    have hcomp_cd : ContDiffAt ℝ ∞ (Y ∘ γ) s₀ := contMDiffAt_iff_contDiffAt.mp (hY.comp s₀ hγ_at)
    have hfd := (hcomp_cd.differentiableAt (by simp)).hasDerivAt
    have hmf := mfderiv_comp_apply s₀ (hY.mdifferentiableAt (by simp))
      (hγ_at.mdifferentiableAt (by simp)) (1 : ℝ)
    have hval : deriv (Y ∘ γ) s₀ = mvfderiv 𝓘(ℝ, Coord5) Y p₀ w₀ := by
      have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (Y ∘ γ) s₀ (1 : ℝ) = deriv (Y ∘ γ) s₀ := by
        rw [hfd.hasFDerivAt.hasMFDerivAt.mfderiv]; exact one_smul ℝ _
      exact h1.symm.trans hmf
    exact hfd.congr_deriv hval
  have hdK : HasDerivAt K_cur K' s₀ :=
    ((hdY Y₁ hY₁_at).const_smul (v.1 : ℝ)).add ((hdY Y₂ hY₂_at).const_smul (v.2 : ℝ))
  have hd_bil := hasDerivAt_bilinear_comp c.open_target hB_sm rfl (c.map_source hp₀) hdX hdW hdK
  -- At `s₀`, `K_cur s₀ = 0` kills the first two terms; `projected_covariant_action_vec` + Killing kills the third!
  have hval0 : fderiv ℝ B (X s₀) (W s₀) (W s₀) (K_cur s₀) + B (X s₀) (deriv W s₀) (K_cur s₀) +
      B (X s₀) (W s₀) K' = 0 := by
    rw [hK0, map_zero, map_zero, zero_add, zero_add]
    have hproj1 := AtlasChart.projected_covariant_action_vec (Module.finBasis ℝ Coord5) c hc (DM S) hp₀
      S.Φ₁ ((Φ₁_killing_DM S).1.mdifferentiable (by simp) p₀) w₀
    have hproj2 := AtlasChart.projected_covariant_action_vec (Module.finBasis ℝ Coord5) c hc (DM S) hp₀
      S.Φ₂ ((Φ₂_killing_DM S).1.mdifferentiable (by simp) p₀) w₀
    have hK'_eq : K' = mvfderiv 𝓘(ℝ, Coord5) c p₀
        ((v.1 : ℝ) • DM S S.Φ₁ p₀ w₀ + (v.2 : ℝ) • DM S S.Φ₂ p₀ w₀) := by
      rw [map_add, map_smul, map_smul, hproj1, hproj2]
      let Γ := AtlasChart.connectionSymbol (Module.finBasis ℝ Coord5) c (DM S) p₀
      have hΓ0 : (v.1 : ℝ) • Γ (Y₁ p₀) (mvfderiv 𝓘(ℝ, Coord5) c p₀ w₀) +
          (v.2 : ℝ) • Γ (Y₂ p₀) (mvfderiv 𝓘(ℝ, Coord5) c p₀ w₀) = 0 := by
        have hlin : (v.1 : ℝ) • Γ (Y₁ p₀) (mvfderiv 𝓘(ℝ, Coord5) c p₀ w₀) +
            (v.2 : ℝ) • Γ (Y₂ p₀) (mvfderiv 𝓘(ℝ, Coord5) c p₀ w₀) =
            (Γ.flip (mvfderiv 𝓘(ℝ, Coord5) c p₀ w₀)) (K_cur s₀) := by
          change _ = (Γ.flip (mvfderiv 𝓘(ℝ, Coord5) c p₀ w₀)) ((v.1 : ℝ) • Y₁ p₀ + (v.2 : ℝ) • Y₂ p₀)
          rw [map_add, map_smul, map_smul]; rfl
        rw [hlin, hK0, map_zero]
      dsimp only [K', Γ] at hΓ0 ⊢
      calc (v.1 : ℝ) • mvfderiv 𝓘(ℝ, Coord5) Y₁ p₀ w₀ + (v.2 : ℝ) • mvfderiv 𝓘(ℝ, Coord5) Y₂ p₀ w₀
          = (v.1 : ℝ) • mvfderiv 𝓘(ℝ, Coord5) Y₁ p₀ w₀ + (v.2 : ℝ) • mvfderiv 𝓘(ℝ, Coord5) Y₂ p₀ w₀ + 0 := by
            rw [add_zero]
        _ = (v.1 : ℝ) • mvfderiv 𝓘(ℝ, Coord5) Y₁ p₀ w₀ + (v.2 : ℝ) • mvfderiv 𝓘(ℝ, Coord5) Y₂ p₀ w₀ +
            ((v.1 : ℝ) • AtlasChart.connectionSymbol (Module.finBasis ℝ Coord5) c (DM S) p₀ (Y₁ p₀)
                (mvfderiv 𝓘(ℝ, Coord5) c p₀ w₀) +
              (v.2 : ℝ) • AtlasChart.connectionSymbol (Module.finBasis ℝ Coord5) c (DM S) p₀ (Y₂ p₀)
                (mvfderiv 𝓘(ℝ, Coord5) c p₀ w₀)) := by rw [hΓ0]
        _ = (v.1 : ℝ) • (mvfderiv 𝓘(ℝ, Coord5) Y₁ p₀ w₀ +
              AtlasChart.connectionSymbol (Module.finBasis ℝ Coord5) c (DM S) p₀ (Y₁ p₀)
                (mvfderiv 𝓘(ℝ, Coord5) c p₀ w₀)) +
            (v.2 : ℝ) • (mvfderiv 𝓘(ℝ, Coord5) Y₂ p₀ w₀ +
              AtlasChart.connectionSymbol (Module.finBasis ℝ Coord5) c (DM S) p₀ (Y₂ p₀)
                (mvfderiv 𝓘(ℝ, Coord5) c p₀ w₀)) := by module
    rw [hW_ev.self_of_nhds, hK'_eq]
    have hpull := metricInChart_apply_mvfderiv S.g.toPseudoRiemannianMetric c hc hp₀ w₀
      ((v.1 : ℝ) • DM S S.Φ₁ p₀ w₀ + (v.2 : ℝ) • DM S S.Φ₂ p₀ w₀)
    change B (c p₀) (mvfderiv 𝓘(ℝ, Coord5) c p₀ w₀)
      (mvfderiv 𝓘(ℝ, Coord5) c p₀ ((v.1 : ℝ) • DM S S.Φ₁ p₀ w₀ + (v.2 : ℝ) • DM S S.Φ₂ p₀ w₀)) = 0
    rw [hpull]
    simp only [map_add, map_smul, smul_eq_mul]
    rw [S.g.symmetric p₀ w₀ (DM S S.Φ₁ p₀ w₀), S.g.symmetric p₀ w₀ (DM S S.Φ₂ p₀ w₀),
      (Φ₁_killing_DM S).2 p₀ w₀, (Φ₂_killing_DM S).2 p₀ w₀]
    ring
  have hev : (fun u => (v.1 : ℝ) * G_raw S hm l u 2 3 + (v.2 : ℝ) * G_raw S hm l u 2 4) =ᶠ[𝓝 s₀]
      fun u => B (X u) (W u) (K_cur u) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs₀, hγ_c, hW_ev] with u hu huc hWu
    have hbv := gaussianNullMap_basis_vectors S hm hl_dom hl hu
    have hKu : K_cur u = mvfderiv 𝓘(ℝ, Coord5) c (γ u) ((v.1 : ℝ) • S.Φ₁ (γ u) + (v.2 : ℝ) • S.Φ₂ (γ u)) := by
      change (v.1 : ℝ) • mvfderiv 𝓘(ℝ, Coord5) c (γ u) (S.Φ₁ (γ u)) +
        (v.2 : ℝ) • mvfderiv 𝓘(ℝ, Coord5) c (γ u) (S.Φ₂ (γ u)) = _
      rw [← map_smul, ← map_smul, ← map_add]
    rw [hWu, hKu]
    have hpull := metricInChart_apply_mvfderiv S.g.toPseudoRiemannianMetric c hc huc
      (curveVelocity (I := 𝓘(ℝ, Coord5)) γ u) ((v.1 : ℝ) • S.Φ₁ (γ u) + (v.2 : ℝ) • S.Φ₂ (γ u))
    change (v.1 : ℝ) * G_raw S hm l u 2 3 + (v.2 : ℝ) * G_raw S hm l u 2 4 =
      B (c (γ u)) (mvfderiv 𝓘(ℝ, Coord5) c (γ u) (curveVelocity (I := 𝓘(ℝ, Coord5)) γ u))
        (mvfderiv 𝓘(ℝ, Coord5) c (γ u) ((v.1 : ℝ) • S.Φ₁ (γ u) + (v.2 : ℝ) • S.Φ₂ (γ u)))
    rw [hpull]
    simp only [map_add, map_smul, smul_eq_mul, G_raw, hbv.2.2.1, hbv.2.2.2.1, hbv.2.2.2.2, γ]
  exact (hd_bil.congr_deriv hval0).congr_of_eventuallyEq hev

/-! ## Section 3: Unit Polar Curvature `pole_phi00_eq_one` -/

/-- Local polar-slice quadratic asymptotic of `q_v(0, s₀ + t)` around a horizon pole
`s₀ ∈ {0, hm.L_H}`, expressing `q_v(0, s₀ + t)` in unit-speed Bochner slice coordinates. -/
private theorem pole_qv_asymptotic (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hm : HorizonMeridianData S vL vR) {l_dom : ℝ} (hl_dom_pos : 0 < l_dom)
    (hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S))
    {s₀ : ℝ} (hs₀ : s₀ = 0 ∨ s₀ = hm.L_H) (v : ℤ × ℤ) (hv_prim : PrimitiveLatticeVec v)
    (hv_van : (v.1 : ℝ) • S.Φ₁ (S.horizonEmb (hm.γ s₀)) +
      (v.2 : ℝ) • S.Φ₂ (S.horizonEmb (hm.γ s₀)) = 0) :
    let q_v : ℝ → ℝ → ℝ := fun l s =>
      (v.1 : ℝ) ^ 2 * G_raw S hm l s 3 3 + 2 * (v.1 : ℝ) * (v.2 : ℝ) * G_raw S hm l s 3 4 +
      (v.2 : ℝ) ^ 2 * G_raw S hm l s 4 4
    ∃ (x : ℝ → Fin 3 → ℝ) (x' : Fin 3 → ℝ) (gP : Fin 2 → Fin 2 → Plane → ℝ),
      ContDiffAt ℝ ∞ x 0 ∧ x 0 = 0 ∧ HasDerivAt x x' 0 ∧
      x' 1 ^ 2 + x' 2 ^ 2 = 1 ∧
      (∀ a b : Fin 2, ContinuousAt (gP a b) (0, 0)) ∧
      gP 0 0 (0, 0) = 1 ∧ gP 0 1 (0, 0) = 0 ∧ gP 1 1 (0, 0) = 1 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ),
        q_v 0 (s₀ + t) =
          (-x t 2) ^ 2 * gP 0 0 (x t 1, x t 2) +
          2 * (-x t 2) * x t 1 * gP 0 1 (x t 1, x t 2) +
          (x t 1) ^ 2 * gP 1 1 (x t 1, x t 2)) := by
  intro q_v
  let q₀ : S.H := hm.γ s₀
  have hs₀_dom : s₀ ∈ Ioo (-hm.ε) (hm.L_H + hm.ε) := by
    rcases hs₀ with rfl | rfl
    · exact ⟨by linarith [hm.ε_pos], by linarith [hm.L_H_pos, hm.ε_pos]⟩
    · exact ⟨by linarith [hm.L_H_pos, hm.ε_pos], by linarith [hm.ε_pos]⟩
  have h0_dom : (0 : ℝ) ∈ Ioo (-l_dom) l_dom := ⟨by linarith, hl_dom_pos⟩
  have hvH : (v.1 : ℝ) • ΦH₁ S q₀ + (v.2 : ℝ) • ΦH₂ S q₀ = 0 := by
    apply mfderiv_horizonEmb_inj S q₀
    rw [map_add, map_smul, map_smul, mfderiv_horizonEmb_ΦH₁, mfderiv_horizonEmb_ΦH₂, map_zero]
    exact hv_van
  have hnotreg : ¬ IsRegularH S q₀ := by
    intro hreg
    have hc := hreg ![(v.1 : ℝ), (v.2 : ℝ)] hvH
    have h1 : v.1 = 0 := by have h := congrFun hc 0; simp at h; exact_mod_cast h
    have h2 : v.2 = 0 := by have h := congrFun hc 1; simp at h; exact_mod_cast h
    have hg : Int.gcd v.1 v.2 = 1 := hv_prim
    rw [h1, h2] at hg; norm_num at hg
  obtain ⟨v', ⟨P⟩⟩ := horizonPoleChart_exists S hnotreg
  -- Both `v` and `v'` are primitive integer vectors annihilating `(ΦH₁, ΦH₂)` at `q₀`, so `v = ±v'`.
  have hv_pm : ∃ k : ℤ, (k : ℝ) ^ 2 = 1 ∧ (v.1 : ℝ) = (k : ℝ) * (v'.1 : ℝ) ∧
      (v.2 : ℝ) = (k : ℝ) * (v'.2 : ℝ) := by
    have hcross : (v.1 : ℝ) * (v'.2 : ℝ) - (v.2 : ℝ) * (v'.1 : ℝ) = 0 := by
      have h1 : ((v.1 : ℝ) * (v'.2 : ℝ) - (v.2 : ℝ) * (v'.1 : ℝ)) • ΦH₂ S q₀ = 0 := by
        calc ((v.1 : ℝ) * (v'.2 : ℝ) - (v.2 : ℝ) * (v'.1 : ℝ)) • ΦH₂ S q₀
            = (v.1 : ℝ) • ((v'.1 : ℝ) • ΦH₁ S q₀ + (v'.2 : ℝ) • ΦH₂ S q₀) -
              (v'.1 : ℝ) • ((v.1 : ℝ) • ΦH₁ S q₀ + (v.2 : ℝ) • ΦH₂ S q₀) := by module
          _ = 0 := by rw [P.v_vanish, hvH, smul_zero, smul_zero, sub_self]
      have h2 : ((v.1 : ℝ) * (v'.2 : ℝ) - (v.2 : ℝ) * (v'.1 : ℝ)) • ΦH₁ S q₀ = 0 := by
        calc ((v.1 : ℝ) * (v'.2 : ℝ) - (v.2 : ℝ) * (v'.1 : ℝ)) • ΦH₁ S q₀
            = (v'.2 : ℝ) • ((v.1 : ℝ) • ΦH₁ S q₀ + (v.2 : ℝ) • ΦH₂ S q₀) -
              (v.2 : ℝ) • ((v'.1 : ℝ) • ΦH₁ S q₀ + (v'.2 : ℝ) • ΦH₂ S q₀) := by module
          _ = 0 := by rw [P.v_vanish, hvH, smul_zero, smul_zero, sub_self]
      by_contra hne
      have hΦ1 : ΦH₁ S q₀ = 0 := (smul_eq_zero.mp h2).resolve_left hne
      have hΦ2 : ΦH₂ S q₀ = 0 := (smul_eq_zero.mp h1).resolve_left hne
      apply P.u_nonzero; rw [hΦ1, hΦ2, smul_zero, smul_zero, add_zero]
    have hcrossZ : v.1 * v'.2 = v.2 * v'.1 := by
      have : ((v.1 * v'.2 - v.2 * v'.1 : ℤ) : ℝ) = 0 := by push_cast; exact hcross
      linarith [Int.cast_eq_zero.mp this]
    let k : ℤ := v.1 * P.u.2 - v.2 * P.u.1
    have hv1 : v.1 = k * v'.1 := by
      have hu := P.unimodular
      dsimp only [k]; linear_combination -v.1 * hu - P.u.1 * hcrossZ
    have hv2 : v.2 = k * v'.2 := by
      have hu := P.unimodular
      dsimp only [k]; linear_combination -v.2 * hu - P.u.2 * hcrossZ
    have hkdvd : k.natAbs ∣ Int.gcd v.1 v.2 :=
      Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr ⟨v'.1, hv1⟩) (Int.natAbs_dvd_natAbs.mpr ⟨v'.2, hv2⟩)
    have hg1 : Int.gcd v.1 v.2 = 1 := hv_prim
    rw [hg1, Nat.dvd_one] at hkdvd
    have hk_sq : (k : ℝ) ^ 2 = 1 := by
      rcases Int.natAbs_eq_iff.mp hkdvd with h | h <;> simp [h]
    exact ⟨k, hk_sq, by exact_mod_cast hv1, by exact_mod_cast hv2⟩
  -- Express `q_v 0 s` as `(gH S).form (hm.γ s) (v' · ΦH) (v' · ΦH)`
  have hqv_eq : ∀ s ∈ Ioo (-hm.ε) (hm.L_H + hm.ε),
      q_v 0 s = (gH S).form (hm.γ s)
        ((v'.1 : ℝ) • ΦH₁ S (hm.γ s) + (v'.2 : ℝ) • ΦH₂ S (hm.γ s))
        ((v'.1 : ℝ) • ΦH₁ S (hm.γ s) + (v'.2 : ℝ) • ΦH₂ S (hm.γ s)) := by
    intro s hs
    obtain ⟨k, hk_sq, hv1, hv2⟩ := hv_pm
    have hbv := gaussianNullMap_basis_vectors S hm hl_dom h0_dom hs
    have hcol0 : collarSec S hm 0 s = S.horizonEmb (hm.γ s) := collarSec_horizon S hm s
    have hqv_M : q_v 0 s = S.g.form (S.horizonEmb (hm.γ s))
        ((v.1 : ℝ) • S.Φ₁ (S.horizonEmb (hm.γ s)) + (v.2 : ℝ) • S.Φ₂ (S.horizonEmb (hm.γ s)))
        ((v.1 : ℝ) • S.Φ₁ (S.horizonEmb (hm.γ s)) + (v.2 : ℝ) • S.Φ₂ (S.horizonEmb (hm.γ s))) := by
      simp only [q_v, G_raw, hbv.2.2.2.1, hbv.2.2.2.2]
      rw [hcol0]
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
      rw [S.g.symmetric (S.horizonEmb (hm.γ s)) (S.Φ₂ _) (S.Φ₁ _)]
      ring
    rw [hqv_M, hv1, hv2]
    have hpull : ∀ (w : TangentSpace 𝓘(ℝ, Vec3) (hm.γ s)),
        S.g.form (S.horizonEmb (hm.γ s))
          (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb (hm.γ s) w)
          (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb (hm.γ s) w) = (gH S).form (hm.γ s) w w :=
      fun w => rfl
    have hvec : ((k : ℝ) * (v'.1 : ℝ)) • S.Φ₁ (S.horizonEmb (hm.γ s)) +
        ((k : ℝ) * (v'.2 : ℝ)) • S.Φ₂ (S.horizonEmb (hm.γ s)) =
        (k : ℝ) • mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb (hm.γ s)
          ((v'.1 : ℝ) • ΦH₁ S (hm.γ s) + (v'.2 : ℝ) • ΦH₂ S (hm.γ s)) := by
      rw [map_add, map_smul, map_smul, mfderiv_horizonEmb_ΦH₁, mfderiv_horizonEmb_ΦH₂]; module
    rw [hvec]
    simp only [map_smul, _root_.smul_apply, smul_eq_mul, hpull]
    let w : TangentSpace 𝓘(ℝ, Vec3) (hm.γ s) := (v'.1 : ℝ) • ΦH₁ S (hm.γ s) + (v'.2 : ℝ) • ΦH₂ S (hm.γ s)
    calc (k : ℝ) * ((k : ℝ) * (gH S).form (hm.γ s) w w)
        = (k : ℝ) ^ 2 * (gH S).form (hm.γ s) w w := by ring
      _ = (gH S).form (hm.γ s) w w := by rw [hk_sq, one_mul]
  -- Build the local 3D Bochner diffeomorphism `F(θ, w₁, w₂) = axialH (u.1 θ) (u.2 θ) (P.sliceMap (w₁, w₂))`
  let F : (Fin 3 → ℝ) → S.H := fun x =>
    axialH S ((P.u.1 : ℝ) * x 0) ((P.u.2 : ℝ) * x 0) (P.sliceMap (x 1, x 2))
  have hF_sm : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) ∞ F := by
    change ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) ∞
      ((fun p : (ℝ × ℝ) × S.H => axialH S p.1.1 p.1.2 p.2) ∘
        fun x : Fin 3 → ℝ => (((P.u.1 : ℝ) * x 0, (P.u.2 : ℝ) * x 0), P.sliceMap (x 1, x 2)))
    exact (axialH_smooth S).comp
      (((((contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (0 : Fin 3))).contMDiff).prodMk
        ((contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (0 : Fin 3))).contMDiff))).prodMk
        (P.sliceMap_smooth.comp
          ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (1 : Fin 3)).prodMk
            (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (2 : Fin 3))).contMDiff))
  let Xu : TangentSpace 𝓘(ℝ, Vec3) q₀ := (P.u.1 : ℝ) • ΦH₁ S q₀ + (P.u.2 : ℝ) • ΦH₂ S q₀
  have hslice_d0 : ∀ w : Plane,
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) P.sliceMap (0, 0) w = w.1 • P.e₁ + w.2 • P.e₂ := by
    intro w
    have hfun : P.sliceMap =
        (fun x : Vec3 => exponential (DH S) (DH_smooth S) (TotalSpace.mk' Vec3 q₀ x)) ∘
          fun z : Plane => z.1 • (P.e₁ : Vec3) + z.2 • (P.e₂ : Vec3) := funext P.sliceMap_eq
    rw [hfun]
    let Llin : Plane →L[ℝ] Vec3 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (P.e₁ : Vec3) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (P.e₂ : Vec3)
    have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, Plane)) (I' := 𝓘(ℝ, Vec3)) (I'' := 𝓘(ℝ, Vec3)) ((0 : ℝ), (0 : ℝ))
      ((contMDiff_exp_H_fiber S q₀).mdifferentiable (by simp) _)
      Llin.hasFDerivAt.hasMFDerivAt.mdifferentiableAt w
    change mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3)
      ((fun x : Vec3 => exponential (DH S) (DH_smooth S) (TotalSpace.mk' Vec3 q₀ x)) ∘ Llin) ((0 : ℝ), (0 : ℝ)) w = _
    rw [hcomp, Llin.hasFDerivAt.hasMFDerivAt.mfderiv]
    have hL0 : Llin (0, 0) = 0 := map_zero Llin
    rw [hL0]
    exact congrArg (fun T => T (Llin w)) (exponential_zero_and_derivative (DH S) (DH_smooth S) q₀).2
  have hF_d0 : ∀ i : Fin 3, mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F 0 (Pi.single i 1) =
      match i with | 0 => Xu | 1 => P.e₁ | 2 => P.e₂ := by
    intro i
    have hcomp_ray : ∀ (w : Fin 3 → ℝ),
        mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F 0 w =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun t : ℝ => F (t • w)) 0 (1 : ℝ) := fun w => by
      let Lr : ℝ →L[ℝ] (Fin 3 → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight w
      have hcomp := ((hF_sm.mdifferentiable (by simp) (Lr 0)).hasMFDerivAt.comp (0 : ℝ)
        Lr.hasFDerivAt.hasMFDerivAt).mfderiv
      have heq := congrArg (fun T => T (1 : ℝ)) hcomp
      have hR : ((mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F (Lr 0)).comp Lr) (1 : ℝ) =
          mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F (Lr 0) w := by
        change mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F (Lr 0) ((1 : ℝ) • w) = _
        rw [one_smul]
      have haux : ∀ {x : Fin 3 → ℝ} (_ : x = 0),
          mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F x w =
            mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F 0 w := by rintro _ rfl; rfl
      exact ((haux (map_zero Lr)).symm.trans hR.symm).trans heq.symm
    fin_cases i
    · change mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F 0 (Pi.single 0 1) = Xu
      have hfun : (fun t : ℝ => F (t • (Pi.single 0 1 : Fin 3 → ℝ))) =
          fun t => axialH S ((P.u.1 : ℝ) * t) ((P.u.2 : ℝ) * t) q₀ := by
        funext t; simp [F, P.sliceMap_zero]
      exact (hcomp_ray (Pi.single 0 1)).trans
        ((congrArg (fun g => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) g 0 (1 : ℝ)) hfun).trans
          (mfderiv_axialH_lincomb S (P.u.1 : ℝ) (P.u.2 : ℝ) q₀))
    · change mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F 0 (Pi.single 1 1) = P.e₁
      let L1 : ℝ →L[ℝ] Plane := (ContinuousLinearMap.id ℝ ℝ).prod 0
      have hfun : (fun t : ℝ => F (t • (Pi.single 1 1 : Fin 3 → ℝ))) = P.sliceMap ∘ L1 := by
        funext t; simp [F, L1, axialH_zero]
      have hcomp1 := ((P.sliceMap_smooth.mdifferentiable (by simp) (L1 0)).hasMFDerivAt.comp (0 : ℝ)
        L1.hasFDerivAt.hasMFDerivAt).mfderiv
      have heq1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (P.sliceMap ∘ L1) 0 (1 : ℝ) =
          mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) P.sliceMap (0, 0) (1, 0) :=
        congrArg (fun T => T (1 : ℝ)) hcomp1
      exact (hcomp_ray (Pi.single 1 1)).trans
        ((congrArg (fun g => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) g 0 (1 : ℝ)) hfun).trans
          (heq1.trans (by rw [hslice_d0]; simp)))
    · change mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F 0 (Pi.single 2 1) = P.e₂
      let L2 : ℝ →L[ℝ] Plane := (0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)
      have hfun : (fun t : ℝ => F (t • (Pi.single 2 1 : Fin 3 → ℝ))) = P.sliceMap ∘ L2 := by
        funext t; simp [F, L2, axialH_zero]
      have hcomp2 := ((P.sliceMap_smooth.mdifferentiable (by simp) (L2 0)).hasMFDerivAt.comp (0 : ℝ)
        L2.hasFDerivAt.hasMFDerivAt).mfderiv
      have heq2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (P.sliceMap ∘ L2) 0 (1 : ℝ) =
          mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) P.sliceMap (0, 0) (0, 1) :=
        congrArg (fun T => T (1 : ℝ)) hcomp2
      exact (hcomp_ray (Pi.single 2 1)).trans
        ((congrArg (fun g => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) g 0 (1 : ℝ)) hfun).trans
          (heq2.trans (by rw [hslice_d0]; simp)))
  have hXu_pos : 0 < (gH S).form q₀ Xu Xu := gH_pos S q₀ P.u_nonzero
  have hXu_e1 : (gH S).form q₀ Xu P.e₁ = 0 := by
    rw [(gH S).symmetric q₀ Xu P.e₁]; simp [Xu, P.e₁_orth₁, P.e₁_orth₂]
  have hXu_e2 : (gH S).form q₀ Xu P.e₂ = 0 := by
    rw [(gH S).symmetric q₀ Xu P.e₂]; simp [Xu, P.e₂_orth₁, P.e₂_orth₂]
  have hdim3 : Module.finrank ℝ (Fin 3 → ℝ) = Module.finrank ℝ Vec3 := by simp
  have hF_bij0 : Function.Bijective (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F 0) := by
    have hinj : Function.Injective (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F 0) := by
      intro x y hxy
      suffices h : x - y = 0 from sub_eq_zero.mp h
      set d : Fin 3 → ℝ := x - y
      have hd0 : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F 0 d = 0 := by rw [map_sub, hxy, sub_self]
      have hexp : d = d 0 • Pi.single 0 1 + d 1 • Pi.single 1 1 + d 2 • Pi.single 2 1 := by
        ext i; fin_cases i <;> simp
      rw [hexp, map_add, map_add, map_smul, map_smul, map_smul, hF_d0 0, hF_d0 1, hF_d0 2] at hd0
      dsimp only at hd0
      have h0 : d 0 = 0 := by
        have h := congrArg ((gH S).form q₀ Xu) hd0
        simp only [map_add, map_smul, map_zero, smul_eq_mul, hXu_e1, hXu_e2, mul_zero, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_right hXu_pos.ne'
      have h1 : d 1 = 0 := by
        have h := congrArg ((gH S).form q₀ P.e₁) hd0
        simp only [map_add, map_smul, map_zero, smul_eq_mul, P.e₁_unit, P.e₁₂_orth,
          (gH S).symmetric q₀ P.e₁ Xu, hXu_e1, mul_one, mul_zero, add_zero, zero_add] at h
        exact h
      have h2 : d 2 = 0 := by
        have h := congrArg ((gH S).form q₀ P.e₂) hd0
        simp only [map_add, map_smul, map_zero, smul_eq_mul, P.e₂_unit,
          (gH S).symmetric q₀ P.e₂ Xu, (gH S).symmetric q₀ P.e₂ P.e₁, hXu_e2, P.e₁₂_orth,
          mul_one, mul_zero, add_zero, zero_add] at h
        exact h
      show d = 0
      ext i; fin_cases i <;> assumption
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim3).mp hinj⟩
  obtain ⟨η, U, gInv, hη_pos, _, hUo, _, hFU, _, hleft, hright, _, hgInv_sm, _⟩ :=
    local_diffeo_of_bijective_mfderiv hdim3 isOpen_univ (Set.mem_univ 0) hF_sm.contMDiffOn hF_bij0
  have hF0 : F 0 = q₀ := by simp [F, P.sliceMap_zero, axialH_zero]
  have hq₀_U : q₀ ∈ U := hFU ▸ ⟨0, Metric.mem_ball_self hη_pos, hF0⟩
  -- Pull `hm.γ (s₀ + t)` back through `gInv` near `t = 0`
  let x : ℝ → (Fin 3 → ℝ) := fun t => gInv (hm.γ (s₀ + t))
  have hγ_shift_at : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) ∞ (fun t : ℝ => hm.γ (s₀ + t)) 0 := by
    have h0 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) ∞ hm.γ (s₀ + 0) := by
      rw [add_zero]; exact hm.γ_smooth.contMDiffAt (isOpen_Ioo.mem_nhds hs₀_dom)
    exact h0.comp 0 (contDiff_const.add contDiff_id).contMDiff.contMDiffAt
  have hx_at : ContDiffAt ℝ ∞ x 0 :=
    contMDiffAt_iff_contDiffAt.mp ((hgInv_sm.contMDiffAt (hUo.mem_nhds (by simpa [q₀] using hq₀_U))).comp 0 hγ_shift_at)
  have hx0 : x 0 = 0 := by
    dsimp only [x]; rw [add_zero]; change gInv q₀ = 0; rw [← hF0]; exact hleft 0 (Metric.mem_ball_self hη_pos)
  have hFx_ev : ∀ᶠ t in 𝓝 (0 : ℝ), F (x t) = hm.γ (s₀ + t) := by
    filter_upwards [hγ_shift_at.continuousAt.preimage_mem_nhds (hUo.mem_nhds (by simpa [q₀] using hq₀_U))] with t ht
    exact hright _ ht
  -- Differentiate `F (x t) = hm.γ (s₀ + t)` at `t = 0` to get `x'(0) = (0, w₁', w₂')` with `w₁'² + w₂'² = 1`
  let x' : Fin 3 → ℝ := deriv x 0
  have hdx : HasDerivAt x x' 0 := (hx_at.differentiableAt (by simp)).hasDerivAt
  have hγ'_eq : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) hm.γ s₀ (1 : ℝ) =
      x' 0 • Xu + x' 1 • P.e₁ + x' 2 • P.e₂ := by
    have hFx_ee : (F ∘ x) =ᶠ[𝓝 (0 : ℝ)] fun t => hm.γ (s₀ + t) := hFx_ev
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (F ∘ x) 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun t => hm.γ (s₀ + t)) 0 (1 : ℝ) :=
      congrArg (fun T => T (1 : ℝ))
        ((hγ_shift_at.mdifferentiableAt (by simp)).hasMFDerivAt.congr_of_eventuallyEq hFx_ee).mfderiv
    have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Fin 3 → ℝ)) (I'' := 𝓘(ℝ, Vec3)) (0 : ℝ)
      (hF_sm.mdifferentiable (by simp) (x 0)) (hx_at.contMDiffAt.mdifferentiableAt (by simp)) (1 : ℝ)
    have hdx_mf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) x 0 (1 : ℝ) = x' := by
      rw [hdx.hasFDerivAt.hasMFDerivAt.mfderiv]
      change (1 : ℝ) • x' = x'; exact one_smul ℝ x'
    have hF_eval : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F 0 x' = x' 0 • Xu + x' 1 • P.e₁ + x' 2 • P.e₂ := by
      have hexp : x' = x' 0 • Pi.single 0 1 + x' 1 • Pi.single 1 1 + x' 2 • Pi.single 2 1 := by
        ext i; fin_cases i <;> simp
      conv_lhs => rw [hexp]
      rw [map_add, map_add, map_smul, map_smul, map_smul, hF_d0 0, hF_d0 1, hF_d0 2]
    have hshift : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun t => hm.γ (s₀ + t)) 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) hm.γ s₀ (1 : ℝ) := by
      have h0 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) hm.γ (s₀ + 0) := by
        rw [add_zero]; exact (hm.γ_smooth.contMDiffAt (isOpen_Ioo.mem_nhds hs₀_dom)).mdifferentiableAt (by simp)
      have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Vec3)) (0 : ℝ)
        h0 ((contDiff_const.add contDiff_id : ContDiff ℝ ∞ (fun t : ℝ => s₀ + t)).contMDiff.mdifferentiable (by simp) 0) (1 : ℝ)
      have hd1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => s₀ + t) 0 (1 : ℝ) = 1 := by
        rw [((hasDerivAt_const (0 : ℝ) s₀).fun_add (hasDerivAt_id' (0 : ℝ))).hasFDerivAt.hasMFDerivAt.mfderiv, zero_add]
        exact one_smul ℝ (1 : ℝ)
      have haux : ∀ {t : ℝ} (_ : t = s₀) (u : ℝ),
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) hm.γ t u = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) hm.γ s₀ u := by
        rintro _ rfl _; rfl
      exact hc.trans (by rw [hd1, haux (add_zero s₀)])
    have haux_x : ∀ {y : Fin 3 → ℝ} (_ : y = 0) (u : Fin 3 → ℝ),
        mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F y u = mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Vec3) F 0 u := by
      rintro _ rfl _; rfl
    rw [← hshift, ← h1]
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (F ∘ x) 0 (1 : ℝ) = _
    rw [hcomp, hdx_mf, haux_x hx0, hF_eval]
  have hγ_orth_Xu : (gH S).form q₀ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) hm.γ s₀ (1 : ℝ)) Xu = 0 := by
    have hcomp_emb : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q₀
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) hm.γ s₀ (1 : ℝ)) =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ hm.γ) s₀ (1 : ℝ) :=
      (mfderiv_comp_apply s₀ ((horizonEmb_contMDiff S).mdifferentiable (by simp) q₀)
        ((hm.γ_smooth.contMDiffAt (isOpen_Ioo.mem_nhds hs₀_dom)).mdifferentiableAt (by simp)) (1 : ℝ)).symm
    change S.g.form (S.horizonEmb q₀)
      (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q₀ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) hm.γ s₀ (1 : ℝ)))
      (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q₀ Xu) = 0
    rw [hcomp_emb]
    have hXu_M : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q₀ Xu =
        (P.u.1 : ℝ) • S.Φ₁ (S.horizonEmb q₀) + (P.u.2 : ℝ) • S.Φ₂ (S.horizonEmb q₀) := by
      dsimp only [Xu]; rw [map_add, map_smul, map_smul, mfderiv_horizonEmb_ΦH₁, mfderiv_horizonEmb_ΦH₂]
    rw [hXu_M, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      hm.γ_orth₁ s₀ hs₀_dom, hm.γ_orth₂ s₀ hs₀_dom, mul_zero, mul_zero, add_zero]
  have hx'0 : x' 0 = 0 := by
    rw [hγ'_eq] at hγ_orth_Xu
    rw [(gH S).symmetric q₀ _ Xu] at hγ_orth_Xu
    simp only [map_add, map_smul, smul_eq_mul, hXu_e1, hXu_e2, mul_zero, add_zero] at hγ_orth_Xu
    exact (mul_eq_zero.mp hγ_orth_Xu).resolve_right hXu_pos.ne'
  have hx'_sq : x' 1 ^ 2 + x' 2 ^ 2 = 1 := by
    have hunit : (gH S).form q₀ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) hm.γ s₀ (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) hm.γ s₀ (1 : ℝ)) = 1 := by
      have hcomp_emb : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q₀
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) hm.γ s₀ (1 : ℝ)) =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ hm.γ) s₀ (1 : ℝ) :=
        (mfderiv_comp_apply s₀ ((horizonEmb_contMDiff S).mdifferentiable (by simp) q₀)
          ((hm.γ_smooth.contMDiffAt (isOpen_Ioo.mem_nhds hs₀_dom)).mdifferentiableAt (by simp)) (1 : ℝ)).symm
      calc (gH S).form q₀ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) hm.γ s₀ (1 : ℝ))
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) hm.γ s₀ (1 : ℝ))
          = S.g.form (S.horizonEmb q₀)
              (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q₀ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) hm.γ s₀ (1 : ℝ)))
              (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q₀ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) hm.γ s₀ (1 : ℝ))) := rfl
        _ = S.g.form (S.horizonEmb q₀)
              (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ hm.γ) s₀ (1 : ℝ))
              (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ hm.γ) s₀ (1 : ℝ)) := by rw [hcomp_emb]
        _ = 1 := hm.γ_unit_speed s₀ hs₀_dom
    rw [hγ'_eq, hx'0, zero_smul, zero_add] at hunit
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      P.e₁_unit, P.e₂_unit, P.e₁₂_orth, (gH S).symmetric q₀ P.e₂ P.e₁] at hunit
    linarith
  -- Compute `g_{ab}(w) = gH(P.sliceMap w)(dP_a(w), dP_b(w))` and show continuity at `(0, 0)`
  let gP : Fin 2 → Fin 2 → Plane → ℝ := fun a b w =>
    (gH S).form (P.sliceMap w)
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) P.sliceMap w (if a = 0 then (1, 0) else (0, 1)))
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) P.sliceMap w (if b = 0 then (1, 0) else (0, 1)))
  have hgP_cont : ∀ a b : Fin 2, ContinuousAt (gP a b) (0, 0) := by
    intro a b
    let cH := chartAt Vec3 q₀
    have hcH : cH ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec3) ∞ S.H := IsManifold.chart_mem_maximalAtlas q₀
    have hq₀_c : q₀ ∈ cH.source := mem_chart_source Vec3 q₀
    let ψ : Plane → Vec3 := fun w => cH (P.sliceMap w)
    have hψ_at : ContDiffAt ℝ ∞ ψ (0, 0) := by
      have h1 : ContMDiffAt 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) ∞ (cH : S.H → Vec3) (P.sliceMap (0, 0)) := by
        rw [P.sliceMap_zero]; exact contMDiffAt_of_mem_maximalAtlas hcH hq₀_c
      exact contMDiffAt_iff_contDiffAt.mp (h1.comp (0, 0) P.sliceMap_smooth.contMDiffAt)
    let BH := AtlasChart.metricInChart (gH S) cH
    have hBH_cont : ContinuousAt BH (ψ (0, 0)) := by
      have hmem : ψ (0, 0) ∈ cH.target := by
        dsimp only [ψ]; rw [P.sliceMap_zero]; exact cH.map_source hq₀_c
      exact ((AtlasChart.metricInChart_smooth (gH S) cH hcH).contDiffAt
        (cH.open_target.mem_nhds hmem)).continuousAt
    let va : Plane := if a = 0 then (1, 0) else (0, 1)
    let vb : Plane := if b = 0 then (1, 0) else (0, 1)
    have hfa_cont : ContinuousAt (fun w => fderiv ℝ ψ w va) (0, 0) :=
      (ContinuousLinearMap.apply ℝ Vec3 va).continuous.continuousAt.comp
        (hψ_at.fderiv_right (m := ∞) (by simp)).continuousAt
    have hfb_cont : ContinuousAt (fun w => fderiv ℝ ψ w vb) (0, 0) :=
      (ContinuousLinearMap.apply ℝ Vec3 vb).continuous.continuousAt.comp
        (hψ_at.fderiv_right (m := ∞) (by simp)).continuousAt
    have hcomp_cont : ContinuousAt (fun w => BH (ψ w) (fderiv ℝ ψ w va) (fderiv ℝ ψ w vb)) (0, 0) :=
      ((hBH_cont.comp hψ_at.continuousAt).clm_apply hfa_cont).clm_apply hfb_cont
    refine hcomp_cont.congr ?_
    filter_upwards [P.sliceMap_smooth.continuous.continuousAt.preimage_mem_nhds
      (cH.open_source.mem_nhds (by rw [P.sliceMap_zero]; exact hq₀_c))] with w hw
    have hcomp_mf : ∀ v₀ : Plane, fderiv ℝ ψ w v₀ =
        mvfderiv 𝓘(ℝ, Vec3) cH (P.sliceMap w) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) P.sliceMap w v₀) := fun v₀ => by
      have hψ_dw : DifferentiableAt ℝ ψ w :=
        (contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas hcH hw).comp w
          P.sliceMap_smooth.contMDiffAt)).differentiableAt (by simp)
      have h1 : fderiv ℝ ψ w v₀ = mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) ψ w v₀ :=
        congrArg (fun T => T v₀) hψ_dw.hasFDerivAt.hasMFDerivAt.mfderiv.symm
      exact h1.trans (mfderiv_comp_apply (I := 𝓘(ℝ, Plane)) (I' := 𝓘(ℝ, Vec3)) (I'' := 𝓘(ℝ, Vec3)) w
        ((contMDiffAt_of_mem_maximalAtlas hcH hw).mdifferentiableAt (by simp))
        (P.sliceMap_smooth.mdifferentiable (by simp) w) v₀)
    rw [hcomp_mf va, hcomp_mf vb]
    exact metricInChart_apply_mvfderiv (gH S) cH hcH hw _ _
  have hgP0 : gP 0 0 (0, 0) = 1 ∧ gP 0 1 (0, 0) = 0 ∧ gP 1 1 (0, 0) = 1 := by
    have h0 : ∀ a b : Fin 2, gP a b (0, 0) =
        (gH S).form q₀ (if a = 0 then P.e₁ else P.e₂) (if b = 0 then P.e₁ else P.e₂) := by
      intro a b
      dsimp only [gP]
      have h1 : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) P.sliceMap (0, 0) (if a = 0 then (1, 0) else (0, 1)) =
          if a = 0 then P.e₁ else P.e₂ := by
        rw [hslice_d0]; split_ifs <;> simp
      have h2 : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) P.sliceMap (0, 0) (if b = 0 then (1, 0) else (0, 1)) =
          if b = 0 then P.e₁ else P.e₂ := by
        rw [hslice_d0]; split_ifs <;> simp
      rw [h1, h2]
      have haux : ∀ {r : S.H} (_ : r = q₀) (u₁ u₂ : Vec3),
          (gH S).form r u₁ u₂ = (gH S).form q₀ u₁ u₂ := by rintro _ rfl _ _; rfl
      exact haux P.sliceMap_zero _ _
    exact ⟨by simpa [h0] using P.e₁_unit, by simpa [h0] using P.e₁₂_orth, by simpa [h0] using P.e₂_unit⟩
  -- For `w : Plane`, `(gH S).form (P.sliceMap w) (v' · ΦH) (v' · ΦH) = (-w.2)² gP 0 0 w + 2 (-w.2) w.1 gP 0 1 w + w.1² gP 1 1 w`
  have hqv_slice : ∀ w : Plane,
      (gH S).form (P.sliceMap w)
        ((v'.1 : ℝ) • ΦH₁ S (P.sliceMap w) + (v'.2 : ℝ) • ΦH₂ S (P.sliceMap w))
        ((v'.1 : ℝ) • ΦH₁ S (P.sliceMap w) + (v'.2 : ℝ) • ΦH₂ S (P.sliceMap w)) =
      (-w.2) ^ 2 * gP 0 0 w + 2 * (-w.2) * w.1 * gP 0 1 w + w.1 ^ 2 * gP 1 1 w := by
    intro w
    have hfun : (fun τ : ℝ => axialH S ((v'.1 : ℝ) * τ) ((v'.2 : ℝ) * τ) (P.sliceMap w)) =
        P.sliceMap ∘ fun τ => rotPlane τ w := funext fun τ => P.sliceMap_equiv τ w
    have hrot_d : HasDerivAt (fun τ : ℝ => rotPlane τ w) (-w.2, w.1) 0 := by
      have hd1 : HasDerivAt (fun τ : ℝ => Real.cos τ * w.1 - Real.sin τ * w.2) (-w.2) 0 := by
        simpa [Real.sin_zero, Real.cos_zero] using
          ((Real.hasDerivAt_cos 0).mul_const w.1).fun_sub ((Real.hasDerivAt_sin 0).mul_const w.2)
      have hd2 : HasDerivAt (fun τ : ℝ => Real.sin τ * w.1 + Real.cos τ * w.2) w.1 0 := by
        simpa [Real.sin_zero, Real.cos_zero] using
          ((Real.hasDerivAt_sin 0).mul_const w.1).fun_add ((Real.hasDerivAt_cos 0).mul_const w.2)
      exact hd1.prodMk hd2
    have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Plane)) (I'' := 𝓘(ℝ, Vec3)) (0 : ℝ)
      (P.sliceMap_smooth.mdifferentiable (by simp) (rotPlane 0 w))
      hrot_d.differentiableAt.mdifferentiableAt (1 : ℝ)
    have hrot_mf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) (fun τ => rotPlane τ w) 0 (1 : ℝ) = (-w.2, w.1) := by
      rw [hrot_d.hasFDerivAt.hasMFDerivAt.mfderiv]
      change (1 : ℝ) • (-w.2, w.1) = (-w.2, w.1); exact one_smul ℝ (-w.2, w.1)
    have hrot0 : rotPlane 0 w = w := by simp [rotPlane]
    have hgen : (v'.1 : ℝ) • ΦH₁ S (P.sliceMap w) + (v'.2 : ℝ) • ΦH₂ S (P.sliceMap w) =
        (-w.2) • mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) P.sliceMap w (1, 0) +
        w.1 • mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) P.sliceMap w (0, 1) := by
      have h1 : (v'.1 : ℝ) • ΦH₁ S (P.sliceMap w) + (v'.2 : ℝ) • ΦH₂ S (P.sliceMap w) =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (P.sliceMap ∘ fun τ => rotPlane τ w) 0 (1 : ℝ) :=
        (mfderiv_axialH_lincomb S (v'.1 : ℝ) (v'.2 : ℝ) (P.sliceMap w)).symm.trans
          (congrArg (fun g => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) g 0 (1 : ℝ)) hfun)
      have haux : ∀ {z : Plane} (_ : z = w) (u : Plane),
          mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) P.sliceMap z u =
            mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) P.sliceMap w u := by rintro _ rfl _; rfl
      have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (P.sliceMap ∘ fun τ => rotPlane τ w) 0 (1 : ℝ) =
          mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) P.sliceMap w (-w.2, w.1) := by
        calc mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (P.sliceMap ∘ fun τ => rotPlane τ w) 0 (1 : ℝ)
            = mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) P.sliceMap (rotPlane 0 w)
                (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) (fun τ => rotPlane τ w) 0 (1 : ℝ)) := hcomp
          _ = mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) P.sliceMap w (-w.2, w.1) := by
              rw [hrot_mf]; exact haux hrot0 (-w.2, w.1)
      have hdecomp : ((-w.2 : ℝ), w.1) = (-w.2) • ((1 : ℝ), (0 : ℝ)) + w.1 • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      calc (v'.1 : ℝ) • ΦH₁ S (P.sliceMap w) + (v'.2 : ℝ) • ΦH₂ S (P.sliceMap w)
          = mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) P.sliceMap w ((-w.2) • ((1 : ℝ), (0 : ℝ)) + w.1 • ((0 : ℝ), (1 : ℝ))) := by
            rw [h1, h2, ← hdecomp]
        _ = (-w.2) • mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) P.sliceMap w (1, 0) +
            w.1 • mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) P.sliceMap w (0, 1) := by
            rw [map_add, map_smul, map_smul]
    rw [hgen]
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [(gH S).symmetric (P.sliceMap w)
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) P.sliceMap w (0, 1))
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) P.sliceMap w (1, 0))]
    dsimp only [gP]; simp only [Fin.isValue, ↓reduceIte, one_ne_zero]; ring
  -- Combine `hm.γ (s₀ + t) = axialH (u.1 θ) (u.2 θ) (P.sliceMap (w₁, w₂))` with `axialH_isom`!
  have hqv_t_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
      q_v 0 (s₀ + t) =
        (-x t 2) ^ 2 * gP 0 0 (x t 1, x t 2) +
        2 * (-x t 2) * x t 1 * gP 0 1 (x t 1, x t 2) +
        (x t 1) ^ 2 * gP 1 1 (x t 1, x t 2) := by
    have hdom_ev : ∀ᶠ t in 𝓝 (0 : ℝ), s₀ + t ∈ Ioo (-hm.ε) (hm.L_H + hm.ε) :=
      (continuousAt_const.add continuousAt_id).preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (by simpa using hs₀_dom))
    filter_upwards [hFx_ev, hdom_ev] with t ht hdom
    rw [hqv_eq (s₀ + t) hdom, ← ht]
    dsimp only [F]
    set θ₁ := (P.u.1 : ℝ) * x t 0
    set θ₂ := (P.u.2 : ℝ) * x t 0
    set r := P.sliceMap (x t 1, x t 2)
    have hpush : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂) r
        ((v'.1 : ℝ) • ΦH₁ S r + (v'.2 : ℝ) • ΦH₂ S r) =
        (v'.1 : ℝ) • ΦH₁ S (axialH S θ₁ θ₂ r) + (v'.2 : ℝ) • ΦH₂ S (axialH S θ₁ θ₂ r) := by
      have hcomm : (fun τ : ℝ => axialH S ((v'.1 : ℝ) * τ) ((v'.2 : ℝ) * τ) (axialH S θ₁ θ₂ r)) =
          axialH S θ₁ θ₂ ∘ fun τ : ℝ => axialH S ((v'.1 : ℝ) * τ) ((v'.2 : ℝ) * τ) r := by
        funext τ; simp only [Function.comp_apply, ← axialH_add, add_comm]
      have h1 := mfderiv_axialH_lincomb S (v'.1 : ℝ) (v'.2 : ℝ) (axialH S θ₁ θ₂ r)
      have h2 := mfderiv_axialH_lincomb S (v'.1 : ℝ) (v'.2 : ℝ) r
      have hmd_ax : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3)
          (fun τ : ℝ => axialH S ((v'.1 : ℝ) * τ) ((v'.2 : ℝ) * τ) r) 0 :=
        ((axialH_smooth S).comp
          (((contDiff_const.mul contDiff_id).contMDiff.prodMk
            (contDiff_const.mul contDiff_id).contMDiff).prodMk contMDiff_const)).mdifferentiable (by simp) 0
      have hmd_rot : MDifferentiable 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂) :=
        ((axialH_smooth S).comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)).mdifferentiable
          (by simp)
      have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Vec3)) (I'' := 𝓘(ℝ, Vec3)) (0 : ℝ)
        (hmd_rot (axialH S ((v'.1 : ℝ) * 0) ((v'.2 : ℝ) * 0) r)) hmd_ax (1 : ℝ)
      have h0 : axialH S ((v'.1 : ℝ) * 0) ((v'.2 : ℝ) * 0) r = r := by simp [axialH_zero]
      have haux : ∀ {p : S.H} (_ : p = r) (u : Vec3),
          mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂) p u =
            mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂) r u := by rintro _ rfl _; rfl
      have h1_eq : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3)
          (axialH S θ₁ θ₂ ∘ fun τ : ℝ => axialH S ((v'.1 : ℝ) * τ) ((v'.2 : ℝ) * τ) r) 0 (1 : ℝ) =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3)
            (fun τ : ℝ => axialH S ((v'.1 : ℝ) * τ) ((v'.2 : ℝ) * τ) (axialH S θ₁ θ₂ r)) 0 (1 : ℝ) := by
        have hmd1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3)
            (fun τ : ℝ => axialH S ((v'.1 : ℝ) * τ) ((v'.2 : ℝ) * τ) (axialH S θ₁ θ₂ r)) 0 :=
          ((axialH_smooth S).comp
            (((contDiff_const.mul contDiff_id).contMDiff.prodMk
              (contDiff_const.mul contDiff_id).contMDiff).prodMk contMDiff_const)).mdifferentiable (by simp) 0
        exact congrArg (fun T => T (1 : ℝ))
          (hmd1.hasMFDerivAt.congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun τ => (congrFun hcomm τ).symm)).mfderiv
      calc mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂) r
            ((v'.1 : ℝ) • ΦH₁ S r + (v'.2 : ℝ) • ΦH₂ S r)
          = mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂) r
              (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun τ : ℝ => axialH S ((v'.1 : ℝ) * τ) ((v'.2 : ℝ) * τ) r) 0 (1 : ℝ)) := by
              rw [← h2]
        _ = mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂)
              (axialH S ((v'.1 : ℝ) * 0) ((v'.2 : ℝ) * 0) r)
              (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun τ : ℝ => axialH S ((v'.1 : ℝ) * τ) ((v'.2 : ℝ) * τ) r) 0 (1 : ℝ)) :=
              (haux h0 _).symm
        _ = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3)
              (axialH S θ₁ θ₂ ∘ fun τ : ℝ => axialH S ((v'.1 : ℝ) * τ) ((v'.2 : ℝ) * τ) r) 0 (1 : ℝ) := hc.symm
        _ = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3)
              (fun τ : ℝ => axialH S ((v'.1 : ℝ) * τ) ((v'.2 : ℝ) * τ) (axialH S θ₁ θ₂ r)) 0 (1 : ℝ) := h1_eq
        _ = (v'.1 : ℝ) • ΦH₁ S (axialH S θ₁ θ₂ r) + (v'.2 : ℝ) • ΦH₂ S (axialH S θ₁ θ₂ r) := h1
    rw [← hpush, axialH_isom S θ₁ θ₂ r, hqv_slice (x t 1, x t 2)]
  exact ⟨x, x', gP, hx_at, hx0, hdx, hx'_sq, hgP_cont, hgP0.1, hgP0.2.1, hgP0.2.2, hqv_t_ev⟩

/-- At either horizon pole `s₀ ∈ {0, hm.L_H}` with primitive vanishing lattice vector `v`, the
double Hadamard quotient `φ₀₀(0, s₀) = lim_{s → s₀} (vᵀ f(0, s) v) / (s - s₀)²` equals `1`,
reflecting smooth `2π`-periodic Euclidean regularity of `S.H` at the polar axis. -/
theorem pole_phi00_eq_one (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hm : HorizonMeridianData S vL vR) {l_dom : ℝ} (hl_dom_pos : 0 < l_dom)
    (hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S))
    {s₀ : ℝ} (hs₀ : s₀ = 0 ∨ s₀ = hm.L_H) (v : ℤ × ℤ) (hv_prim : PrimitiveLatticeVec v)
    (hv_van : (v.1 : ℝ) • S.Φ₁ (S.horizonEmb (hm.γ s₀)) +
      (v.2 : ℝ) • S.Φ₂ (S.horizonEmb (hm.γ s₀)) = 0) :
    let q_v : ℝ → ℝ → ℝ := fun l s =>
      (v.1 : ℝ) ^ 2 * G_raw S hm l s 3 3 + 2 * (v.1 : ℝ) * (v.2 : ℝ) * G_raw S hm l s 3 4 +
      (v.2 : ℝ) ^ 2 * G_raw S hm l s 4 4
    hadamardDivSnd s₀ (hadamardDivSnd s₀ q_v) 0 s₀ = 1 := by
  intro q_v
  have hs₀_dom : s₀ ∈ Ioo (-hm.ε) (hm.L_H + hm.ε) := by
    rcases hs₀ with rfl | rfl
    · exact ⟨by linarith [hm.ε_pos], by linarith [hm.L_H_pos, hm.ε_pos]⟩
    · exact ⟨by linarith [hm.L_H_pos, hm.ε_pos], by linarith [hm.ε_pos]⟩
  have h0_dom : (0 : ℝ) ∈ Ioo (-l_dom) l_dom := ⟨by linarith, hl_dom_pos⟩
  obtain ⟨x, x', gP, hx_at, hx0, hdx, hx'_sq, hgP_cont, hgP00, hgP01, hgP11, hqv_t_ev⟩ :=
    pole_qv_asymptotic S hm hl_dom_pos hl_dom hs₀ v hv_prim hv_van
  -- Divide by `t²` and pass to the limit `t → 0` along `𝓝[≠] 0`!
  have hqv_sm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => q_v p.1 p.2)
      (Ioo (-l_dom) l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε)) := by
    have h33 := G_raw_smooth S hm hl_dom 3 3
    have h34 := G_raw_smooth S hm hl_dom 3 4
    have h44 := G_raw_smooth S hm hl_dom 4 4
    exact ((contDiffOn_const.mul h33).add (contDiffOn_const.mul h34)).add (contDiffOn_const.mul h44)
  have hqv_0 : ∀ l ∈ Ioo (-l_dom) l_dom, q_v l s₀ = 0 := fun l hl => by
    have hv_l : (v.1 : ℝ) • S.Φ₁ (collarSec S hm l s₀) + (v.2 : ℝ) • S.Φ₂ (collarSec S hm l s₀) = 0 := by
      have h_use : ∀ (v₀ : ℤ × ℤ),
          (v₀.1 : ℝ) • S.Φ₁ (S.horizonEmb (hm.γ s₀)) + (v₀.2 : ℝ) • S.Φ₂ (S.horizonEmb (hm.γ s₀)) = 0 →
          (v₀.1 : ℝ) • S.Φ₁ (collarSec S hm l s₀) + (v₀.2 : ℝ) • S.Φ₂ (collarSec S hm l s₀) = 0 := by
        intro v₀ hv₀
        have hv₀H : (v₀.1 : ℝ) • ΦH₁ S (hm.γ s₀) + (v₀.2 : ℝ) • ΦH₂ S (hm.γ s₀) = 0 := by
          apply mfderiv_horizonEmb_inj S (hm.γ s₀)
          rw [map_add, map_smul, map_smul, mfderiv_horizonEmb_ΦH₁, mfderiv_horizonEmb_ΦH₂, map_zero]
          exact hv₀
        have hfix : ∀ θ : ℝ, S.axialFlow ((v₀.1 : ℝ) * θ) ((v₀.2 : ℝ) * θ) (collarSec S hm l s₀) =
            collarSec S hm l s₀ := fun θ => by
          unfold collarSec
          rw [psiGN_axial_equiv S hl_dom 0 ((v₀.1 : ℝ) * θ) ((v₀.2 : ℝ) * θ) hl (hm.γ s₀),
            axialH_fix_of_lincomb_zero S hv₀H θ]
        have hconst : (fun θ : ℝ => S.axialFlow ((v₀.1 : ℝ) * θ) ((v₀.2 : ℝ) * θ) (collarSec S hm l s₀)) =
            fun _ => collarSec S hm l s₀ := funext hfix
        have hgen := mfderiv_axialFlow_lincomb S (v₀.1 : ℝ) (v₀.2 : ℝ) (collarSec S hm l s₀)
        rw [hconst, mfderiv_const] at hgen
        exact hgen.symm
      exact h_use v hv_van
    have hbv := gaussianNullMap_basis_vectors S hm hl_dom hl hs₀_dom
    have h1 : S.g.form (collarSec S hm l s₀)
        ((v.1 : ℝ) • S.Φ₁ (collarSec S hm l s₀) + (v.2 : ℝ) • S.Φ₂ (collarSec S hm l s₀))
        ((v.1 : ℝ) • S.Φ₁ (collarSec S hm l s₀) + (v.2 : ℝ) • S.Φ₂ (collarSec S hm l s₀)) = 0 := by
      rw [hv_l, map_zero]
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul] at h1
    rw [S.g.symmetric (collarSec S hm l s₀) (S.Φ₂ _) (S.Φ₁ _)] at h1
    have hq_eq : q_v l s₀ =
        (v.1 : ℝ) * ((v.1 : ℝ) * S.g.form (collarSec S hm l s₀) (S.Φ₁ _) (S.Φ₁ _) +
          (v.2 : ℝ) * S.g.form (collarSec S hm l s₀) (S.Φ₁ _) (S.Φ₂ _)) +
        (v.2 : ℝ) * ((v.1 : ℝ) * S.g.form (collarSec S hm l s₀) (S.Φ₁ _) (S.Φ₂ _) +
          (v.2 : ℝ) * S.g.form (collarSec S hm l s₀) (S.Φ₂ _) (S.Φ₂ _)) := by
      simp only [q_v, G_raw, hbv.2.2.2.1, hbv.2.2.2.2]; ring
    rw [hq_eq, h1]
  have hqv_even : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ t, |t| < hm.ε → q_v l (s₀ - t) = q_v l (s₀ + t) := by
    intro l hl t ht
    have hp33 := G_raw_pole_parities S hm hl_dom hl ht 3 3
    have hp34 := G_raw_pole_parities S hm hl_dom hl ht 3 4
    have hp44 := G_raw_pole_parities S hm hl_dom hl ht 4 4
    rcases hs₀ with rfl | rfl
    · simp only [zero_sub, zero_add]
      have h33 : G_raw S hm l (-t) 3 3 = G_raw S hm l t 3 3 := by simpa using hp33.1
      have h34 : G_raw S hm l (-t) 3 4 = G_raw S hm l t 3 4 := by simpa using hp34.1
      have h44 : G_raw S hm l (-t) 4 4 = G_raw S hm l t 4 4 := by simpa using hp44.1
      simp only [q_v, h33, h34, h44]
    · have h33 : G_raw S hm l (hm.L_H + t) 3 3 = G_raw S hm l (hm.L_H - t) 3 3 := by simpa using hp33.2
      have h34 : G_raw S hm l (hm.L_H + t) 3 4 = G_raw S hm l (hm.L_H - t) 3 4 := by simpa using hp34.2
      have h44 : G_raw S hm l (hm.L_H + t) 4 4 = G_raw S hm l (hm.L_H - t) 4 4 := by simpa using hp44.2
      simp only [q_v, h33, h34, h44]
  have hεc : -hm.ε ≤ s₀ - hm.ε := by rcases hs₀ with rfl | rfl <;> linarith [hm.L_H_pos]
  have hεd : s₀ + hm.ε ≤ hm.L_H + hm.ε := by rcases hs₀ with rfl | rfl <;> linarith [hm.L_H_pos]
  obtain ⟨hφ_sm, hφ_mul, _⟩ := double_hadamardDivSnd_even hs₀_dom hm.ε_pos hεc hεd hqv_sm hqv_0 hqv_even
  let φ₀₀ := hadamardDivSnd s₀ (hadamardDivSnd s₀ q_v)
  have hlim_lhs : Tendsto (fun t : ℝ => φ₀₀ 0 (s₀ + t)) (𝓝[≠] (0 : ℝ)) (𝓝 (φ₀₀ 0 s₀)) := by
    have hcont : ContinuousAt (fun t : ℝ => φ₀₀ 0 (s₀ + t)) 0 := by
      have h1 : ContinuousAt (fun p : ℝ × ℝ => φ₀₀ p.1 p.2) ((0 : ℝ), s₀ + 0) := by
        simpa only [add_zero] using
          (hφ_sm.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨h0_dom, hs₀_dom⟩)).continuousAt
      have h2 : ContinuousAt (fun t : ℝ => ((0 : ℝ), s₀ + t)) 0 :=
        continuousAt_const.prodMk
          ((contDiff_const.add contDiff_id : ContDiff ℝ ∞ (fun t : ℝ => s₀ + t)).continuous.continuousAt)
      exact h1.comp (f := fun t : ℝ => ((0 : ℝ), s₀ + t)) h2
    simpa only [add_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hslope1 : Tendsto (fun t : ℝ => x t 1 / t) (𝓝[≠] (0 : ℝ)) (𝓝 (x' 1)) := by
    have hd1 : HasDerivAt (fun t => x t 1) (x' 1) 0 := (hasDerivAt_pi.mp hdx) 1
    have h01 : x 0 1 = 0 := congrFun hx0 1
    simpa [slope_def_field, h01, sub_zero, div_eq_inv_mul] using hd1.tendsto_slope_zero
  have hslope2 : Tendsto (fun t : ℝ => x t 2 / t) (𝓝[≠] (0 : ℝ)) (𝓝 (x' 2)) := by
    have hd2 : HasDerivAt (fun t => x t 2) (x' 2) 0 := (hasDerivAt_pi.mp hdx) 2
    have h02 : x 0 2 = 0 := congrFun hx0 2
    simpa [slope_def_field, h02, sub_zero, div_eq_inv_mul] using hd2.tendsto_slope_zero
  have hw_tendsto : Tendsto (fun t : ℝ => (x t 1, x t 2)) (𝓝[≠] (0 : ℝ)) (𝓝 ((0 : ℝ), (0 : ℝ))) := by
    have hcont : ContinuousAt (fun t : ℝ => (x t 1, x t 2)) 0 :=
      ((continuous_apply (1 : Fin 3)).continuousAt.comp hx_at.continuousAt).prodMk
        ((continuous_apply (2 : Fin 3)).continuousAt.comp hx_at.continuousAt)
    have h0 : (x 0 1, x 0 2) = (0, 0) := Prod.ext (congrFun hx0 1) (congrFun hx0 2)
    rw [← h0]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_rhs : Tendsto (fun t : ℝ =>
      (-(x t 2 / t)) ^ 2 * gP 0 0 (x t 1, x t 2) +
      2 * (-(x t 2 / t)) * (x t 1 / t) * gP 0 1 (x t 1, x t 2) +
      (x t 1 / t) ^ 2 * gP 1 1 (x t 1, x t 2)) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have h1 := ((hslope2.neg.pow 2).mul ((hgP_cont 0 0).tendsto.comp hw_tendsto)).add
      ((((tendsto_const_nhds (x := (2 : ℝ))).mul hslope2.neg).mul hslope1).mul
        ((hgP_cont 0 1).tendsto.comp hw_tendsto))
    have h2 := h1.add ((hslope1.pow 2).mul ((hgP_cont 1 1).tendsto.comp hw_tendsto))
    have hval : (-x' 2) ^ 2 * gP 0 0 (0, 0) + 2 * -x' 2 * x' 1 * gP 0 1 (0, 0) +
        x' 1 ^ 2 * gP 1 1 (0, 0) = 1 := by
      rw [hgP00, hgP01, hgP11]; linarith [hx'_sq]
    rwa [hval] at h2
  have hev_eq : (fun t : ℝ => φ₀₀ 0 (s₀ + t)) =ᶠ[𝓝[≠] (0 : ℝ)] fun t : ℝ =>
      (-(x t 2 / t)) ^ 2 * gP 0 0 (x t 1, x t 2) +
      2 * (-(x t 2 / t)) * (x t 1 / t) * gP 0 1 (x t 1, x t 2) +
      (x t 1 / t) ^ 2 * gP 1 1 (x t 1, x t 2) := by
    have hdom_ev : ∀ᶠ t in 𝓝 (0 : ℝ), s₀ + t ∈ Ioo (-hm.ε) (hm.L_H + hm.ε) :=
      (continuousAt_const.add continuousAt_id).preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (by simpa using hs₀_dom))
    filter_upwards [nhdsWithin_le_nhds hqv_t_ev, nhdsWithin_le_nhds hdom_ev, self_mem_nhdsWithin]
      with t hqt hdom htne
    have hmul := hφ_mul 0 h0_dom (s₀ + t) hdom
    simp only [add_sub_cancel_left] at hmul
    have htne' : t ≠ 0 := htne
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 htne'
    have hdiv : φ₀₀ 0 (s₀ + t) = q_v 0 (s₀ + t) / t ^ 2 :=
      (eq_div_iff ht2).mpr (by linarith [hmul])
    rw [hdiv]; dsimp only [q_v]; rw [hqt]
    simp only [div_eq_mul_inv, ← inv_pow]; ring
  exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' hev_eq.symm)

end PoleDerivativeAndCurvature

/-! ## Section 4: 5D Vacuum Coordinate Ricci Transfer `coordinate_ricci5_of_chart` -/

section VacuumRicciTransfer

/-- Standard coordinate basis of `Coord5 = Fin 5 → ℝ`. -/
private abbrev stdBasis5 : Module.Basis Slot5 ℝ Coord5 := Pi.basisFun ℝ Slot5

/-- Pullback of `S.vacuum` (`Ric(g) = 0`) to `ricci5 G (l, s) i j = 0` at any interior point
`(l, s)` where `gaussianNullMap S sec` is a local diffeomorphism whose metric pullback is `G`
with nonvanishing determinant. -/
theorem coordinate_ricci5_of_chart (S : SmoothVacuumBlackHoleExterior)
    (sec : ℝ → ℝ → S.M) (G : ℝ × ℝ → Matrix Slot5 Slot5 ℝ)
    {Ω : Set Coord5} (hΩ_open : IsOpen Ω)
    (hF_sm : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ (gaussianNullMap S sec) Ω)
    {l s : ℝ} (hx₀_mem : (![0, l, s, 0, 0] : Coord5) ∈ Ω)
    (hbij : Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S sec) ![0, l, s, 0, 0]))
    (hG_symm : ∀ y ∈ Ω, ∀ i j : Slot5, G (y 1, y 2) i j = G (y 1, y 2) j i)
    (hG_det : ∀ᶠ y in 𝓝 (![0, l, s, 0, 0] : Coord5), (G (y 1, y 2)).det ≠ 0)
    (hG_pull : ∀ y ∈ Ω, ∀ i j : Slot5,
      S.g.form (gaussianNullMap S sec y)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S sec) y (Pi.single i 1))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S sec) y (Pi.single j 1)) =
      G (y 1, y 2) i j)
    (hG_diff : ∀ᶠ y in 𝓝 (![0, l, s, 0, 0] : Coord5),
      ∀ i j : Slot5, DifferentiableAt ℝ (fun p : ℝ × ℝ => G p i j) (y 1, y 2))
    (hΓ_diff : ∀ σ m n : Slot5,
      DifferentiableAt ℝ (fun p : ℝ × ℝ => Coordinate.christoffel rate5 G p σ m n) (l, s))
    (i j : Slot5) :
    ricci5 G (l, s) i j = 0 := by
  obtain ⟨D', hmet', htor', hreg', hric0⟩ := S.vacuum
  let F := gaussianNullMap S sec
  let x₀ : Coord5 := ![0, l, s, 0, 0]
  have hdim5 : Module.finrank ℝ Coord5 = Module.finrank ℝ Coord5 := rfl
  obtain ⟨η₀, U₀, gInv, hη₀_pos, hball_sub, hU₀_open, _, hFU₀, hF_inj, hleft, hright, _, hgInv_sm, _⟩ :=
    local_diffeo_of_bijective_mfderiv hdim5 hΩ_open hx₀_mem hF_sm hbij
  obtain ⟨r₁, hr₁_pos, hr₁_det⟩ := Metric.mem_nhds_iff.mp hG_det
  obtain ⟨r₂, hr₂_pos, hr₂_diff⟩ := Metric.mem_nhds_iff.mp hG_diff
  let η : ℝ := min η₀ (min r₁ r₂)
  have hη_pos : 0 < η := lt_min hη₀_pos (lt_min hr₁_pos hr₂_pos)
  have hball_le : Metric.ball x₀ η ⊆ Metric.ball x₀ η₀ := Metric.ball_subset_ball (min_le_left _ _)
  let V : Set S.M := F '' Metric.ball x₀ η
  have hV_sub : V ⊆ U₀ := by rw [← hFU₀]; exact Set.image_mono hball_le
  have hV_open : IsOpen V := by
    have hpre : V = U₀ ∩ gInv ⁻¹' Metric.ball x₀ η := by
      ext p; constructor
      · rintro ⟨y, hy, rfl⟩
        have hl := hleft y (hball_le hy)
        exact ⟨hFU₀ ▸ ⟨y, hball_le hy, rfl⟩, by simpa [F, hl] using hy⟩
      · rintro ⟨hpU, hpg⟩
        exact ⟨gInv p, hpg, hright p hpU⟩
    rw [hpre]
    exact hgInv_sm.continuousOn.isOpen_inter_preimage hU₀_open Metric.isOpen_ball
  let c : OpenPartialHomeomorph S.M Coord5 :=
    { toFun := gInv
      invFun := F
      source := V
      target := Metric.ball x₀ η
      map_source' := by rintro p ⟨y, hy, rfl⟩; have hl := hleft y (hball_le hy); simpa [F, hl] using hy
      map_target' := fun y hy => ⟨y, hy, rfl⟩
      left_inv' := fun p hp => hright p (hV_sub hp)
      right_inv' := fun y hy => hleft y (hball_le hy)
      open_source := hV_open
      open_target := Metric.isOpen_ball
      continuousOn_toFun := (hgInv_sm.mono hV_sub).continuousOn
      continuousOn_invFun := (hF_sm.mono (hball_le.trans hball_sub)).continuousOn }
  have hc_mem : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord5) ∞ S.M := by
    rw [IsManifold.mem_maximalAtlas_iff]
    intro e he
    have he_mem : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord5) ∞ S.M := IsManifold.subset_maximalAtlas he
    have h1 : ContDiffOn ℝ ∞ (e.symm.trans c) (e.symm.trans c).source := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (hgInv_sm.mono hV_sub).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas he_mem).mono fun y hy => hy.1)
        fun y hy => hy.2
    have h2 : ContDiffOn ℝ ∞ (c.symm.trans e) (c.symm.trans e).source := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (contMDiffOn_of_mem_maximalAtlas he_mem).comp
        ((hF_sm.mono (hball_le.trans hball_sub)).mono fun y hy => hy.1)
        fun y hy => hy.2
    refine ⟨?_, ?_⟩
    · rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
      simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.preimage_id,
        Set.range_id, Set.inter_univ, Function.id_comp, Function.comp_id]
      exact ⟨h2, h1⟩
    · rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
      simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.preimage_id,
        Set.range_id, Set.inter_univ, Function.id_comp, Function.comp_id]
      exact ⟨h1, h2⟩
  -- On `Metric.ball x₀ η`, `metricInChart c y (Pi.single a 1) (Pi.single b 1) = G (y 1, y 2) a b`
  have hmet_eq : ∀ y ∈ Metric.ball x₀ η, ∀ a b : Slot5,
      AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c y (Pi.single a 1) (Pi.single b 1) =
      G (y 1, y 2) a b := by
    intro y hy a b
    have hy_t : y ∈ c.target := hy
    change S.g.form (c.symm y) (AtlasChart.field c (Pi.single a 1) (c.symm y))
      (AtlasChart.field c (Pi.single b 1) (c.symm y)) = G (y 1, y 2) a b
    rw [AtlasChart.field_eq_inverse_derivative c hc_mem hy_t (Pi.single a 1),
      AtlasChart.field_eq_inverse_derivative c hc_mem hy_t (Pi.single b 1)]
    exact hG_pull y (hball_sub (hball_le hy)) a b
  -- Chain rule relating `fderiv ℝ (fun z => f (z 1, z 2)) y (Pi.single a 1)` to `rate5 a f (y 1, y 2)`
  have hcomp12 : ∀ (f : ℝ × ℝ → ℝ) (y : Coord5),
      DifferentiableAt ℝ f (y 1, y 2) →
      DifferentiableAt ℝ (fun z : Coord5 => f (z 1, z 2)) y := by
    intro f y hf
    let proj12 : Coord5 →L[ℝ] (ℝ × ℝ) :=
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 5)).prod (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 5))
    have hcomp : HasFDerivAt (fun z : Coord5 => f (z 1, z 2)) ((fderiv ℝ f (y 1, y 2)).comp proj12) y :=
      hf.hasFDerivAt.comp y proj12.hasFDerivAt
    exact hcomp.differentiableAt
  have hrate5_eq : ∀ (f : ℝ × ℝ → ℝ) (y : Coord5) (a : Slot5),
      DifferentiableAt ℝ f (y 1, y 2) →
      fderiv ℝ (fun z : Coord5 => f (z 1, z 2)) y (Pi.single a 1) = rate5 a f (y 1, y 2) := by
    intro f y a hf
    let proj12 : Coord5 →L[ℝ] (ℝ × ℝ) :=
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 5)).prod (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 5))
    have hcomp : HasFDerivAt (fun z : Coord5 => f (z 1, z 2)) ((fderiv ℝ f (y 1, y 2)).comp proj12) y :=
      hf.hasFDerivAt.comp y proj12.hasFDerivAt
    rw [hcomp.fderiv]
    change fderiv ℝ f (y 1, y 2) (proj12 (Pi.single a 1)) = rate5 a f (y 1, y 2)
    fin_cases a
    · change fderiv ℝ f (y 1, y 2) (proj12 (Pi.single 0 1)) = rate5 0 f (y 1, y 2)
      have h0 : proj12 (Pi.single 0 1) = 0 := by ext <;> simp [proj12]
      rw [h0, map_zero]; rfl
    · change fderiv ℝ f (y 1, y 2) (proj12 (Pi.single 1 1)) = rate5 1 f (y 1, y 2)
      have h1 : proj12 (Pi.single 1 1) = (1, 0) := by ext <;> simp [proj12]
      rw [h1]; rfl
    · change fderiv ℝ f (y 1, y 2) (proj12 (Pi.single 2 1)) = rate5 2 f (y 1, y 2)
      have h2 : proj12 (Pi.single 2 1) = (0, 1) := by ext <;> simp [proj12]
      rw [h2]; rfl
    · change fderiv ℝ f (y 1, y 2) (proj12 (Pi.single 3 1)) = rate5 3 f (y 1, y 2)
      have h3 : proj12 (Pi.single 3 1) = 0 := by ext <;> simp [proj12]
      rw [h3, map_zero]; rfl
    · change fderiv ℝ f (y 1, y 2) (proj12 (Pi.single 4 1)) = rate5 4 f (y 1, y 2)
      have h4 : proj12 (Pi.single 4 1) = 0 := by ext <;> simp [proj12]
      rw [h4, map_zero]; rfl
  -- Identify `AtlasChart.connectionCoefficient stdBasis5 c D' (c.symm y)` with `Coordinate.christoffel rate5 G (y 1, y 2)`
  have hΓ_eq : ∀ y ∈ Metric.ball x₀ η, ∀ σ m n : Slot5,
      AtlasChart.connectionCoefficient stdBasis5 c D' (c.symm y) σ m n =
      Coordinate.christoffel rate5 G (y 1, y 2) σ m n := by
    intro y hy σ m n
    have hy_t : y ∈ c.target := hy
    have hp_s : c.symm y ∈ c.source := c.map_target hy_t
    have hy_Ω : y ∈ Ω := hball_sub (hball_le hy)
    have hdet : (G (y 1, y 2)).det ≠ 0 := hr₁_det (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy)
    have hdiff := hr₂_diff (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hy)
    let Γ_int : Slot5 → ℝ := fun τ => AtlasChart.connectionCoefficient stdBasis5 c D' (c.symm y) τ m n
    let Γ_coord : Slot5 → ℝ := fun τ => Coordinate.christoffel rate5 G (y 1, y 2) τ m n
    -- Express `connectionSymbol` components in `stdBasis5`
    have hsym_eq : ∀ a b : Slot5,
        AtlasChart.connectionSymbol (Module.finBasis ℝ Coord5) c D' (c.symm y) (Pi.single a 1) (Pi.single b 1) =
        ∑ τ : Slot5, AtlasChart.connectionCoefficient stdBasis5 c D' (c.symm y) τ b a • Pi.single τ 1 := by
      intro a b
      rw [AtlasChart.connectionSymbol_apply (Module.finBasis ℝ Coord5) c hc_mem D' hp_s]
      have hrepr : ∀ v : Coord5, v = ∑ τ : Slot5, (stdBasis5.repr v) τ • Pi.single τ 1 := fun v => by
        simpa [stdBasis5] using (stdBasis5.sum_repr v).symm
      rw [hrepr (mvfderiv 𝓘(ℝ, Coord5) c (c.symm y)
        (D' (AtlasChart.field c (Pi.single a 1)) (c.symm y) (AtlasChart.field c (Pi.single b 1) (c.symm y))))]
      simp [AtlasChart.connectionCoefficient, CurvatureOperator.along, AtlasConnection.coordinateVelocity, stdBasis5]
    have hΓ_symm : ∀ τ a b : Slot5,
        AtlasChart.connectionCoefficient stdBasis5 c D' (c.symm y) τ a b =
        AtlasChart.connectionCoefficient stdBasis5 c D' (c.symm y) τ b a := by
      intro τ a b
      have h := AtlasChart.connectionSymbol_symmetric D' htor' c hc_mem hp_s (Pi.single b 1) (Pi.single a 1)
      rw [hsym_eq b a, hsym_eq a b] at h
      have hc := congrFun h τ
      simpa [Finset.sum_apply, Pi.smul_apply, Pi.single_apply] using hc
    have hrate_G : ∀ a b k : Slot5,
        fderiv ℝ (AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c) y
          (Pi.single k 1) (Pi.single a 1) (Pi.single b 1) =
        rate5 k (fun p => G p a b) (y 1, y 2) := by
      intro a b k
      have hB_sm := AtlasChart.metricInChart_smooth S.g.toPseudoRiemannianMetric c hc_mem
      let ray : ℝ → Coord5 := fun t => y + t • Pi.single k (1 : ℝ)
      have hray : HasDerivAt ray (Pi.single k 1) 0 := by
        simpa [ray] using (hasDerivAt_const (0 : ℝ) y).fun_add
          ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single k (1 : ℝ) : Coord5))
      have hd1 := hasDerivAt_bilinear_comp c.open_target hB_sm (by simp [ray]) hy_t hray
        (hasDerivAt_const (0 : ℝ) (Pi.single a 1)) (hasDerivAt_const (0 : ℝ) (Pi.single b 1))
      simp only [map_zero, _root_.zero_apply, add_zero] at hd1
      have hray_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ray t ∈ Metric.ball x₀ η :=
        hray.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by simpa [ray] using hy))
      have hev : (fun t : ℝ => AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c
          (ray t) (Pi.single a 1) (Pi.single b 1)) =ᶠ[𝓝 (0 : ℝ)]
          fun t : ℝ => G (ray t 1, ray t 2) a b := by
        filter_upwards [hray_ev] with t ht
        exact hmet_eq (ray t) ht a b
      have hd2_z : DifferentiableAt ℝ (fun z : Coord5 => G (z 1, z 2) a b) y :=
        hcomp12 (fun p => G p a b) y (hdiff a b)
      have hd2 : HasDerivAt (fun t : ℝ => G (ray t 1, ray t 2) a b)
          (fderiv ℝ (fun z : Coord5 => G (z 1, z 2) a b) y (Pi.single k 1)) 0 := by
        have h' : HasFDerivAt (fun z : Coord5 => G (z 1, z 2) a b)
            (fderiv ℝ (fun z : Coord5 => G (z 1, z 2) a b) y) (ray 0) := by
          simpa [ray] using hd2_z.hasFDerivAt
        exact h'.comp_hasDerivAt 0 hray
      exact ((hd1.congr_of_eventuallyEq hev.symm).unique hd2).trans
        (hrate5_eq (fun p => G p a b) y k (hdiff a b))
    have hcomp_rate : ∀ a b k : Slot5,
        rate5 k (fun p => G p a b) (y 1, y 2) =
        ∑ τ : Slot5, G (y 1, y 2) τ b * AtlasChart.connectionCoefficient stdBasis5 c D' (c.symm y) τ k a +
        ∑ τ : Slot5, G (y 1, y 2) τ a * AtlasChart.connectionCoefficient stdBasis5 c D' (c.symm y) τ k b := by
      intro a b k
      rw [← hrate_G a b k,
        AtlasChart.metricInChart_compatible_rate S.g.toPseudoRiemannianMetric D' hmet' c hc_mem hy_t
          (Pi.single k 1) (Pi.single a 1) (Pi.single b 1),
        hsym_eq a k, hsym_eq b k]
      have hlin : ∀ (w : Slot5) (u : Slot5 → ℝ),
          AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c y
            (∑ τ : Slot5, u τ • Pi.single τ 1) (Pi.single w 1) =
          ∑ τ : Slot5, G (y 1, y 2) τ w * u τ := fun w u => by
        let L := (AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c y).flip (Pi.single w 1)
        change L (∑ τ : Slot5, u τ • Pi.single τ 1) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [map_smul, smul_eq_mul]
        change u τ * AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c y (Pi.single τ 1) (Pi.single w 1) = _
        rw [hmet_eq y hy τ w]; ring
      rw [hlin b, hlin a]
    -- Koszul identity: `∑ τ, G(k, τ) * Γ_int τ = (1/2) (∂_m G_{n k} + ∂_n G_{m k} - ∂_k G_{m n}) = ∑ τ, G(k, τ) * Γ_coord τ`
    have hvec_eq : ∀ k : Slot5, (∑ τ : Slot5, G (y 1, y 2) k τ * Γ_int τ) =
        ∑ τ : Slot5, G (y 1, y 2) k τ * Γ_coord τ := by
      intro k
      have h1 := hcomp_rate n k m
      have h2 := hcomp_rate m k n
      have h3 := hcomp_rate m n k
      have hlhs : ∑ τ : Slot5, G (y 1, y 2) k τ * Γ_int τ =
          (1 / 2 : ℝ) * (rate5 m (fun p => G p n k) (y 1, y 2) +
            rate5 n (fun p => G p m k) (y 1, y 2) - rate5 k (fun p => G p m n) (y 1, y 2)) := by
        rw [h1, h2, h3]
        have heq_sums :
            (∑ τ : Slot5, G (y 1, y 2) τ k * AtlasChart.connectionCoefficient stdBasis5 c D' (c.symm y) τ m n +
             ∑ τ : Slot5, G (y 1, y 2) τ n * AtlasChart.connectionCoefficient stdBasis5 c D' (c.symm y) τ m k) +
            (∑ τ : Slot5, G (y 1, y 2) τ k * AtlasChart.connectionCoefficient stdBasis5 c D' (c.symm y) τ n m +
             ∑ τ : Slot5, G (y 1, y 2) τ m * AtlasChart.connectionCoefficient stdBasis5 c D' (c.symm y) τ n k) -
            (∑ τ : Slot5, G (y 1, y 2) τ n * AtlasChart.connectionCoefficient stdBasis5 c D' (c.symm y) τ k m +
             ∑ τ : Slot5, G (y 1, y 2) τ m * AtlasChart.connectionCoefficient stdBasis5 c D' (c.symm y) τ k n) =
            2 * ∑ τ : Slot5, G (y 1, y 2) k τ * Γ_int τ := by
          have ha : ∑ τ : Slot5, G (y 1, y 2) τ k * AtlasChart.connectionCoefficient stdBasis5 c D' (c.symm y) τ m n =
              ∑ τ : Slot5, G (y 1, y 2) k τ * Γ_int τ :=
            Finset.sum_congr rfl fun τ _ => by rw [hG_symm y hy_Ω τ k]
          have hb : ∑ τ : Slot5, G (y 1, y 2) τ k * AtlasChart.connectionCoefficient stdBasis5 c D' (c.symm y) τ n m =
              ∑ τ : Slot5, G (y 1, y 2) k τ * Γ_int τ :=
            Finset.sum_congr rfl fun τ _ => by rw [hG_symm y hy_Ω τ k, hΓ_symm τ n m]
          have hc : ∑ τ : Slot5, G (y 1, y 2) τ n * AtlasChart.connectionCoefficient stdBasis5 c D' (c.symm y) τ m k =
              ∑ τ : Slot5, G (y 1, y 2) τ n * AtlasChart.connectionCoefficient stdBasis5 c D' (c.symm y) τ k m :=
            Finset.sum_congr rfl fun τ _ => by rw [hΓ_symm τ m k]
          have hd : ∑ τ : Slot5, G (y 1, y 2) τ m * AtlasChart.connectionCoefficient stdBasis5 c D' (c.symm y) τ n k =
              ∑ τ : Slot5, G (y 1, y 2) τ m * AtlasChart.connectionCoefficient stdBasis5 c D' (c.symm y) τ k n :=
            Finset.sum_congr rfl fun τ _ => by rw [hΓ_symm τ n k]
          rw [ha, hb, hc, hd]; ring
        linarith [heq_sums]
      have hrhs : ∑ τ : Slot5, G (y 1, y 2) k τ * Γ_coord τ =
          (1 / 2 : ℝ) * (rate5 m (fun p => G p n k) (y 1, y 2) +
            rate5 n (fun p => G p m k) (y 1, y 2) - rate5 k (fun p => G p m n) (y 1, y 2)) := by
        have hinv : G (y 1, y 2) * (G (y 1, y 2))⁻¹ = 1 :=
          Matrix.mul_nonsing_inv (G (y 1, y 2)) (isUnit_iff_ne_zero.mpr hdet)
        dsimp only [Γ_coord, Coordinate.christoffel]
        calc ∑ τ : Slot5, G (y 1, y 2) k τ *
              ((1 / 2 : ℝ) * ∑ r : Slot5, (G (y 1, y 2))⁻¹ τ r *
                (rate5 m (fun p => G p n r) (y 1, y 2) +
                 rate5 n (fun p => G p m r) (y 1, y 2) -
                 rate5 r (fun p => G p m n) (y 1, y 2)))
            = (1 / 2 : ℝ) * ∑ r : Slot5, (∑ τ : Slot5, G (y 1, y 2) k τ * (G (y 1, y 2))⁻¹ τ r) *
                (rate5 m (fun p => G p n r) (y 1, y 2) +
                 rate5 n (fun p => G p m r) (y 1, y 2) -
                 rate5 r (fun p => G p m n) (y 1, y 2)) := by
              simp_rw [mul_left_comm (G (y 1, y 2) k _) (1 / 2 : ℝ), ← Finset.mul_sum]
              congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun τ _ => by ring
          _ = (1 / 2 : ℝ) * ∑ r : Slot5, (if k = r then (1 : ℝ) else 0) *
                (rate5 m (fun p => G p n r) (y 1, y 2) +
                 rate5 n (fun p => G p m r) (y 1, y 2) -
                 rate5 r (fun p => G p m n) (y 1, y 2)) := by
              congr 1; refine Finset.sum_congr rfl fun r _ => ?_
              have hkr : ∑ τ : Slot5, G (y 1, y 2) k τ * (G (y 1, y 2))⁻¹ τ r =
                  if k = r then (1 : ℝ) else 0 := by
                have := congrFun (congrFun hinv k) r
                simpa [Matrix.mul_apply, Matrix.one_apply] using this
              rw [hkr]
          _ = (1 / 2 : ℝ) * (rate5 m (fun p => G p n k) (y 1, y 2) +
                rate5 n (fun p => G p m k) (y 1, y 2) -
                rate5 k (fun p => G p m n) (y 1, y 2)) := by simp
      exact hlhs.trans hrhs.symm
    have hmul : G (y 1, y 2) *ᵥ (Γ_int - Γ_coord) = 0 := by
      ext k
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply]
      exact sub_eq_zero.mpr (hvec_eq k)
    have hzero : Γ_int - Γ_coord = 0 := by
      have h := congrArg ((G (y 1, y 2))⁻¹ *ᵥ ·) hmul
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h
    exact sub_eq_zero.mp (congrFun hzero σ)
  -- Differentiate `hΓ_eq` at `x₀` and evaluate `AtlasChart.ricciTensor_basis` at `(j, i)`!
  have hx₀_ball : x₀ ∈ Metric.ball x₀ η := Metric.mem_ball_self hη_pos
  have hp₀_s : c.symm x₀ ∈ c.source := c.map_target hx₀_ball
  have hrate_Γ : ∀ a σ m n : Slot5,
      AtlasChart.connectionCoefficientRate stdBasis5 c D' (c.symm x₀) a σ m n =
      rate5 a (fun p => Coordinate.christoffel rate5 G p σ m n) (l, s) := by
    intro a σ m n
    unfold AtlasChart.connectionCoefficientRate
    rw [c.right_inv hx₀_ball]
    have hstd : stdBasis5 a = Pi.single a 1 := by simp [stdBasis5]
    rw [hstd]
    have hev : (fun y : Coord5 => AtlasChart.connectionCoefficient stdBasis5 c D' (c.symm y) σ m n) =ᶠ[𝓝 x₀]
        fun y : Coord5 => Coordinate.christoffel rate5 G (y 1, y 2) σ m n := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx₀_ball] with y hy
      exact hΓ_eq y hy σ m n
    rw [hev.fderiv_eq]
    have hx12 : (x₀ 1, x₀ 2) = (l, s) := rfl
    have hd := hrate5_eq (fun p => Coordinate.christoffel rate5 G p σ m n) x₀ a (by simpa [hx12] using hΓ_diff σ m n)
    simpa [hx12] using hd
  have hric_zero : CurvatureOperator.ricciTensor D' hreg' htor' (c.symm x₀)
      (AtlasChart.field c (stdBasis5 i) (c.symm x₀))
      (AtlasChart.field c (stdBasis5 j) (c.symm x₀)) = 0 := by
    rw [hric0 (c.symm x₀)]; rfl
  rw [AtlasChart.ricciTensor_basis stdBasis5 c hc_mem D' hreg' htor' hp₀_s j i] at hric_zero
  have hmatch : ricci5 G (l, s) i j =
      ∑ a : Slot5, (AtlasChart.connectionCoefficientRate stdBasis5 c D' (c.symm x₀) a a j i -
        AtlasChart.connectionCoefficientRate stdBasis5 c D' (c.symm x₀) j a a i +
        ∑ k : Slot5, (AtlasChart.connectionCoefficient stdBasis5 c D' (c.symm x₀) k j i *
            AtlasChart.connectionCoefficient stdBasis5 c D' (c.symm x₀) a a k -
          AtlasChart.connectionCoefficient stdBasis5 c D' (c.symm x₀) k a i *
            AtlasChart.connectionCoefficient stdBasis5 c D' (c.symm x₀) a j k)) := by
    unfold ricci5 Coordinate.ricci Coordinate.riemann
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hrate_Γ a a j i, hrate_Γ j a a i]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := hΓ_eq x₀ hx₀_ball k j i
    have h2 := hΓ_eq x₀ hx₀_ball a a k
    have h3 := hΓ_eq x₀ hx₀_ball k a i
    have h4 := hΓ_eq x₀ hx₀_ball a j k
    change _ = _
    rw [h1, h2, h3, h4]
    have hx12 : (x₀ 1, x₀ 2) = (l, s) := rfl
    rw [hx12]; ring
  exact hmatch.trans hric_zero

end VacuumRicciTransfer

/-! ## Section 5: Two-Strip Reduced Cramer Gluing & Final `degenerateCollarData_exists` -/

section DegenerateCollarAssembly

/-- First half of single-pole reduced Cramer strip: builds the smooth unimodular-basis reduced
determinant `D_red` with `(s - s₀)² * D_red = det f` and strict positivity `D_red > 0` on
`(-δ, δ) × K` via `pole_phi00_eq_one` and the tube lemma. -/
private theorem pole_strip_D_red (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hm : HorizonMeridianData S vL vR) {l_dom : ℝ} (hl_dom_pos : 0 < l_dom)
    (hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S))
    {s₀ : ℝ} (hs₀ : s₀ = 0 ∨ s₀ = hm.L_H) (v u : ℤ × ℤ) (hv_prim : PrimitiveLatticeVec v)
    (hunim : v.1 * u.2 - v.2 * u.1 = 1)
    (hv_van : (v.1 : ℝ) • S.Φ₁ (S.horizonEmb (hm.γ s₀)) +
      (v.2 : ℝ) • S.Φ₂ (S.horizonEmb (hm.γ s₀)) = 0) :
    let f : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun l s =>
      !![G_raw S hm l s 3 3, G_raw S hm l s 3 4; G_raw S hm l s 4 3, G_raw S hm l s 4 4]
    let ft00 : ℝ → ℝ → ℝ := fun l s =>
      (v.1 : ℝ) ^ 2 * G_raw S hm l s 3 3 + 2 * (v.1 : ℝ) * (v.2 : ℝ) * G_raw S hm l s 3 4 +
      (v.2 : ℝ) ^ 2 * G_raw S hm l s 4 4
    let ft01 : ℝ → ℝ → ℝ := fun l s =>
      (v.1 : ℝ) * (u.1 : ℝ) * G_raw S hm l s 3 3 +
      ((v.1 : ℝ) * (u.2 : ℝ) + (v.2 : ℝ) * (u.1 : ℝ)) * G_raw S hm l s 3 4 +
      (v.2 : ℝ) * (u.2 : ℝ) * G_raw S hm l s 4 4
    let ft11 : ℝ → ℝ → ℝ := fun l s =>
      (u.1 : ℝ) ^ 2 * G_raw S hm l s 3 3 + 2 * (u.1 : ℝ) * (u.2 : ℝ) * G_raw S hm l s 3 4 +
      (u.2 : ℝ) ^ 2 * G_raw S hm l s 4 4
    let φ₀₀ := hadamardDivSnd s₀ (hadamardDivSnd s₀ ft00)
    let φ₀₁ := hadamardDivSnd s₀ (hadamardDivSnd s₀ ft01)
    let D_red : ℝ → ℝ → ℝ := fun l s => φ₀₀ l s * ft11 l s - (s - s₀) ^ 2 * φ₀₁ l s ^ 2
    let K : Set ℝ := if s₀ = 0 then Icc (-hm.shrinkEps.ε) (3 * hm.L_H / 4)
      else Icc (hm.L_H / 4) (hm.L_H + hm.shrinkEps.ε)
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ l_dom ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => φ₀₀ p.1 p.2)
        (Ioo (-l_dom) l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε)) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => φ₀₁ p.1 p.2)
        (Ioo (-l_dom) l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε)) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => ft11 p.1 p.2)
        (Ioo (-l_dom) l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε)) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => D_red p.1 p.2)
        (Ioo (-l_dom) l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε)) ∧
      (∀ l ∈ Ioo (-l_dom) l_dom, ∀ s ∈ Ioo (-hm.ε) (hm.L_H + hm.ε),
        (s - s₀) ^ 2 * φ₀₀ l s = ft00 l s) ∧
      (∀ l ∈ Ioo (-l_dom) l_dom, ∀ s ∈ Ioo (-hm.ε) (hm.L_H + hm.ε),
        (s - s₀) ^ 2 * φ₀₁ l s = ft01 l s) ∧
      (∀ l ∈ Ioo (-l_dom) l_dom, ∀ s ∈ Ioo (-hm.ε) (hm.L_H + hm.ε),
        (s - s₀) ^ 2 * D_red l s = (f l s).det) ∧
      (∀ l ∈ Ioo (-δ) δ, ∀ s ∈ K, 0 < D_red l s) ∧
      (∀ l ∈ Ioo (-l_dom) l_dom, ∀ t, |t| < hm.ε →
        φ₀₀ l (s₀ - t) = φ₀₀ l (s₀ + t) ∧ φ₀₁ l (s₀ - t) = φ₀₁ l (s₀ + t) ∧
        ft11 l (s₀ - t) = ft11 l (s₀ + t) ∧ D_red l (s₀ - t) = D_red l (s₀ + t)) := by
  intro f ft00 ft01 ft11 φ₀₀ φ₀₁ D_red K
  let ε' : ℝ := hm.shrinkEps.ε
  have hε'_lt : ε' < hm.ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hm.ε_pos)
  have hε'_q : ε' ≤ hm.L_H / 4 := min_le_right _ _
  have hs₀_dom : s₀ ∈ Ioo (-hm.ε) (hm.L_H + hm.ε) := by
    rcases hs₀ with rfl | rfl
    · exact ⟨by linarith [hm.ε_pos], by linarith [hm.L_H_pos, hm.ε_pos]⟩
    · exact ⟨by linarith [hm.L_H_pos, hm.ε_pos], by linarith [hm.ε_pos]⟩
  have h0_dom : (0 : ℝ) ∈ Ioo (-l_dom) l_dom := ⟨by linarith, hl_dom_pos⟩
  have hεc : -hm.ε ≤ s₀ - hm.ε := by rcases hs₀ with rfl | rfl <;> linarith [hm.L_H_pos]
  have hεd : s₀ + hm.ε ≤ hm.L_H + hm.ε := by rcases hs₀ with rfl | rfl <;> linarith [hm.L_H_pos]
  have hdet_r : (v.1 : ℝ) * (u.2 : ℝ) - (v.2 : ℝ) * (u.1 : ℝ) = 1 := by exact_mod_cast hunim
  have hv_all : ∀ l ∈ Ioo (-l_dom) l_dom,
      (v.1 : ℝ) • S.Φ₁ (collarSec S hm l s₀) + (v.2 : ℝ) • S.Φ₂ (collarSec S hm l s₀) = 0 := by
    intro l hl
    have hvH : (v.1 : ℝ) • ΦH₁ S (hm.γ s₀) + (v.2 : ℝ) • ΦH₂ S (hm.γ s₀) = 0 := by
      apply mfderiv_horizonEmb_inj S (hm.γ s₀)
      rw [map_add, map_smul, map_smul, mfderiv_horizonEmb_ΦH₁, mfderiv_horizonEmb_ΦH₂, map_zero]
      exact hv_van
    have hfix : ∀ θ : ℝ, S.axialFlow ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) (collarSec S hm l s₀) =
        collarSec S hm l s₀ := fun θ => by
      unfold collarSec
      rw [psiGN_axial_equiv S hl_dom 0 ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) hl (hm.γ s₀),
        axialH_fix_of_lincomb_zero S hvH θ]
    have hconst : (fun θ : ℝ => S.axialFlow ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) (collarSec S hm l s₀)) =
        fun _ => collarSec S hm l s₀ := funext hfix
    have hgen := mfderiv_axialFlow_lincomb S (v.1 : ℝ) (v.2 : ℝ) (collarSec S hm l s₀)
    rw [hconst, mfderiv_const] at hgen
    exact hgen.symm
  have hG_par : ∀ (i j : Slot5) (l : ℝ), l ∈ Ioo (-l_dom) l_dom → ∀ t, |t| < hm.ε →
      G_raw S hm l (s₀ - t) i j =
        (if i = 2 then (-1 : ℝ) else 1) * (if j = 2 then (-1 : ℝ) else 1) * G_raw S hm l (s₀ + t) i j := by
    intro i j l hl t ht
    have hp := G_raw_pole_parities S hm hl_dom hl ht i j
    rcases hs₀ with rfl | rfl
    · simpa using hp.1
    · have h := hp.2
      have hsq : ((if i = 2 then (-1 : ℝ) else 1) * (if j = 2 then (-1 : ℝ) else 1)) ^ 2 = 1 := by
        split_ifs <;> norm_num
      calc G_raw S hm l (hm.L_H - t) i j
          = ((if i = 2 then (-1 : ℝ) else 1) * (if j = 2 then (-1 : ℝ) else 1)) ^ 2 *
              G_raw S hm l (hm.L_H - t) i j := by rw [hsq, one_mul]
        _ = (if i = 2 then (-1 : ℝ) else 1) * (if j = 2 then (-1 : ℝ) else 1) *
              G_raw S hm l (hm.L_H + t) i j := by rw [h]; ring
  have hG33 := G_raw_smooth S hm hl_dom 3 3
  have hG34 := G_raw_smooth S hm hl_dom 3 4
  have hG44 := G_raw_smooth S hm hl_dom 4 4
  have hft00_sm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => ft00 p.1 p.2)
      (Ioo (-l_dom) l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε)) :=
    ((contDiffOn_const.mul hG33).add (contDiffOn_const.mul hG34)).add (contDiffOn_const.mul hG44)
  have hft01_sm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => ft01 p.1 p.2)
      (Ioo (-l_dom) l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε)) :=
    ((contDiffOn_const.mul hG33).add (contDiffOn_const.mul hG34)).add (contDiffOn_const.mul hG44)
  have hft11_sm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => ft11 p.1 p.2)
      (Ioo (-l_dom) l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε)) :=
    ((contDiffOn_const.mul hG33).add (contDiffOn_const.mul hG34)).add (contDiffOn_const.mul hG44)
  have hv_pair_zero : ∀ (k : Slot5) {l : ℝ}, l ∈ Ioo (-l_dom) l_dom →
      (v.1 : ℝ) * G_raw S hm l s₀ k 3 + (v.2 : ℝ) * G_raw S hm l s₀ k 4 = 0 := by
    intro k l hl
    have hbv := gaussianNullMap_basis_vectors S hm hl_dom hl hs₀_dom
    have h := congrArg (S.g.form (collarSec S hm l s₀)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S (collarSec S hm)) ![0, l, s₀, 0, 0] (Pi.single k 1)))
      (hv_all l hl)
    simp only [map_add, map_smul, map_zero, smul_eq_mul] at h
    simpa only [G_raw, hbv.2.2.2.1, hbv.2.2.2.2] using h
  have hft00_0 : ∀ l ∈ Ioo (-l_dom) l_dom, ft00 l s₀ = 0 := fun l hl => by
    have h3 := hv_pair_zero 3 hl
    have h4 := hv_pair_zero 4 hl
    have hsym : G_raw S hm l s₀ 4 3 = G_raw S hm l s₀ 3 4 := G_raw_symm S hm l s₀ 4 3
    dsimp only [ft00]; linear_combination (v.1 : ℝ) * h3 + (v.2 : ℝ) * h4 - (v.2 : ℝ) * (v.1 : ℝ) * hsym
  have hft01_0 : ∀ l ∈ Ioo (-l_dom) l_dom, ft01 l s₀ = 0 := fun l hl => by
    have h3 := hv_pair_zero 3 hl
    have h4 := hv_pair_zero 4 hl
    have hsym : G_raw S hm l s₀ 4 3 = G_raw S hm l s₀ 3 4 := G_raw_symm S hm l s₀ 4 3
    dsimp only [ft01]; linear_combination (u.1 : ℝ) * h3 + (u.2 : ℝ) * h4 - (u.2 : ℝ) * (v.1 : ℝ) * hsym
  have hft_even : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ t, |t| < hm.ε →
      ft00 l (s₀ - t) = ft00 l (s₀ + t) ∧ ft01 l (s₀ - t) = ft01 l (s₀ + t) ∧
      ft11 l (s₀ - t) = ft11 l (s₀ + t) := fun l hl t ht => by
    have h33 : G_raw S hm l (s₀ - t) 3 3 = G_raw S hm l (s₀ + t) 3 3 := by simpa using hG_par 3 3 l hl t ht
    have h34 : G_raw S hm l (s₀ - t) 3 4 = G_raw S hm l (s₀ + t) 3 4 := by simpa using hG_par 3 4 l hl t ht
    have h44 : G_raw S hm l (s₀ - t) 4 4 = G_raw S hm l (s₀ + t) 4 4 := by simpa using hG_par 4 4 l hl t ht
    exact ⟨by simp only [ft00, h33, h34, h44], by simp only [ft01, h33, h34, h44], by simp only [ft11, h33, h34, h44]⟩
  obtain ⟨hφ00_sm, hφ00_mul, hφ00_even⟩ := double_hadamardDivSnd_even hs₀_dom hm.ε_pos hεc hεd
    hft00_sm hft00_0 (fun l hl t ht => (hft_even l hl t ht).1)
  obtain ⟨hφ01_sm, hφ01_mul, hφ01_even⟩ := double_hadamardDivSnd_even hs₀_dom hm.ε_pos hεc hεd
    hft01_sm hft01_0 (fun l hl t ht => (hft_even l hl t ht).2.1)
  have hD_sm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => D_red p.1 p.2)
      (Ioo (-l_dom) l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε)) :=
    (hφ00_sm.mul hft11_sm).sub ((((contDiffOn_snd.sub contDiffOn_const).pow 2)).mul (hφ01_sm.pow 2))
  have hD_det : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ s ∈ Ioo (-hm.ε) (hm.L_H + hm.ε),
      (s - s₀) ^ 2 * D_red l s = (f l s).det := by
    intro l hl s hs
    have hm00 := hφ00_mul l hl s hs
    have hm01 := hφ01_mul l hl s hs
    have hsym : G_raw S hm l s 4 3 = G_raw S hm l s 3 4 := G_raw_symm S hm l s 4 3
    rw [Matrix.det_fin_two]
    simp only [f, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hsym]
    have hdet_alg : ft00 l s * ft11 l s - ft01 l s ^ 2 =
        ((v.1 : ℝ) * (u.2 : ℝ) - (v.2 : ℝ) * (u.1 : ℝ)) ^ 2 *
          (G_raw S hm l s 3 3 * G_raw S hm l s 4 4 - G_raw S hm l s 3 4 * G_raw S hm l s 3 4) := by
      dsimp only [ft00, ft01, ft11]; ring
    rw [hdet_r, one_pow, one_mul] at hdet_alg
    calc (s - s₀) ^ 2 * D_red l s
        = ((s - s₀) ^ 2 * φ₀₀ l s) * ft11 l s - ((s - s₀) ^ 2 * φ₀₁ l s) ^ 2 := by dsimp only [D_red]; ring
      _ = ft00 l s * ft11 l s - ft01 l s ^ 2 := by rw [hm00, hm01]
      _ = G_raw S hm l s 3 3 * G_raw S hm l s 4 4 - G_raw S hm l s 3 4 * G_raw S hm l s 3 4 := hdet_alg
  have hD_even : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ t, |t| < hm.ε → D_red l (s₀ - t) = D_red l (s₀ + t) := by
    intro l hl t ht
    dsimp only [D_red, φ₀₀, φ₀₁]
    rw [hφ00_even l hl t ht, (hft_even l hl t ht).2.2, hφ01_even l hl t ht]
    ring
  have hdet_open_pos : ∀ s ∈ Ioo 0 hm.L_H, 0 < (f 0 s).det := by
    intro s hs
    have hs_dom : s ∈ Ioo (-hm.ε) (hm.L_H + hm.ε) := ⟨by linarith [hs.1, hm.ε_pos], by linarith [hs.2, hm.ε_pos]⟩
    have hbv := gaussianNullMap_basis_vectors S hm hl_dom h0_dom hs_dom
    have hcol0 : collarSec S hm 0 s = S.horizonEmb (hm.γ s) := collarSec_horizon S hm s
    have hreg : ∀ c : Fin 2 → ℝ, c 0 • ΦH₁ S (hm.γ s) + c 1 • ΦH₂ S (hm.γ s) = 0 → c = 0 := fun c hc =>
      hm.s_open_regular (hm.γ s) (by rw [hm.s_γ s (Ioo_subset_Icc_self hs)]; exact hs) c (by
        have h := congrArg (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb (hm.γ s)) hc
        rwa [map_add, map_smul, map_smul, map_zero, mfderiv_horizonEmb_ΦH₁, mfderiv_horizonEmb_ΦH₂] at h)
    have hpos_form : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
        0 < a ^ 2 * G_raw S hm 0 s 3 3 + 2 * a * b * G_raw S hm 0 s 3 4 + b ^ 2 * G_raw S hm 0 s 4 4 := by
      intro a b hab
      have hne : a • ΦH₁ S (hm.γ s) + b • ΦH₂ S (hm.γ s) ≠ 0 := by
        intro h0
        have hc := hreg ![a, b] h0
        rcases hab with ha | hb
        · exact ha (by simpa using congrFun hc 0)
        · exact hb (by simpa using congrFun hc 1)
      have hgp := gH_pos S (hm.γ s) hne
      have hvec : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb (hm.γ s)
          (a • ΦH₁ S (hm.γ s) + b • ΦH₂ S (hm.γ s)) =
          a • S.Φ₁ (S.horizonEmb (hm.γ s)) + b • S.Φ₂ (S.horizonEmb (hm.γ s)) := by
        rw [map_add, map_smul, map_smul, mfderiv_horizonEmb_ΦH₁, mfderiv_horizonEmb_ΦH₂]
      have hgp' : 0 < S.g.form (S.horizonEmb (hm.γ s))
          (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb (hm.γ s)
            (a • ΦH₁ S (hm.γ s) + b • ΦH₂ S (hm.γ s)))
          (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb (hm.γ s)
            (a • ΦH₁ S (hm.γ s) + b • ΦH₂ S (hm.γ s))) := hgp
      rw [hvec] at hgp'
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul] at hgp'
      rw [S.g.symmetric (S.horizonEmb (hm.γ s)) (S.Φ₂ _) (S.Φ₁ _)] at hgp'
      have h33 : G_raw S hm 0 s 3 3 = S.g.form (S.horizonEmb (hm.γ s)) (S.Φ₁ _) (S.Φ₁ _) := by
        simp only [G_raw, hbv.2.2.2.1]; rw [hcol0]
      have h34 : G_raw S hm 0 s 3 4 = S.g.form (S.horizonEmb (hm.γ s)) (S.Φ₁ _) (S.Φ₂ _) := by
        simp only [G_raw, hbv.2.2.2.1, hbv.2.2.2.2]; rw [hcol0]
      have h44 : G_raw S hm 0 s 4 4 = S.g.form (S.horizonEmb (hm.γ s)) (S.Φ₂ _) (S.Φ₂ _) := by
        simp only [G_raw, hbv.2.2.2.2]; rw [hcol0]
      rw [h33, h34, h44]; linarith
    have ha_pos : 0 < G_raw S hm 0 s 3 3 := by simpa using hpos_form 1 0 (Or.inl one_ne_zero)
    have hq := hpos_form (-G_raw S hm 0 s 3 4) (G_raw S hm 0 s 3 3) (Or.inr ha_pos.ne')
    have hsym : G_raw S hm 0 s 4 3 = G_raw S hm 0 s 3 4 := G_raw_symm S hm 0 s 4 3
    rw [Matrix.det_fin_two]
    simp only [f, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hsym]
    have hfac : G_raw S hm 0 s 3 3 *
        (G_raw S hm 0 s 3 3 * G_raw S hm 0 s 4 4 - G_raw S hm 0 s 3 4 * G_raw S hm 0 s 3 4) =
        (-G_raw S hm 0 s 3 4) ^ 2 * G_raw S hm 0 s 3 3 +
        2 * (-G_raw S hm 0 s 3 4) * G_raw S hm 0 s 3 3 * G_raw S hm 0 s 3 4 +
        G_raw S hm 0 s 3 3 ^ 2 * G_raw S hm 0 s 4 4 := by ring
    nlinarith
  have hD_0_s0 : 0 < D_red 0 s₀ := by
    have hφ1 : φ₀₀ 0 s₀ = 1 := pole_phi00_eq_one S hm hl_dom_pos hl_dom hs₀ v hv_prim hv_van
    have hf11_pos : 0 < ft11 0 s₀ := by
      have hvH : (v.1 : ℝ) • ΦH₁ S (hm.γ s₀) + (v.2 : ℝ) • ΦH₂ S (hm.γ s₀) = 0 := by
        apply mfderiv_horizonEmb_inj S (hm.γ s₀)
        rw [map_add, map_smul, map_smul, mfderiv_horizonEmb_ΦH₁, mfderiv_horizonEmb_ΦH₂, map_zero]
        exact hv_van
      have huH_ne : (u.1 : ℝ) • ΦH₁ S (hm.γ s₀) + (u.2 : ℝ) • ΦH₂ S (hm.γ s₀) ≠ 0 := by
        intro hu0
        have h1 : ΦH₁ S (hm.γ s₀) = 0 := by
          calc ΦH₁ S (hm.γ s₀) = ((v.1 : ℝ) * (u.2 : ℝ) - (v.2 : ℝ) * (u.1 : ℝ)) • ΦH₁ S (hm.γ s₀) := by
                rw [hdet_r, one_smul]
            _ = (u.2 : ℝ) • ((v.1 : ℝ) • ΦH₁ S (hm.γ s₀) + (v.2 : ℝ) • ΦH₂ S (hm.γ s₀)) -
                (v.2 : ℝ) • ((u.1 : ℝ) • ΦH₁ S (hm.γ s₀) + (u.2 : ℝ) • ΦH₂ S (hm.γ s₀)) := by module
            _ = 0 := by rw [hvH, hu0, smul_zero, smul_zero, sub_self]
        have h2 : ΦH₂ S (hm.γ s₀) = 0 := by
          calc ΦH₂ S (hm.γ s₀) = ((v.1 : ℝ) * (u.2 : ℝ) - (v.2 : ℝ) * (u.1 : ℝ)) • ΦH₂ S (hm.γ s₀) := by
                rw [hdet_r, one_smul]
            _ = (v.1 : ℝ) • ((u.1 : ℝ) • ΦH₁ S (hm.γ s₀) + (u.2 : ℝ) • ΦH₂ S (hm.γ s₀)) -
                (u.1 : ℝ) • ((v.1 : ℝ) • ΦH₁ S (hm.γ s₀) + (v.2 : ℝ) • ΦH₂ S (hm.γ s₀)) := by module
            _ = 0 := by rw [hvH, hu0, smul_zero, smul_zero, sub_self]
        rcases horizon_ΦH_not_both_zero S (hm.γ s₀) with h | h <;> contradiction
      have hgp := gH_pos S (hm.γ s₀) huH_ne
      have hbv := gaussianNullMap_basis_vectors S hm hl_dom h0_dom hs₀_dom
      have hcol0 : collarSec S hm 0 s₀ = S.horizonEmb (hm.γ s₀) := collarSec_horizon S hm s₀
      have hvec : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb (hm.γ s₀)
          ((u.1 : ℝ) • ΦH₁ S (hm.γ s₀) + (u.2 : ℝ) • ΦH₂ S (hm.γ s₀)) =
          (u.1 : ℝ) • S.Φ₁ (S.horizonEmb (hm.γ s₀)) + (u.2 : ℝ) • S.Φ₂ (S.horizonEmb (hm.γ s₀)) := by
        rw [map_add, map_smul, map_smul, mfderiv_horizonEmb_ΦH₁, mfderiv_horizonEmb_ΦH₂]
      have hgp' : 0 < S.g.form (S.horizonEmb (hm.γ s₀))
          (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb (hm.γ s₀)
            ((u.1 : ℝ) • ΦH₁ S (hm.γ s₀) + (u.2 : ℝ) • ΦH₂ S (hm.γ s₀)))
          (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb (hm.γ s₀)
            ((u.1 : ℝ) • ΦH₁ S (hm.γ s₀) + (u.2 : ℝ) • ΦH₂ S (hm.γ s₀))) := hgp
      rw [hvec] at hgp'
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul] at hgp'
      rw [S.g.symmetric (S.horizonEmb (hm.γ s₀)) (S.Φ₂ _) (S.Φ₁ _)] at hgp'
      have h33 : G_raw S hm 0 s₀ 3 3 = S.g.form (S.horizonEmb (hm.γ s₀)) (S.Φ₁ _) (S.Φ₁ _) := by
        simp only [G_raw, hbv.2.2.2.1]; rw [hcol0]
      have h34 : G_raw S hm 0 s₀ 3 4 = S.g.form (S.horizonEmb (hm.γ s₀)) (S.Φ₁ _) (S.Φ₂ _) := by
        simp only [G_raw, hbv.2.2.2.1, hbv.2.2.2.2]; rw [hcol0]
      have h44 : G_raw S hm 0 s₀ 4 4 = S.g.form (S.horizonEmb (hm.γ s₀)) (S.Φ₂ _) (S.Φ₂ _) := by
        simp only [G_raw, hbv.2.2.2.2]; rw [hcol0]
      dsimp only [ft11]; rw [h33, h34, h44]; linarith
    dsimp only [D_red]; rw [hφ1, sub_self]; linarith
  have hK_sub : K ⊆ Ioo (-hm.ε) (hm.L_H + hm.ε) := by
    intro s hs
    rcases hs₀ with rfl | rfl
    · simp only [↓reduceIte, K] at hs
      exact ⟨by linarith [hs.1, hε'_lt], by linarith [hs.2, hm.L_H_pos, hm.ε_pos]⟩
    · simp only [hm.L_H_pos.ne', ↓reduceIte, K] at hs
      exact ⟨by linarith [hs.1, hm.L_H_pos, hm.ε_pos], by linarith [hs.2, hε'_lt]⟩
  have hD_pos_0 : ∀ s ∈ K, 0 < D_red 0 s := by
    intro s hs
    by_cases hse : s = s₀
    · rw [hse]; exact hD_0_s0
    · have hpos_open : ∀ u ∈ Ioo 0 hm.L_H, 0 < D_red 0 u := fun u hu => by
        have hsq_pos : 0 < (u - s₀) ^ 2 := sq_pos_of_ne_zero (by rcases hs₀ with rfl | rfl <;> linarith [hu.1, hu.2])
        have hmul := hD_det 0 h0_dom u ⟨by linarith [hu.1, hm.ε_pos], by linarith [hu.2, hm.ε_pos]⟩
        nlinarith [hdet_open_pos u hu]
      rcases hs₀ with rfl | rfl
      · simp only [↓reduceIte, K] at hs
        by_cases hsp : 0 < s
        · exact hpos_open s ⟨hsp, by linarith [hs.2, hm.L_H_pos]⟩
        · have hneg : s < 0 := lt_of_le_of_ne (not_lt.mp hsp) hse
          have habs : |-s| < hm.ε := by rw [abs_neg, abs_of_neg hneg]; linarith [hs.1, hε'_lt]
          have hev := hD_even 0 h0_dom (-s) habs
          simp only [zero_sub, neg_neg, zero_add] at hev
          rw [hev]
          exact hpos_open (-s) ⟨by linarith, by linarith [hs.1, hε'_q, hm.L_H_pos]⟩
      · simp only [hm.L_H_pos.ne', ↓reduceIte, K] at hs
        by_cases hlt : s < hm.L_H
        · exact hpos_open s ⟨by linarith [hs.1, hm.L_H_pos], hlt⟩
        · have hgt : hm.L_H < s := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hse)
          have habs : |s - hm.L_H| < hm.ε := by rw [abs_of_pos (by linarith)]; linarith [hs.2, hε'_lt]
          have hev := hD_even 0 h0_dom (s - hm.L_H) habs
          have ha : hm.L_H + (s - hm.L_H) = s := by ring
          have hb : hm.L_H - (s - hm.L_H) = 2 * hm.L_H - s := by ring
          rw [ha, hb] at hev
          rw [← hev]
          exact hpos_open (2 * hm.L_H - s) ⟨by linarith [hs.2, hε'_q, hm.L_H_pos], by linarith⟩
  have hK_cpt : IsCompact K := by
    dsimp only [K]; split_ifs <;> exact isCompact_Icc
  let Ω_pos : Set (ℝ × ℝ) := {p ∈ Ioo (-l_dom) l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε) | 0 < D_red p.1 p.2}
  have hΩ_open : IsOpen Ω_pos :=
    hD_sm.continuousOn.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_Ioo) isOpen_Ioi
  have h0K_sub : ({(0 : ℝ)} ×ˢ K) ⊆ Ω_pos := by
    rintro ⟨l, s⟩ ⟨rfl, hs⟩
    exact ⟨⟨h0_dom, hK_sub hs⟩, hD_pos_0 s hs⟩
  obtain ⟨W, V, hW_open, _, h0W, hKV, hWV_sub⟩ :=
    generalized_tube_lemma isCompact_singleton hK_cpt hΩ_open h0K_sub
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hW_open 0 (h0W rfl)
  let δ : ℝ := min r l_dom
  have hδ_pos : 0 < δ := lt_min hr_pos hl_dom_pos
  have hδ_le : δ ≤ l_dom := min_le_right _ _
  have hD_pos : ∀ l ∈ Ioo (-δ) δ, ∀ s ∈ K, 0 < D_red l s := by
    intro l hl s hs
    have hl_ball : l ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hl.1, min_le_left r l_dom], by linarith [hl.2, min_le_left r l_dom]⟩
    exact (hWV_sub (show (l, s) ∈ W ×ˢ V from ⟨hr_sub hl_ball, hKV hs⟩)).2
  exact ⟨δ, hδ_pos, hδ_le, hφ00_sm, hφ01_sm, hft11_sm, hD_sm, hφ00_mul, hφ01_mul, hD_det, hD_pos,
    fun l hl t ht => ⟨hφ00_even l hl t ht, hφ01_even l hl t ht, (hft_even l hl t ht).2.2, hD_even l hl t ht⟩⟩

private lemma vec2_0 {α : Type*} (a b : α) (h : 0 < 2) : ![a, b] ⟨0, h⟩ = a := rfl
private lemma vec2_1 {α : Type*} (a b : α) (h : 1 < 2) : ![a, b] ⟨1, h⟩ = b := rfl
private lemma vec2_ofNat_0 {α : Type*} (a b : α) : ![a, b] (0 : Fin 2) = a := rfl
private lemma vec2_ofNat_1 {α : Type*} (a b : α) : ![a, b] (1 : Fin 2) = b := rfl

/-- Helper for a single pole strip around `s₀ ∈ {0, hm.L_H}` with primitive kernel vector `v`:
extracts the reduced determinant `D_red` (strictly positive on `{0} ×ˢ K`), smooth reduced
Cramer solutions `(a_strip, C_strip)`, and exact parity / horizon / linear-system identities. -/
private theorem pole_strip_cramer (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hm : HorizonMeridianData S vL vR) {l_dom : ℝ} (hl_dom_pos : 0 < l_dom)
    (hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S))
    {s₀ : ℝ} (hs₀ : s₀ = 0 ∨ s₀ = hm.L_H) (v : ℤ × ℤ) (hv_prim : PrimitiveLatticeVec v)
    (hv_van : (v.1 : ℝ) • S.Φ₁ (S.horizonEmb (hm.γ s₀)) +
      (v.2 : ℝ) • S.Φ₂ (S.horizonEmb (hm.γ s₀)) = 0) :
    let f : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun l s =>
      !![G_raw S hm l s 3 3, G_raw S hm l s 3 4; G_raw S hm l s 4 3, G_raw S hm l s 4 4]
    let fa_raw : ℝ → ℝ → Fin 2 → ℝ := fun l s i =>
      hadamardDivFst (fun l' s' => G_raw S hm l' s' 0 (if i = 0 then 3 else 4)) l s
    let fC_raw : ℝ → ℝ → Fin 2 → ℝ := fun l s i =>
      G_raw S hm l s 2 (if i = 0 then 3 else 4)
    let K : Set ℝ := if s₀ = 0 then Icc (-hm.shrinkEps.ε) (3 * hm.L_H / 4)
      else Icc (hm.L_H / 4) (hm.L_H + hm.shrinkEps.ε)
    ∃ (D_red : ℝ → ℝ → ℝ) (a_s C_s : ℝ → ℝ → Fin 2 → ℝ) (δ : ℝ),
      0 < δ ∧ δ ≤ l_dom ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => D_red p.1 p.2)
        (Ioo (-l_dom) l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε)) ∧
      (∀ l ∈ Ioo (-l_dom) l_dom, ∀ s ∈ Ioo (-hm.ε) (hm.L_H + hm.ε),
        (s - s₀) ^ 2 * D_red l s = (f l s).det) ∧
      (∀ l ∈ Ioo (-δ) δ, ∀ s ∈ K, 0 < D_red l s) ∧
      (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => a_s p.1 p.2 i)
        (Ioo (-δ) δ ×ˢ interior K)) ∧
      (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => C_s p.1 p.2 i)
        (Ioo (-δ) δ ×ˢ interior K)) ∧
      (∀ l ∈ Ioo (-δ) δ, ∀ s ∈ K, f l s *ᵥ a_s l s = fa_raw l s) ∧
      (∀ l ∈ Ioo (-δ) δ, ∀ s ∈ K, f l s *ᵥ C_s l s = fC_raw l s) ∧
      (∀ s ∈ K, C_s 0 s = 0) ∧
      (∀ l ∈ Ioo (-δ) δ, ∀ t, |t| < hm.shrinkEps.ε →
        a_s l (s₀ - t) = a_s l (s₀ + t) ∧ C_s l (s₀ - t) = -C_s l (s₀ + t)) := by
  intro f fa_raw fC_raw K
  let ε' : ℝ := hm.shrinkEps.ε
  have hε'_lt : ε' < hm.ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hm.ε_pos)
  have hs₀_dom : s₀ ∈ Ioo (-hm.ε) (hm.L_H + hm.ε) := by
    rcases hs₀ with rfl | rfl
    · exact ⟨by linarith [hm.ε_pos], by linarith [hm.L_H_pos, hm.ε_pos]⟩
    · exact ⟨by linarith [hm.L_H_pos, hm.ε_pos], by linarith [hm.ε_pos]⟩
  have h0_dom : (0 : ℝ) ∈ Ioo (-l_dom) l_dom := ⟨by linarith, hl_dom_pos⟩
  have hεc : -hm.ε ≤ s₀ - hm.ε := by rcases hs₀ with rfl | rfl <;> linarith [hm.L_H_pos]
  have hεd : s₀ + hm.ε ≤ hm.L_H + hm.ε := by rcases hs₀ with rfl | rfl <;> linarith [hm.L_H_pos]
  obtain ⟨u, hunim⟩ := exists_bezout_complement v hv_prim
  have hdet_r : (v.1 : ℝ) * (u.2 : ℝ) - (v.2 : ℝ) * (u.1 : ℝ) = 1 := by exact_mod_cast hunim
  let ft00 : ℝ → ℝ → ℝ := fun l s =>
    (v.1 : ℝ) ^ 2 * G_raw S hm l s 3 3 + 2 * (v.1 : ℝ) * (v.2 : ℝ) * G_raw S hm l s 3 4 +
    (v.2 : ℝ) ^ 2 * G_raw S hm l s 4 4
  let ft01 : ℝ → ℝ → ℝ := fun l s =>
    (v.1 : ℝ) * (u.1 : ℝ) * G_raw S hm l s 3 3 +
    ((v.1 : ℝ) * (u.2 : ℝ) + (v.2 : ℝ) * (u.1 : ℝ)) * G_raw S hm l s 3 4 +
    (v.2 : ℝ) * (u.2 : ℝ) * G_raw S hm l s 4 4
  let ft11 : ℝ → ℝ → ℝ := fun l s =>
    (u.1 : ℝ) ^ 2 * G_raw S hm l s 3 3 + 2 * (u.1 : ℝ) * (u.2 : ℝ) * G_raw S hm l s 3 4 +
    (u.2 : ℝ) ^ 2 * G_raw S hm l s 4 4
  let φ₀₀ := hadamardDivSnd s₀ (hadamardDivSnd s₀ ft00)
  let φ₀₁ := hadamardDivSnd s₀ (hadamardDivSnd s₀ ft01)
  let D_red : ℝ → ℝ → ℝ := fun l s => φ₀₀ l s * ft11 l s - (s - s₀) ^ 2 * φ₀₁ l s ^ 2
  obtain ⟨δ, hδ_pos, hδ_le, hφ00_sm, hφ01_sm, hft11_sm, hD_sm, hφ00_mul, hφ01_mul, hD_det, hD_pos, hD_pars⟩ :=
    pole_strip_D_red S hm hl_dom_pos hl_dom hs₀ v u hv_prim hunim hv_van
  have hφ00_even : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ t, |t| < hm.ε → φ₀₀ l (s₀ - t) = φ₀₀ l (s₀ + t) :=
    fun l hl t ht => (hD_pars l hl t ht).1
  have hφ01_even : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ t, |t| < hm.ε → φ₀₁ l (s₀ - t) = φ₀₁ l (s₀ + t) :=
    fun l hl t ht => (hD_pars l hl t ht).2.1
  have hft11_even : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ t, |t| < hm.ε → ft11 l (s₀ - t) = ft11 l (s₀ + t) :=
    fun l hl t ht => (hD_pars l hl t ht).2.2.1
  have hD_even : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ t, |t| < hm.ε → D_red l (s₀ - t) = D_red l (s₀ + t) :=
    fun l hl t ht => (hD_pars l hl t ht).2.2.2
  have hK_sub : K ⊆ Ioo (-hm.ε) (hm.L_H + hm.ε) := by
    intro s hs
    rcases hs₀ with rfl | rfl
    · simp only [↓reduceIte, K] at hs
      exact ⟨by linarith [hs.1, hε'_lt], by linarith [hs.2, hm.L_H_pos, hm.ε_pos]⟩
    · simp only [hm.L_H_pos.ne', ↓reduceIte, K] at hs
      exact ⟨by linarith [hs.1, hm.L_H_pos, hm.ε_pos], by linarith [hs.2, hε'_lt]⟩
  have hv_all : ∀ l ∈ Ioo (-l_dom) l_dom,
      (v.1 : ℝ) • S.Φ₁ (collarSec S hm l s₀) + (v.2 : ℝ) • S.Φ₂ (collarSec S hm l s₀) = 0 := by
    intro l hl
    have hvH : (v.1 : ℝ) • ΦH₁ S (hm.γ s₀) + (v.2 : ℝ) • ΦH₂ S (hm.γ s₀) = 0 := by
      apply mfderiv_horizonEmb_inj S (hm.γ s₀)
      rw [map_add, map_smul, map_smul, mfderiv_horizonEmb_ΦH₁, mfderiv_horizonEmb_ΦH₂, map_zero]
      exact hv_van
    have hfix : ∀ θ : ℝ, S.axialFlow ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) (collarSec S hm l s₀) =
        collarSec S hm l s₀ := fun θ => by
      unfold collarSec
      rw [psiGN_axial_equiv S hl_dom 0 ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) hl (hm.γ s₀),
        axialH_fix_of_lincomb_zero S hvH θ]
    have hconst : (fun θ : ℝ => S.axialFlow ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) (collarSec S hm l s₀)) =
        fun _ => collarSec S hm l s₀ := funext hfix
    have hgen := mfderiv_axialFlow_lincomb S (v.1 : ℝ) (v.2 : ℝ) (collarSec S hm l s₀)
    rw [hconst, mfderiv_const] at hgen
    exact hgen.symm
  have hG_par : ∀ (i j : Slot5) (l : ℝ), l ∈ Ioo (-l_dom) l_dom → ∀ t, |t| < hm.ε →
      G_raw S hm l (s₀ - t) i j =
        (if i = 2 then (-1 : ℝ) else 1) * (if j = 2 then (-1 : ℝ) else 1) * G_raw S hm l (s₀ + t) i j := by
    intro i j l hl t ht
    have hp := G_raw_pole_parities S hm hl_dom hl ht i j
    rcases hs₀ with rfl | rfl
    · simpa using hp.1
    · have h := hp.2
      have hsq : ((if i = 2 then (-1 : ℝ) else 1) * (if j = 2 then (-1 : ℝ) else 1)) ^ 2 = 1 := by
        split_ifs <;> norm_num
      calc G_raw S hm l (hm.L_H - t) i j
          = ((if i = 2 then (-1 : ℝ) else 1) * (if j = 2 then (-1 : ℝ) else 1)) ^ 2 *
              G_raw S hm l (hm.L_H - t) i j := by rw [hsq, one_mul]
        _ = (if i = 2 then (-1 : ℝ) else 1) * (if j = 2 then (-1 : ℝ) else 1) *
              G_raw S hm l (hm.L_H + t) i j := by rw [h]; ring
  have hv_pair_zero : ∀ (k : Slot5) {l : ℝ}, l ∈ Ioo (-l_dom) l_dom →
      (v.1 : ℝ) * G_raw S hm l s₀ k 3 + (v.2 : ℝ) * G_raw S hm l s₀ k 4 = 0 := by
    intro k l hl
    have hbv := gaussianNullMap_basis_vectors S hm hl_dom hl hs₀_dom
    have h := congrArg (S.g.form (collarSec S hm l s₀)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S (collarSec S hm)) ![0, l, s₀, 0, 0] (Pi.single k 1)))
      (hv_all l hl)
    simp only [map_add, map_smul, map_zero, smul_eq_mul] at h
    simpa only [G_raw, hbv.2.2.2.1, hbv.2.2.2.2] using h
  -- Build smooth reduced Cramer solutions for `fa_raw` and `fC_raw`!
  have hfa_sm : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => fa_raw p.1 p.2 i)
      (Ioo (-l_dom) l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε)) := fun i =>
    hadamardDivFst_smooth (by linarith) hl_dom_pos (G_raw_smooth S hm hl_dom 0 (if i = 0 then 3 else 4))
  have hfC_sm : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => fC_raw p.1 p.2 i)
      (Ioo (-l_dom) l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε)) := fun i =>
    G_raw_smooth S hm hl_dom 2 (if i = 0 then 3 else 4)
  -- `rA0` (even, vanishes at `s₀`) and `rA1` (even)
  let rA0 : ℝ → ℝ → ℝ := fun l s => (v.1 : ℝ) * fa_raw l s 0 + (v.2 : ℝ) * fa_raw l s 1
  let rA1 : ℝ → ℝ → ℝ := fun l s => (u.1 : ℝ) * fa_raw l s 0 + (u.2 : ℝ) * fa_raw l s 1
  have hrA0_sm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => rA0 p.1 p.2)
      (Ioo (-l_dom) l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε)) :=
    (contDiffOn_const.mul (hfa_sm 0)).add (contDiffOn_const.mul (hfa_sm 1))
  have hrA1_sm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => rA1 p.1 p.2)
      (Ioo (-l_dom) l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε)) :=
    (contDiffOn_const.mul (hfa_sm 0)).add (contDiffOn_const.mul (hfa_sm 1))
  have hrA0_0 : ∀ l ∈ Ioo (-l_dom) l_dom, rA0 l s₀ = 0 := by
    have hne : ∀ l ∈ Ioo (-l_dom) l_dom, l ≠ 0 → rA0 l s₀ = 0 := by
      intro l hl hl0
      have hh := G_raw_horizon_and_degenerate S hm hl_dom_pos hl_dom hs₀_dom
      have h3 := hadamardDivFst_mul (g := fun l' s' => G_raw S hm l' s' 0 3) (by linarith) hl_dom_pos
        (G_raw_smooth S hm hl_dom 0 3) hl hs₀_dom hh.2.2.1
      have h4 := hadamardDivFst_mul (g := fun l' s' => G_raw S hm l' s' 0 4) (by linarith) hl_dom_pos
        (G_raw_smooth S hm hl_dom 0 4) hl hs₀_dom hh.2.2.2.1
      have hmul : l * rA0 l s₀ = 0 := by
        dsimp only [rA0, fa_raw]
        simp only [↓reduceIte, Fin.isValue, one_ne_zero]
        have h0 := hv_pair_zero 0 hl
        linear_combination (v.1 : ℝ) * h3 + (v.2 : ℝ) * h4 + h0
      exact (mul_eq_zero.mp hmul).resolve_left hl0
    intro l hl
    by_cases hl0 : l = 0
    · subst hl0
      have hcont : ContinuousAt (fun τ : ℝ => rA0 τ s₀) 0 :=
        ((hrA0_sm.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨h0_dom, hs₀_dom⟩)).continuousAt).comp
          (f := fun τ : ℝ => (τ, s₀)) (continuousAt_id.prodMk continuousAt_const)
      have htend : Filter.Tendsto (fun τ : ℝ => rA0 τ s₀) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds h0_dom), self_mem_nhdsWithin] with τ hτ hτ0
        exact (hne τ hτ hτ0).symm
      exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) htend
    · exact hne l hl hl0
  have hfa_even : ∀ (i : Fin 2) (l : ℝ), l ∈ Ioo (-l_dom) l_dom → ∀ t, |t| < hm.ε →
      fa_raw l (s₀ - t) i = fa_raw l (s₀ + t) i := by
    intro i l hl t ht
    have hm1 : s₀ - t ∈ Ioo (-hm.ε) (hm.L_H + hm.ε) := by
      rw [abs_lt] at ht; rcases hs₀ with rfl | rfl <;> exact ⟨by linarith [hm.L_H_pos], by linarith [hm.L_H_pos]⟩
    have hm2 : s₀ + t ∈ Ioo (-hm.ε) (hm.L_H + hm.ε) := by
      rw [abs_lt] at ht; rcases hs₀ with rfl | rfl <;> exact ⟨by linarith [hm.L_H_pos], by linarith [hm.L_H_pos]⟩
    fin_cases i
    · simpa [fa_raw] using hadamardDivFst_parity_snd (g := fun l' s' => G_raw S hm l' s' 0 3)
        (by linarith) hl_dom_pos (σ := 1) hm1 hm2 (G_raw_smooth S hm hl_dom 0 3)
        (fun τ hτ => by simpa using hG_par 0 3 τ hτ t ht) hl
    · simpa [fa_raw] using hadamardDivFst_parity_snd (g := fun l' s' => G_raw S hm l' s' 0 4)
        (by linarith) hl_dom_pos (σ := 1) hm1 hm2 (G_raw_smooth S hm hl_dom 0 4)
        (fun τ hτ => by simpa using hG_par 0 4 τ hτ t ht) hl
  obtain ⟨hrA0_red_sm, hrA0_red_mul, hrA0_red_even⟩ := double_hadamardDivSnd_even hs₀_dom hm.ε_pos hεc hεd
    hrA0_sm hrA0_0 (fun l hl t ht => by simp only [rA0, hfa_even 0 l hl t ht, hfa_even 1 l hl t ht])
  let rA0_red := hadamardDivSnd s₀ (hadamardDivSnd s₀ rA0)
  -- `rC0` (odd, `∂_s rC0(l, s₀) = 0`) and `rC1` (odd)
  let rC0 : ℝ → ℝ → ℝ := fun l s => (v.1 : ℝ) * fC_raw l s 0 + (v.2 : ℝ) * fC_raw l s 1
  let rC1 : ℝ → ℝ → ℝ := fun l s => (u.1 : ℝ) * fC_raw l s 0 + (u.2 : ℝ) * fC_raw l s 1
  have hrC0_sm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => rC0 p.1 p.2)
      (Ioo (-l_dom) l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε)) :=
    (contDiffOn_const.mul (hfC_sm 0)).add (contDiffOn_const.mul (hfC_sm 1))
  have hrC1_sm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => rC1 p.1 p.2)
      (Ioo (-l_dom) l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε)) :=
    (contDiffOn_const.mul (hfC_sm 0)).add (contDiffOn_const.mul (hfC_sm 1))
  have hfC_odd : ∀ (i : Fin 2) (l : ℝ), l ∈ Ioo (-l_dom) l_dom → ∀ t, |t| < hm.ε →
      fC_raw l (s₀ - t) i = -fC_raw l (s₀ + t) i := fun i l hl t ht => by
    have hp := hG_par 2 (if i = 0 then 3 else 4) l hl t ht
    fin_cases i <;> simpa [fC_raw] using hp
  obtain ⟨hrC0_red_sm, hrC0_red_mul, hrC0_red_odd⟩ := double_hadamardDivSnd_odd hs₀_dom hm.ε_pos hεc hεd
    hrC0_sm (fun l hl t ht => by simp only [rC0, hfC_odd 0 l hl t ht, hfC_odd 1 l hl t ht]; ring)
    (fun l hl => by
      simpa only [rC0, fC_raw, ↓reduceIte, Fin.isValue, one_ne_zero] using
        pole_fC_deriv_zero S hm hl_dom hl hs₀_dom v (hv_all l hl))
  let rC0_red := hadamardDivSnd s₀ (hadamardDivSnd s₀ rC0)
  -- Horizon vanishing of `rC0_red` and `rC1` at `l = 0`!
  have hrC_hor : ∀ s ∈ Ioo (-hm.ε) (hm.L_H + hm.ε), rC0_red 0 s = 0 ∧ rC1 0 s = 0 := by
    have h0_all : ∀ u ∈ Ioo (-hm.ε) (hm.L_H + hm.ε), rC0 0 u = 0 ∧ rC1 0 u = 0 := fun u hu => by
      have hh := G_raw_horizon_and_degenerate S hm hl_dom_pos hl_dom hu
      exact ⟨by simp [rC0, fC_raw, hh.2.2.2.2.2.1, hh.2.2.2.2.2.2.1],
        by simp [rC1, fC_raw, hh.2.2.2.2.2.1, hh.2.2.2.2.2.2.1]⟩
    have h1_0 : ∀ u ∈ Ioo (-hm.ε) (hm.L_H + hm.ε), hadamardDivSnd s₀ rC0 0 u = 0 := fun u hu => by
      by_cases heq : u = s₀
      · rw [heq]
        have hev : (fun w => rC0 0 w) =ᶠ[𝓝 s₀] fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_Ioo.mem_nhds hs₀_dom] with w hw; exact (h0_all w hw).1
        exact hadamardDivSnd_eq_deriv hs₀_dom hrC0_sm h0_dom
          ((hasDerivAt_const s₀ (0 : ℝ)).congr_of_eventuallyEq hev)
      · have hm := hadamardDivSnd_mul hs₀_dom hrC0_sm h0_dom hu (h0_all s₀ hs₀_dom).1
        rw [(h0_all u hu).1] at hm
        exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr heq)
    have h2_0 : ∀ u ∈ Ioo (-hm.ε) (hm.L_H + hm.ε), rC0_red 0 u = 0 := fun u hu => by
      by_cases heq : u = s₀
      · rw [heq]
        have hev : (fun w => hadamardDivSnd s₀ rC0 0 w) =ᶠ[𝓝 s₀] fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_Ioo.mem_nhds hs₀_dom] with w hw; exact h1_0 w hw
        exact hadamardDivSnd_eq_deriv hs₀_dom (hadamardDivSnd_smooth hs₀_dom hrC0_sm) h0_dom
          ((hasDerivAt_const s₀ (0 : ℝ)).congr_of_eventuallyEq hev)
      · have hm := hrC0_red_mul 0 h0_dom u hu
        rw [(h0_all u hu).1] at hm
        exact (mul_eq_zero.mp hm).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr heq))
    exact fun s hs => ⟨h2_0 s hs, (h0_all s hs).2⟩
  -- Reduced Cramer formulas for `a_s` and `C_s`
  let ã0 : ℝ → ℝ → ℝ := fun l s => (ft11 l s * rA0_red l s - φ₀₁ l s * rA1 l s) / D_red l s
  let ã1 : ℝ → ℝ → ℝ := fun l s => (φ₀₀ l s * rA1 l s - (s - s₀) ^ 2 * φ₀₁ l s * rA0_red l s) / D_red l s
  let a_s : ℝ → ℝ → Fin 2 → ℝ := fun l s => ![(v.1 : ℝ) * ã0 l s + (u.1 : ℝ) * ã1 l s,
    (v.2 : ℝ) * ã0 l s + (u.2 : ℝ) * ã1 l s]
  let Ct0 : ℝ → ℝ → ℝ := fun l s => (ft11 l s * rC0_red l s - φ₀₁ l s * rC1 l s) / D_red l s
  let Ct1 : ℝ → ℝ → ℝ := fun l s => (φ₀₀ l s * rC1 l s - (s - s₀) ^ 2 * φ₀₁ l s * rC0_red l s) / D_red l s
  let C_s : ℝ → ℝ → Fin 2 → ℝ := fun l s => ![(v.1 : ℝ) * Ct0 l s + (u.1 : ℝ) * Ct1 l s,
    (v.2 : ℝ) * Ct0 l s + (u.2 : ℝ) * Ct1 l s]
  -- Smoothness on `(-δ, δ) × interior K`
  have hsub_dom : (Ioo (-δ) δ ×ˢ interior K) ⊆ (Ioo (-l_dom) l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε)) :=
    fun p hp => ⟨⟨by linarith [hp.1.1, hδ_le], by linarith [hp.1.2, hδ_le]⟩, hK_sub (interior_subset hp.2)⟩
  have hD_ne_int : ∀ p ∈ Ioo (-δ) δ ×ˢ interior K, D_red p.1 p.2 ≠ 0 := fun p hp =>
    (hD_pos p.1 hp.1 p.2 (interior_subset hp.2)).ne'
  have hã0_sm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => ã0 p.1 p.2) (Ioo (-δ) δ ×ˢ interior K) :=
    (((hft11_sm.mul hrA0_red_sm).sub (hφ01_sm.mul hrA1_sm)).mono hsub_dom).div (hD_sm.mono hsub_dom) hD_ne_int
  have hã1_sm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => ã1 p.1 p.2) (Ioo (-δ) δ ×ˢ interior K) :=
    (((hφ00_sm.mul hrA1_sm).sub (((((contDiffOn_snd.sub contDiffOn_const).pow 2).mul hφ01_sm).mul
      hrA0_red_sm))).mono hsub_dom).div (hD_sm.mono hsub_dom) hD_ne_int
  have hCt0_sm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Ct0 p.1 p.2) (Ioo (-δ) δ ×ˢ interior K) :=
    (((hft11_sm.mul hrC0_red_sm).sub (hφ01_sm.mul hrC1_sm)).mono hsub_dom).div (hD_sm.mono hsub_dom) hD_ne_int
  have hCt1_sm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Ct1 p.1 p.2) (Ioo (-δ) δ ×ˢ interior K) :=
    (((hφ00_sm.mul hrC1_sm).sub (((((contDiffOn_snd.sub contDiffOn_const).pow 2).mul hφ01_sm).mul
      hrC0_red_sm))).mono hsub_dom).div (hD_sm.mono hsub_dom) hD_ne_int
  -- Shared algebraic lemma verifying `f *ᵥ (P *ᵥ x) = r` from reduced Cramer
  have hlin_verify : ∀ (l : ℝ) (hl : l ∈ Ioo (-δ) δ) (s : ℝ) (hs : s ∈ K)
      (r0 r1 r0_red : ℝ),
      (s - s₀) ^ 2 * r0_red = (v.1 : ℝ) * r0 + (v.2 : ℝ) * r1 →
      let x0 := (ft11 l s * r0_red - φ₀₁ l s * ((u.1 : ℝ) * r0 + (u.2 : ℝ) * r1)) / D_red l s
      let x1 := (φ₀₀ l s * ((u.1 : ℝ) * r0 + (u.2 : ℝ) * r1) - (s - s₀) ^ 2 * φ₀₁ l s * r0_red) / D_red l s
      f l s *ᵥ ![(v.1 : ℝ) * x0 + (u.1 : ℝ) * x1, (v.2 : ℝ) * x0 + (u.2 : ℝ) * x1] = ![r0, r1] := by
    intro l hl s hs r0 r1 r0_red hr0_red x0 x1
    have hl' : l ∈ Ioo (-l_dom) l_dom := ⟨by linarith [hl.1, hδ_le], by linarith [hl.2, hδ_le]⟩
    have hs' : s ∈ Ioo (-hm.ε) (hm.L_H + hm.ε) := hK_sub hs
    have hD_ne : D_red l s ≠ 0 := (hD_pos l hl s hs).ne'
    have hm00 : (s - s₀) ^ 2 * φ₀₀ l s = ft00 l s := hφ00_mul l hl' s hs'
    have hm01 : (s - s₀) ^ 2 * φ₀₁ l s = ft01 l s := hφ01_mul l hl' s hs'
    have hsym : G_raw S hm l s 4 3 = G_raw S hm l s 3 4 := G_raw_symm S hm l s 4 3
    have hrow0 : ft00 l s * x0 + ft01 l s * x1 = (v.1 : ℝ) * r0 + (v.2 : ℝ) * r1 := by
      rw [← hm00, ← hm01, ← hr0_red]
      dsimp only [x0, x1]
      rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hD_ne]
      dsimp only [D_red]; ring
    have hrow1 : ft01 l s * x0 + ft11 l s * x1 = (u.1 : ℝ) * r0 + (u.2 : ℝ) * r1 := by
      rw [← hm01]
      dsimp only [x0, x1]
      rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hD_ne]
      dsimp only [D_red]; ring
    let w0 := f l s 0 0 * ((v.1 : ℝ) * x0 + (u.1 : ℝ) * x1) + f l s 0 1 * ((v.2 : ℝ) * x0 + (u.2 : ℝ) * x1)
    let w1 := f l s 1 0 * ((v.1 : ℝ) * x0 + (u.1 : ℝ) * x1) + f l s 1 1 * ((v.2 : ℝ) * x0 + (u.2 : ℝ) * x1)
    have hP0 : (v.1 : ℝ) * w0 + (v.2 : ℝ) * w1 = (v.1 : ℝ) * r0 + (v.2 : ℝ) * r1 := by
      have h : (v.1 : ℝ) * w0 + (v.2 : ℝ) * w1 = ft00 l s * x0 + ft01 l s * x1 := by
        dsimp only [w0, w1, f, ft00, ft01]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, hsym]; ring
      exact h.trans hrow0
    have hP1 : (u.1 : ℝ) * w0 + (u.2 : ℝ) * w1 = (u.1 : ℝ) * r0 + (u.2 : ℝ) * r1 := by
      have h : (u.1 : ℝ) * w0 + (u.2 : ℝ) * w1 = ft01 l s * x0 + ft11 l s * x1 := by
        dsimp only [w0, w1, f, ft01, ft11]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, hsym]; ring
      exact h.trans hrow1
    ext i; fin_cases i
    · have h0 : (f l s *ᵥ ![(v.1 : ℝ) * x0 + (u.1 : ℝ) * x1, (v.2 : ℝ) * x0 + (u.2 : ℝ) * x1]) 0 = w0 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, w0]
      change (f l s *ᵥ ![(v.1 : ℝ) * x0 + (u.1 : ℝ) * x1, (v.2 : ℝ) * x0 + (u.2 : ℝ) * x1]) 0 = r0
      rw [h0]; linear_combination (u.2 : ℝ) * hP0 - (v.2 : ℝ) * hP1 - (w0 - r0) * hdet_r
    · have h1 : (f l s *ᵥ ![(v.1 : ℝ) * x0 + (u.1 : ℝ) * x1, (v.2 : ℝ) * x0 + (u.2 : ℝ) * x1]) 1 = w1 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, w1]
      change (f l s *ᵥ ![(v.1 : ℝ) * x0 + (u.1 : ℝ) * x1, (v.2 : ℝ) * x0 + (u.2 : ℝ) * x1]) 1 = r1
      rw [h1]; linear_combination (v.1 : ℝ) * hP1 - (u.1 : ℝ) * hP0 - (w1 - r1) * hdet_r
  refine ⟨D_red, a_s, C_s, δ, hδ_pos, hδ_le, hD_sm, hD_det, hD_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact (contDiffOn_const.mul hã0_sm).add (contDiffOn_const.mul hã1_sm)
    · exact (contDiffOn_const.mul hã0_sm).add (contDiffOn_const.mul hã1_sm)
  · intro i; fin_cases i
    · exact (contDiffOn_const.mul hCt0_sm).add (contDiffOn_const.mul hCt1_sm)
    · exact (contDiffOn_const.mul hCt0_sm).add (contDiffOn_const.mul hCt1_sm)
  · intro l hl s hs
    have hl' : l ∈ Ioo (-l_dom) l_dom := ⟨by linarith [hl.1, hδ_le], by linarith [hl.2, hδ_le]⟩
    have h := hlin_verify l hl s hs (fa_raw l s 0) (fa_raw l s 1) (rA0_red l s)
      (hrA0_red_mul l hl' s (hK_sub hs))
    have hvec : ![fa_raw l s 0, fa_raw l s 1] = fa_raw l s := by ext i; fin_cases i <;> rfl
    simpa only [a_s, ã0, ã1, rA1, hvec] using h
  · intro l hl s hs
    have hl' : l ∈ Ioo (-l_dom) l_dom := ⟨by linarith [hl.1, hδ_le], by linarith [hl.2, hδ_le]⟩
    have h := hlin_verify l hl s hs (fC_raw l s 0) (fC_raw l s 1) (rC0_red l s)
      (hrC0_red_mul l hl' s (hK_sub hs))
    have hvec : ![fC_raw l s 0, fC_raw l s 1] = fC_raw l s := by ext i; fin_cases i <;> rfl
    simpa only [C_s, Ct0, Ct1, rC1, hvec] using h
  · intro s hs
    obtain ⟨h0, h1⟩ := hrC_hor s (hK_sub hs)
    ext i; fin_cases i <;> simp [C_s, Ct0, Ct1, h0, h1]
  · intro l hl t ht
    have hl' : l ∈ Ioo (-l_dom) l_dom := ⟨by linarith [hl.1, hδ_le], by linarith [hl.2, hδ_le]⟩
    have ht' : |t| < hm.ε := lt_trans ht hε'_lt
    have hevA0 : rA0_red l (s₀ - t) = rA0_red l (s₀ + t) := hrA0_red_even l hl' t ht'
    have hevA1 : rA1 l (s₀ - t) = rA1 l (s₀ + t) := by
      simp only [rA1, hfa_even 0 l hl' t ht', hfa_even 1 l hl' t ht']
    have hoddC0 : rC0_red l (s₀ - t) = -rC0_red l (s₀ + t) := hrC0_red_odd l hl' t ht'
    have hoddC1 : rC1 l (s₀ - t) = -rC1 l (s₀ + t) := by
      simp only [rC1, hfC_odd 0 l hl' t ht', hfC_odd 1 l hl' t ht']; ring
    have hevφ00 := hφ00_even l hl' t ht'
    have hevφ01 := hφ01_even l hl' t ht'
    have hevf11 := hft11_even l hl' t ht'
    have hevD := hD_even l hl' t ht'
    have hsq : (s₀ - t - s₀) ^ 2 = (s₀ + t - s₀) ^ 2 := by ring
    constructor
    · ext i; fin_cases i <;>
        simp only [a_s, ã0, ã1, vec2_0, vec2_1, hevA0, hevA1, hevφ00, hevφ01, hevf11, hevD, hsq]
    · ext i; fin_cases i <;>
        (simp only [C_s, Ct0, Ct1, Pi.neg_apply, vec2_0, vec2_1, hoddC0, hoddC1,
          hevφ00, hevφ01, hevf11, hevD, hsq]; ring)

private lemma vec3_0 {α : Type*} (a b c : α) (h : 0 < 3) : ![a, b, c] ⟨0, h⟩ = a := rfl
private lemma vec3_1 {α : Type*} (a b c : α) (h : 1 < 3) : ![a, b, c] ⟨1, h⟩ = b := rfl
private lemma vec3_2 {α : Type*} (a b c : α) (h : 2 < 3) : ![a, b, c] ⟨2, h⟩ = c := rfl
private lemma vec3_ofNat_0 {α : Type*} (a b c : α) : ![a, b, c] (0 : Fin 3) = a := rfl
private lemma vec3_ofNat_1 {α : Type*} (a b c : α) : ![a, b, c] (1 : Fin 3) = b := rfl
private lemma vec3_ofNat_2 {α : Type*} (a b c : α) : ![a, b, c] (2 : Fin 3) = c := rfl
private lemma vec5_0 {α : Type*} (a b c d e : α) (h : 0 < 5) : ![a, b, c, d, e] ⟨0, h⟩ = a := rfl
private lemma vec5_1 {α : Type*} (a b c d e : α) (h : 1 < 5) : ![a, b, c, d, e] ⟨1, h⟩ = b := rfl
private lemma vec5_2 {α : Type*} (a b c d e : α) (h : 2 < 5) : ![a, b, c, d, e] ⟨2, h⟩ = c := rfl
private lemma vec5_3 {α : Type*} (a b c d e : α) (h : 3 < 5) : ![a, b, c, d, e] ⟨3, h⟩ = d := rfl
private lemma vec5_4 {α : Type*} (a b c d e : α) (h : 4 < 5) : ![a, b, c, d, e] ⟨4, h⟩ = e := rfl
private lemma vec5_ofNat_0 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] (0 : Fin 5) = a := rfl
private lemma vec5_ofNat_1 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] (1 : Fin 5) = b := rfl
private lemma vec5_ofNat_2 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] (2 : Fin 5) = c := rfl
private lemma vec5_ofNat_3 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] (3 : Fin 5) = d := rfl
private lemma vec5_ofNat_4 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] (4 : Fin 5) = e := rfl

/-- Exact 5D Gaussian-null metric matrix constructed from `(F, hs, a, C, β, f)`, definitionally
equal to the matrix appearing in `SmoothGaussianNullCollar.vacuum`. -/
private def metricGN_of (F hs : ℝ → ℝ → ℝ) (a C : ℝ → ℝ → Fin 2 → ℝ) (β : ℝ → ℝ → ℝ)
    (f : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) : ℝ × ℝ → Matrix Slot5 Slot5 ℝ := fun p =>
  let fa0 := f p.1 p.2 0 0 * a p.1 p.2 0 + f p.1 p.2 0 1 * a p.1 p.2 1
  let fa1 := f p.1 p.2 1 0 * a p.1 p.2 0 + f p.1 p.2 1 1 * a p.1 p.2 1
  let fC0 := f p.1 p.2 0 0 * C p.1 p.2 0 + f p.1 p.2 0 1 * C p.1 p.2 1
  let fC1 := f p.1 p.2 1 0 * C p.1 p.2 0 + f p.1 p.2 1 1 * C p.1 p.2 1
  let gss := β p.1 p.2 + C p.1 p.2 0 * fC0 + C p.1 p.2 1 * fC1
  !![p.1 ^ 2 * F p.1 p.2, 1, p.1 * hs p.1 p.2, p.1 * fa0, p.1 * fa1;
     1, 0, 0, 0, 0;
     p.1 * hs p.1 p.2, 0, gss, fC0, fC1;
     p.1 * fa0, 0, fC0, f p.1 p.2 0 0, f p.1 p.2 0 1;
     p.1 * fa1, 0, fC1, f p.1 p.2 1 0, f p.1 p.2 1 1]

/-- Glued smooth Gaussian-null collar coefficient package produced from the left and right
reduced Cramer strips, separated from the `SmoothGaussianNullCollar` / vacuum assembly so every
declaration stays compact and fast to typecheck. -/
private structure GluedCollarData (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hm : HorizonMeridianData S vL vR) where
  l_dom : ℝ
  hl_dom_pos : 0 < l_dom
  hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
    TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S)
  l_unif : ℝ
  hl_unif_pos : 0 < l_unif
  hl_unif_lt : l_unif < l_dom
  hext_unif : ∀ v l, l ∈ Ioo 0 l_unif → ∀ q : S.H, psiGN S v l q ∈ S.exterior
  hbij_unif : ∀ v l (q : S.H), |l| < l_unif →
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × Vec3) 𝓘(ℝ, Coord5)
      (fun z : ℝ × ℝ × Vec3 => psiGN S z.1 z.2.1 ((chartAt Vec3 q).symm z.2.2))
      (v, l, chartAt Vec3 q q))
  l₀ : ℝ
  ε_l : ℝ
  hl₀_pos : 0 < l₀
  hεl_pos : 0 < ε_l
  hεl_lt_unif : ε_l < l_unif
  hl₀_plus_lt_unif : l₀ + ε_l < l_unif
  F : ℝ → ℝ → ℝ
  hs : ℝ → ℝ → ℝ
  a : ℝ → ℝ → Fin 2 → ℝ
  β : ℝ → ℝ → ℝ
  C : ℝ → ℝ → Fin 2 → ℝ
  f : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ
  hf_def : ∀ l s, f l s = !![G_raw S hm l s 3 3, G_raw S hm l s 3 4; G_raw S hm l s 4 3, G_raw S hm l s 4 4]
  hf_symm : ∀ l s, f l s 1 0 = f l s 0 1
  hF_sm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2)
    (Ioo (-ε_l) (l₀ + ε_l) ×ˢ Ioo (-hm.shrinkEps.ε) (hm.L_H + hm.shrinkEps.ε))
  hhs_sm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => hs p.1 p.2)
    (Ioo (-ε_l) (l₀ + ε_l) ×ˢ Ioo (-hm.shrinkEps.ε) (hm.L_H + hm.shrinkEps.ε))
  ha_sm : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => a p.1 p.2 i)
    (Ioo (-ε_l) (l₀ + ε_l) ×ˢ Ioo (-hm.shrinkEps.ε) (hm.L_H + hm.shrinkEps.ε))
  hβ_sm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => β p.1 p.2)
    (Ioo (-ε_l) (l₀ + ε_l) ×ˢ Ioo (-hm.shrinkEps.ε) (hm.L_H + hm.shrinkEps.ε))
  hC_sm : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => C p.1 p.2 i)
    (Ioo (-ε_l) (l₀ + ε_l) ×ˢ Ioo (-hm.shrinkEps.ε) (hm.L_H + hm.shrinkEps.ε))
  hf_sm : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2 i j)
    (Ioo (-ε_l) (l₀ + ε_l) ×ˢ Ioo (-hm.shrinkEps.ε) (hm.L_H + hm.shrinkEps.ε))
  hC_hor : ∀ s ∈ Icc (-hm.shrinkEps.ε) (hm.L_H + hm.shrinkEps.ε), C 0 s = 0
  hβ_pos : ∀ l ∈ Icc 0 l₀, ∀ s ∈ Icc 0 hm.L_H, 0 < β l s
  hdetf_pos : ∀ l ∈ Icc 0 l₀, ∀ s ∈ Ioo 0 hm.L_H, 0 < (f l s).det
  hdetf_L : ∀ l ∈ Icc 0 l₀, (f l 0).det = 0
  hdetf_R : ∀ l ∈ Icc 0 l₀, (f l hm.L_H).det = 0
  hf_ker_L : ∀ l ∈ Icc 0 l₀, f l 0 *ᵥ ![(vL.1 : ℝ), (vL.2 : ℝ)] = 0
  hf_ker_R : ∀ l ∈ Icc 0 l₀, f l hm.L_H *ᵥ ![(vR.1 : ℝ), (vR.2 : ℝ)] = 0
  hG_eq : ∀ l ∈ Ioo (-ε_l) (l₀ + ε_l), ∀ s ∈ Ioo (-hm.shrinkEps.ε) (hm.L_H + hm.shrinkEps.ε),
    ∀ i j : Slot5, G_raw S hm l s i j = metricGN_of F hs a C β f (l, s) i j
  hpar_all : ∀ l ∈ Ioo (-ε_l) (l₀ + ε_l), ∀ t, |t| < hm.shrinkEps.ε →
    (F l (-t) = F l t ∧ hs l (-t) = -hs l t ∧ a l (-t) = a l t ∧ β l (-t) = β l t ∧
      C l (-t) = -C l t ∧ f l (-t) = f l t) ∧
    (F l (hm.L_H + t) = F l (hm.L_H - t) ∧ hs l (hm.L_H + t) = -hs l (hm.L_H - t) ∧
      a l (hm.L_H + t) = a l (hm.L_H - t) ∧ β l (hm.L_H + t) = β l (hm.L_H - t) ∧
      C l (hm.L_H + t) = -C l (hm.L_H - t) ∧ f l (hm.L_H + t) = f l (hm.L_H - t))
  σ_ext : ℝ → ℝ
  hσ_eq_det : ∀ s ∈ Icc 0 hm.L_H, σ_ext s = Real.sqrt (f 0 s).det
  hσ_sm : ContDiffOn ℝ ∞ σ_ext (Ioo (-hm.shrinkEps.ε) (hm.L_H + hm.shrinkEps.ε))
  hσ_left_pos : 0 < deriv σ_ext 0
  hσ_right_neg : deriv σ_ext hm.L_H < 0

private theorem glued_metricGN_eq (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hm : HorizonMeridianData S vL vR) {l_dom : ℝ} (hl_dom_pos : 0 < l_dom)
    (hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S))
    {F hs β : ℝ → ℝ → ℝ} {a C : ℝ → ℝ → Fin 2 → ℝ} {f : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {l s : ℝ} (hl_d : l ∈ Ioo (-l_dom) l_dom) (hs_d : s ∈ Ioo (-hm.ε) (hm.L_H + hm.ε))
    (hf_def : f l s = !![G_raw S hm l s 3 3, G_raw S hm l s 3 4; G_raw S hm l s 4 3, G_raw S hm l s 4 4])
    (hF_mul : l ^ 2 * F l s = G_raw S hm l s 0 0)
    (hhs_mul : l * hs l s = G_raw S hm l s 0 2)
    (hfa0_mul : l * (f l s *ᵥ a l s) 0 = G_raw S hm l s 0 3)
    (hfa1_mul : l * (f l s *ᵥ a l s) 1 = G_raw S hm l s 0 4)
    (hfC0_eq : (f l s *ᵥ C l s) 0 = G_raw S hm l s 2 3)
    (hfC1_eq : (f l s *ᵥ C l s) 1 = G_raw S hm l s 2 4)
    (hβ_def : β l s = G_raw S hm l s 2 2 - (C l s 0 * G_raw S hm l s 2 3 + C l s 1 * G_raw S hm l s 2 4))
    (i j : Slot5) :
    G_raw S hm l s i j = metricGN_of F hs a C β f (l, s) i j := by
  have hgl := G_raw_gauss_lemma S hm hl_dom_pos hl_dom hl_d hs_d
  have hfa0 : l * (f l s 0 0 * a l s 0 + f l s 0 1 * a l s 1) = G_raw S hm l s 0 3 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hfa0_mul
  have hfa1 : l * (f l s 1 0 * a l s 0 + f l s 1 1 * a l s 1) = G_raw S hm l s 0 4 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hfa1_mul
  have hfC0 : f l s 0 0 * C l s 0 + f l s 0 1 * C l s 1 = G_raw S hm l s 2 3 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hfC0_eq
  have hfC1 : f l s 1 0 * C l s 0 + f l s 1 1 * C l s 1 = G_raw S hm l s 2 4 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hfC1_eq
  have hsym := fun p q => G_raw_symm S hm l s p q
  fin_cases i <;> fin_cases j <;>
    simp only [metricGN_of, Matrix.of_apply, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
  all_goals
    first
    | exact hF_mul.symm
    | exact hgl.2.1
    | exact (hsym 1 0).trans hgl.2.1
    | exact hgl.1
    | exact hhs_mul.symm
    | exact (hsym 2 0).trans hhs_mul.symm
    | exact (hsym 2 1).trans hgl.2.2.2.2
    | exact hgl.2.2.2.2
    | exact hgl.2.2.1
    | exact (hsym 1 3).trans hgl.2.2.1
    | exact hgl.2.2.2.1
    | exact (hsym 1 4).trans hgl.2.2.2.1
    | exact hfa0.symm
    | exact (hsym 3 0).trans hfa0.symm
    | exact hfa1.symm
    | exact (hsym 4 0).trans hfa1.symm
    | exact hfC0.symm
    | exact (hsym 3 2).trans hfC0.symm
    | exact hfC1.symm
    | exact (hsym 4 2).trans hfC1.symm
    | (rw [hβ_def, hfC0, hfC1]; change G_raw S hm l s 2 2 = _; ring)
    | (rw [hf_def]; rfl)

private theorem glued_parities_all (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hm : HorizonMeridianData S vL vR) {l_dom : ℝ} (hl_dom_pos : 0 < l_dom)
    (hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
      TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S))
    {a C : ℝ → ℝ → Fin 2 → ℝ} {β : ℝ → ℝ → ℝ}
    (hβ_def : ∀ l s, β l s = G_raw S hm l s 2 2 - (C l s 0 * G_raw S hm l s 2 3 + C l s 1 * G_raw S hm l s 2 4))
    {l : ℝ} (hl_d : l ∈ Ioo (-l_dom) l_dom) {t : ℝ} (ht : |t| < hm.shrinkEps.ε)
    (haL : a l (-t) = a l t) (hCL : C l (-t) = -C l t)
    (haR : a l (hm.L_H + t) = a l (hm.L_H - t)) (hCR : C l (hm.L_H + t) = -C l (hm.L_H - t)) :
    let F : ℝ → ℝ → ℝ := hadamardDivFst (hadamardDivFst (fun l s => G_raw S hm l s 0 0))
    let hs : ℝ → ℝ → ℝ := hadamardDivFst (fun l s => G_raw S hm l s 0 2)
    let f : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun l s =>
      !![G_raw S hm l s 3 3, G_raw S hm l s 3 4; G_raw S hm l s 4 3, G_raw S hm l s 4 4]
    (F l (-t) = F l t ∧ hs l (-t) = -hs l t ∧ a l (-t) = a l t ∧ β l (-t) = β l t ∧
      C l (-t) = -C l t ∧ f l (-t) = f l t) ∧
    (F l (hm.L_H + t) = F l (hm.L_H - t) ∧ hs l (hm.L_H + t) = -hs l (hm.L_H - t) ∧
      a l (hm.L_H + t) = a l (hm.L_H - t) ∧ β l (hm.L_H + t) = β l (hm.L_H - t) ∧
      C l (hm.L_H + t) = -C l (hm.L_H - t) ∧ f l (hm.L_H + t) = f l (hm.L_H - t)) := by
  intro F hs f
  have hε'_lt : hm.shrinkEps.ε < hm.ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hm.ε_pos)
  have ht_big : |t| < hm.ε := lt_trans ht hε'_lt
  have ht_abs := abs_lt.mp ht
  have hmt_dom : -t ∈ Ioo (-hm.ε) (hm.L_H + hm.ε) :=
    ⟨by linarith [ht_abs.2, hε'_lt], by linarith [ht_abs.1, hε'_lt, hm.L_H_pos]⟩
  have ht_dom : t ∈ Ioo (-hm.ε) (hm.L_H + hm.ε) :=
    ⟨by linarith [ht_abs.1, hε'_lt], by linarith [ht_abs.2, hε'_lt, hm.L_H_pos]⟩
  have hLp_dom : hm.L_H + t ∈ Ioo (-hm.ε) (hm.L_H + hm.ε) :=
    ⟨by linarith [ht_abs.1, hε'_lt, hm.L_H_pos], by linarith [ht_abs.2, hε'_lt]⟩
  have hLm_dom : hm.L_H - t ∈ Ioo (-hm.ε) (hm.L_H + hm.ε) :=
    ⟨by linarith [ht_abs.2, hε'_lt, hm.L_H_pos], by linarith [ht_abs.1, hε'_lt]⟩
  have hF1_sm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => hadamardDivFst (fun l s => G_raw S hm l s 0 0) p.1 p.2)
      (Ioo (-l_dom) l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε)) :=
    hadamardDivFst_smooth (by linarith) hl_dom_pos (G_raw_smooth S hm hl_dom 0 0)
  have hF1_L : ∀ τ ∈ Ioo (-l_dom) l_dom,
      hadamardDivFst (fun l s => G_raw S hm l s 0 0) τ (-t) =
      hadamardDivFst (fun l s => G_raw S hm l s 0 0) τ t := fun τ hτ => by
    simpa using hadamardDivFst_parity_snd (by linarith) hl_dom_pos (σ := 1) hmt_dom ht_dom
      (G_raw_smooth S hm hl_dom 0 0) (fun r hr => by simpa using (G_raw_pole_parities S hm hl_dom hr ht_big 0 0).1) hτ
  have hF1_R : ∀ τ ∈ Ioo (-l_dom) l_dom,
      hadamardDivFst (fun l s => G_raw S hm l s 0 0) τ (hm.L_H + t) =
      hadamardDivFst (fun l s => G_raw S hm l s 0 0) τ (hm.L_H - t) := fun τ hτ => by
    simpa using hadamardDivFst_parity_snd (by linarith) hl_dom_pos (σ := 1) hLp_dom hLm_dom
      (G_raw_smooth S hm hl_dom 0 0) (fun r hr => by simpa using (G_raw_pole_parities S hm hl_dom hr ht_big 0 0).2) hτ
  have hFL : F l (-t) = F l t := by
    simpa [F] using hadamardDivFst_parity_snd (by linarith) hl_dom_pos (σ := 1) hmt_dom ht_dom hF1_sm
      (fun τ hτ => by simpa using hF1_L τ hτ) hl_d
  have hFR : F l (hm.L_H + t) = F l (hm.L_H - t) := by
    simpa [F] using hadamardDivFst_parity_snd (by linarith) hl_dom_pos (σ := 1) hLp_dom hLm_dom hF1_sm
      (fun τ hτ => by simpa using hF1_R τ hτ) hl_d
  have hhsL : hs l (-t) = -hs l t := by
    simpa [hs] using hadamardDivFst_parity_snd (by linarith) hl_dom_pos (σ := -1) hmt_dom ht_dom
      (G_raw_smooth S hm hl_dom 0 2) (fun r hr => by simpa using (G_raw_pole_parities S hm hl_dom hr ht_big 0 2).1) hl_d
  have hhsR : hs l (hm.L_H + t) = -hs l (hm.L_H - t) := by
    simpa [hs] using hadamardDivFst_parity_snd (by linarith) hl_dom_pos (σ := -1) hLp_dom hLm_dom
      (G_raw_smooth S hm hl_dom 0 2) (fun r hr => by simpa using (G_raw_pole_parities S hm hl_dom hr ht_big 0 2).2) hl_d
  have hfL_eq : f l (-t) = f l t := by
    have h33 : G_raw S hm l (-t) 3 3 = G_raw S hm l t 3 3 := by
      simpa using (G_raw_pole_parities S hm hl_dom hl_d ht_big 3 3).1
    have h34 : G_raw S hm l (-t) 3 4 = G_raw S hm l t 3 4 := by
      simpa using (G_raw_pole_parities S hm hl_dom hl_d ht_big 3 4).1
    have h43 : G_raw S hm l (-t) 4 3 = G_raw S hm l t 4 3 := by
      simpa using (G_raw_pole_parities S hm hl_dom hl_d ht_big 4 3).1
    have h44 : G_raw S hm l (-t) 4 4 = G_raw S hm l t 4 4 := by
      simpa using (G_raw_pole_parities S hm hl_dom hl_d ht_big 4 4).1
    simp only [f, h33, h34, h43, h44]
  have hfR_eq : f l (hm.L_H + t) = f l (hm.L_H - t) := by
    have h33 : G_raw S hm l (hm.L_H + t) 3 3 = G_raw S hm l (hm.L_H - t) 3 3 := by
      simpa using (G_raw_pole_parities S hm hl_dom hl_d ht_big 3 3).2
    have h34 : G_raw S hm l (hm.L_H + t) 3 4 = G_raw S hm l (hm.L_H - t) 3 4 := by
      simpa using (G_raw_pole_parities S hm hl_dom hl_d ht_big 3 4).2
    have h43 : G_raw S hm l (hm.L_H + t) 4 3 = G_raw S hm l (hm.L_H - t) 4 3 := by
      simpa using (G_raw_pole_parities S hm hl_dom hl_d ht_big 4 3).2
    have h44 : G_raw S hm l (hm.L_H + t) 4 4 = G_raw S hm l (hm.L_H - t) 4 4 := by
      simpa using (G_raw_pole_parities S hm hl_dom hl_d ht_big 4 4).2
    simp only [f, h33, h34, h43, h44]
  have hβL_eq : β l (-t) = β l t := by
    have h22 : G_raw S hm l (-t) 2 2 = G_raw S hm l t 2 2 := by
      simpa using (G_raw_pole_parities S hm hl_dom hl_d ht_big 2 2).1
    have h23 : G_raw S hm l (-t) 2 3 = -G_raw S hm l t 2 3 := by
      simpa using (G_raw_pole_parities S hm hl_dom hl_d ht_big 2 3).1
    have h24 : G_raw S hm l (-t) 2 4 = -G_raw S hm l t 2 4 := by
      simpa using (G_raw_pole_parities S hm hl_dom hl_d ht_big 2 4).1
    have hC0 : C l (-t) 0 = -C l t 0 := congrFun hCL 0
    have hC1 : C l (-t) 1 = -C l t 1 := congrFun hCL 1
    rw [hβ_def l (-t), hβ_def l t, h22, h23, h24, hC0, hC1]; ring
  have hβR_eq : β l (hm.L_H + t) = β l (hm.L_H - t) := by
    have h22 : G_raw S hm l (hm.L_H + t) 2 2 = G_raw S hm l (hm.L_H - t) 2 2 := by
      simpa using (G_raw_pole_parities S hm hl_dom hl_d ht_big 2 2).2
    have h23 : G_raw S hm l (hm.L_H + t) 2 3 = -G_raw S hm l (hm.L_H - t) 2 3 := by
      simpa using (G_raw_pole_parities S hm hl_dom hl_d ht_big 2 3).2
    have h24 : G_raw S hm l (hm.L_H + t) 2 4 = -G_raw S hm l (hm.L_H - t) 2 4 := by
      simpa using (G_raw_pole_parities S hm hl_dom hl_d ht_big 2 4).2
    have hC0 : C l (hm.L_H + t) 0 = -C l (hm.L_H - t) 0 := congrFun hCR 0
    have hC1 : C l (hm.L_H + t) 1 = -C l (hm.L_H - t) 1 := congrFun hCR 1
    rw [hβ_def l (hm.L_H + t), hβ_def l (hm.L_H - t), h22, h23, h24, hC0, hC1]; ring
  exact ⟨⟨hFL, hhsL, haL, hβL_eq, hCL, hfL_eq⟩, ⟨hFR, hhsR, haR, hβR_eq, hCR, hfR_eq⟩⟩

private theorem glued_sigma_ext_exists {L_H ε ε' l_dom δ_L δ_R : ℝ}
    (hL : 0 < L_H) (hε'_pos : 0 < ε') (hε'_lt : ε' < ε)
    (hl_dom_pos : 0 < l_dom) (hδL_pos : 0 < δ_L) (hδR_pos : 0 < δ_R)
    (f : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (D_L D_R : ℝ → ℝ → ℝ)
    (hDL_sm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => D_L p.1 p.2) (Ioo (-l_dom) l_dom ×ˢ Ioo (-ε) (L_H + ε)))
    (hDR_sm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => D_R p.1 p.2) (Ioo (-l_dom) l_dom ×ˢ Ioo (-ε) (L_H + ε)))
    (hDL_det : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ s ∈ Ioo (-ε) (L_H + ε), (s - 0) ^ 2 * D_L l s = (f l s).det)
    (hDR_det : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ s ∈ Ioo (-ε) (L_H + ε), (s - L_H) ^ 2 * D_R l s = (f l s).det)
    (hDL_pos : ∀ l ∈ Ioo (-δ_L) δ_L, ∀ s ∈ Icc (-ε') (3 * L_H / 4), 0 < D_L l s)
    (hDR_pos : ∀ l ∈ Ioo (-δ_R) δ_R, ∀ s ∈ Icc (L_H / 4) (L_H + ε'), 0 < D_R l s) :
    ∃ σ_ext : ℝ → ℝ,
      (∀ s ∈ Icc 0 L_H, σ_ext s = Real.sqrt (f 0 s).det) ∧
      ContDiffOn ℝ ∞ σ_ext (Ioo (-ε') (L_H + ε')) ∧
      0 < deriv σ_ext 0 ∧
      deriv σ_ext L_H < 0 := by
  let σ_ext : ℝ → ℝ := fun s =>
    if s < L_H / 2 then s * Real.sqrt (D_L 0 s) else (L_H - s) * Real.sqrt (D_R 0 s)
  have h0_d : (0 : ℝ) ∈ Ioo (-l_dom) l_dom := ⟨by linarith, hl_dom_pos⟩
  have h0_L : (0 : ℝ) ∈ Ioo (-δ_L) δ_L := ⟨by linarith, hδL_pos⟩
  have h0_R : (0 : ℝ) ∈ Ioo (-δ_R) δ_R := ⟨by linarith, hδR_pos⟩
  have hσ_eq_det : ∀ s ∈ Icc 0 L_H, σ_ext s = Real.sqrt (f 0 s).det := by
    intro s hs
    have hs_d : s ∈ Ioo (-ε) (L_H + ε) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    dsimp only [σ_ext]; split_ifs with hlt
    · rw [← hDL_det 0 h0_d s hs_d, sub_zero, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.1]
    · have hsq : (s - L_H) ^ 2 = (L_H - s) ^ 2 := by ring
      rw [← hDR_det 0 h0_d s hs_d, hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith [hs.2])]
  have hσ_sm : ContDiffOn ℝ ∞ σ_ext (Ioo (-ε') (L_H + ε')) := by
    intro s hs
    have heq_mid : ∀ u ∈ Ioo (L_H / 4) (3 * L_H / 4),
        u * Real.sqrt (D_L 0 u) = (L_H - u) * Real.sqrt (D_R 0 u) := by
      intro u hu
      have hu_d : u ∈ Ioo (-ε) (L_H + ε) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hsq : (u - L_H) ^ 2 = (L_H - u) ^ 2 := by ring
      have h1 : Real.sqrt (f 0 u).det = u * Real.sqrt (D_L 0 u) := by
        rw [← hDL_det 0 h0_d u hu_d, sub_zero, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq (by linarith [hu.1])]
      have h2 : Real.sqrt (f 0 u).det = (L_H - u) * Real.sqrt (D_R 0 u) := by
        rw [← hDR_det 0 h0_d u hu_d, hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith [hu.2])]
      exact h1.symm.trans h2
    by_cases hlt : s < 3 * L_H / 4
    · have hDL0_sm : ContDiffAt ℝ ∞ (fun u => D_L 0 u) s :=
        (hDL_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun u hu => ⟨h0_d, hu⟩).contDiffAt
          (isOpen_Ioo.mem_nhds ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have hDL0_pos : 0 < D_L 0 s := hDL_pos 0 h0_L s ⟨hs.1.le, hlt.le⟩
      have hsm_L : ContDiffAt ℝ ∞ (fun u => u * Real.sqrt (D_L 0 u)) s :=
        contDiffAt_id.mul (hDL0_sm.sqrt hDL0_pos.ne')
      refine (hsm_L.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [(isOpen_Ioo (a := -ε') (b := 3 * L_H / 4)).mem_nhds ⟨hs.1, hlt⟩] with u hu
      dsimp only [σ_ext]; split_ifs with hlt2
      · rfl
      · exact (heq_mid u ⟨by linarith, hu.2⟩).symm
    · have hDR0_sm : ContDiffAt ℝ ∞ (fun u => D_R 0 u) s :=
        (hDR_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun u hu => ⟨h0_d, hu⟩).contDiffAt
          (isOpen_Ioo.mem_nhds ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have hDR0_pos : 0 < D_R 0 s := hDR_pos 0 h0_R s ⟨by linarith, hs.2.le⟩
      have hsm_R : ContDiffAt ℝ ∞ (fun u => (L_H - u) * Real.sqrt (D_R 0 u)) s :=
        (contDiffAt_const.sub contDiffAt_id).mul (hDR0_sm.sqrt hDR0_pos.ne')
      refine (hsm_R.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [(isOpen_Ioo (a := L_H / 4) (b := L_H + ε')).mem_nhds ⟨by linarith, hs.2⟩] with u hu
      dsimp only [σ_ext]; split_ifs with hlt2
      · exact heq_mid u ⟨hu.1, by linarith⟩
      · rfl
  have hσ_left_pos : 0 < deriv σ_ext 0 := by
    have hDL0_pos : 0 < D_L 0 0 := hDL_pos 0 h0_L 0 ⟨by linarith, by linarith⟩
    have hDL0_d : DifferentiableAt ℝ (fun u => Real.sqrt (D_L 0 u)) 0 :=
      (((hDL_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun u hu => ⟨h0_d, hu⟩).contDiffAt
        (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)).sqrt hDL0_pos.ne').differentiableAt (by simp)
    have hmul_d : HasDerivAt (fun u => u * Real.sqrt (D_L 0 u)) (Real.sqrt (D_L 0 0)) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).fun_mul hDL0_d.hasDerivAt
    have hev : σ_ext =ᶠ[𝓝 (0 : ℝ)] fun u => u * Real.sqrt (D_L 0 u) := by
      filter_upwards [(isOpen_Ioo (a := -ε') (b := L_H / 2)).mem_nhds ⟨by linarith, half_pos hL⟩] with u hu
      simp [σ_ext, hu.2]
    rw [(hmul_d.congr_of_eventuallyEq hev).deriv]
    exact Real.sqrt_pos.mpr hDL0_pos
  have hσ_right_neg : deriv σ_ext L_H < 0 := by
    have hDR0_pos : 0 < D_R 0 L_H := hDR_pos 0 h0_R L_H ⟨by linarith, by linarith⟩
    have hDR0_d : DifferentiableAt ℝ (fun u => Real.sqrt (D_R 0 u)) L_H :=
      (((hDR_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun u hu => ⟨h0_d, hu⟩).contDiffAt
        (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)).sqrt hDR0_pos.ne').differentiableAt (by simp)
    have hmul_d : HasDerivAt (fun u => (L_H - u) * Real.sqrt (D_R 0 u)) (-Real.sqrt (D_R 0 L_H)) L_H := by
      have hsub : HasDerivAt (fun u => L_H - u) (-1) L_H := by
        simpa using (hasDerivAt_const L_H L_H).fun_sub (hasDerivAt_id' L_H)
      simpa using hsub.fun_mul hDR0_d.hasDerivAt
    have hev : σ_ext =ᶠ[𝓝 L_H] fun u => (L_H - u) * Real.sqrt (D_R 0 u) := by
      filter_upwards [(isOpen_Ioo (a := L_H / 2) (b := L_H + ε')).mem_nhds ⟨by linarith, by linarith⟩] with u hu
      have hnot : ¬ (u < L_H / 2) := not_lt.mpr hu.1.le
      simp [σ_ext, hnot]
    rw [(hmul_d.congr_of_eventuallyEq hev).deriv]
    exact neg_lt_zero.mpr (Real.sqrt_pos.mpr hDR0_pos)
  exact ⟨σ_ext, hσ_eq_det, hσ_sm, hσ_left_pos, hσ_right_neg⟩

/-- Intermediate glued strip package combining left and right reduced Cramer strips, `β > 0`
tube lemma, and determinant positivity, keeping `gluedCollarData_exists` small and fast. -/
private structure GluedStripPack (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hm : HorizonMeridianData S vL vR) where
  l_dom : ℝ
  hl_dom_pos : 0 < l_dom
  hl_dom : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ q : S.H,
    TotalSpace.mk' Coord5 (S.horizonEmb q) (l • L_hor S q) ∈ exponentialDomain (DM S) (DM_smooth S)
  l_unif : ℝ
  hl_unif_pos : 0 < l_unif
  hl_unif_lt : l_unif < l_dom
  hext_unif : ∀ v l, l ∈ Ioo 0 l_unif → ∀ q : S.H, psiGN S v l q ∈ S.exterior
  hbij_unif : ∀ v l (q : S.H), |l| < l_unif →
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × Vec3) 𝓘(ℝ, Coord5)
      (fun z : ℝ × ℝ × Vec3 => psiGN S z.1 z.2.1 ((chartAt Vec3 q).symm z.2.2))
      (v, l, chartAt Vec3 q q))
  D_L : ℝ → ℝ → ℝ
  D_R : ℝ → ℝ → ℝ
  δ_L : ℝ
  δ_R : ℝ
  hδL_pos : 0 < δ_L
  hδR_pos : 0 < δ_R
  hDL_sm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => D_L p.1 p.2)
    (Ioo (-l_dom) l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε))
  hDR_sm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => D_R p.1 p.2)
    (Ioo (-l_dom) l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε))
  hDL_det : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ s ∈ Ioo (-hm.ε) (hm.L_H + hm.ε),
    (s - 0) ^ 2 * D_L l s =
      (!![G_raw S hm l s 3 3, G_raw S hm l s 3 4; G_raw S hm l s 4 3, G_raw S hm l s 4 4]).det
  hDR_det : ∀ l ∈ Ioo (-l_dom) l_dom, ∀ s ∈ Ioo (-hm.ε) (hm.L_H + hm.ε),
    (s - hm.L_H) ^ 2 * D_R l s =
      (!![G_raw S hm l s 3 3, G_raw S hm l s 3 4; G_raw S hm l s 4 3, G_raw S hm l s 4 4]).det
  hDL_pos : ∀ l ∈ Ioo (-δ_L) δ_L, ∀ s ∈ Icc (-hm.shrinkEps.ε) (3 * hm.L_H / 4), 0 < D_L l s
  hDR_pos : ∀ l ∈ Ioo (-δ_R) δ_R, ∀ s ∈ Icc (hm.L_H / 4) (hm.L_H + hm.shrinkEps.ε), 0 < D_R l s
  l₀ : ℝ
  ε_l : ℝ
  hl₀_pos : 0 < l₀
  hεl_pos : 0 < ε_l
  hεl_lt_unif : ε_l < l_unif
  hl₀_plus_lt_unif : l₀ + ε_l < l_unif
  a : ℝ → ℝ → Fin 2 → ℝ
  C : ℝ → ℝ → Fin 2 → ℝ
  β : ℝ → ℝ → ℝ
  hβ_def : ∀ l s, β l s = G_raw S hm l s 2 2 - (C l s 0 * G_raw S hm l s 2 3 + C l s 1 * G_raw S hm l s 2 4)
  ha_sm : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => a p.1 p.2 i)
    (Ioo (-ε_l) (l₀ + ε_l) ×ˢ Ioo (-hm.shrinkEps.ε) (hm.L_H + hm.shrinkEps.ε))
  hC_sm : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => C p.1 p.2 i)
    (Ioo (-ε_l) (l₀ + ε_l) ×ˢ Ioo (-hm.shrinkEps.ε) (hm.L_H + hm.shrinkEps.ε))
  hβ_sm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => β p.1 p.2)
    (Ioo (-ε_l) (l₀ + ε_l) ×ˢ Ioo (-hm.shrinkEps.ε) (hm.L_H + hm.shrinkEps.ε))
  hfa_glob : ∀ l ∈ Ioo (-ε_l) (l₀ + ε_l), ∀ s ∈ Icc (-hm.shrinkEps.ε) (hm.L_H + hm.shrinkEps.ε),
    !![G_raw S hm l s 3 3, G_raw S hm l s 3 4; G_raw S hm l s 4 3, G_raw S hm l s 4 4] *ᵥ a l s =
      fun i : Fin 2 => hadamardDivFst (fun l' s' => G_raw S hm l' s' 0 (if i = 0 then 3 else 4)) l s
  hfC_glob : ∀ l ∈ Ioo (-ε_l) (l₀ + ε_l), ∀ s ∈ Icc (-hm.shrinkEps.ε) (hm.L_H + hm.shrinkEps.ε),
    !![G_raw S hm l s 3 3, G_raw S hm l s 3 4; G_raw S hm l s 4 3, G_raw S hm l s 4 4] *ᵥ C l s =
      fun i : Fin 2 => G_raw S hm l s 2 (if i = 0 then 3 else 4)
  hC_hor : ∀ s ∈ Icc (-hm.shrinkEps.ε) (hm.L_H + hm.shrinkEps.ε), C 0 s = 0
  hβ_pos : ∀ l ∈ Icc 0 l₀, ∀ s ∈ Icc 0 hm.L_H, 0 < β l s
  hdetf_pos : ∀ l ∈ Icc 0 l₀, ∀ s ∈ Ioo 0 hm.L_H,
    0 < (!![G_raw S hm l s 3 3, G_raw S hm l s 3 4; G_raw S hm l s 4 3, G_raw S hm l s 4 4]).det
  haC_par : ∀ l ∈ Ioo (-ε_l) (l₀ + ε_l), ∀ t, |t| < hm.shrinkEps.ε →
    (a l (-t) = a l t ∧ C l (-t) = -C l t) ∧
    (a l (hm.L_H + t) = a l (hm.L_H - t) ∧ C l (hm.L_H + t) = -C l (hm.L_H - t))

private theorem gluedStripPack_exists (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hvL : PrimitiveLatticeVec vL) (hvR : PrimitiveLatticeVec vR)
    (hm : HorizonMeridianData S vL vR) :
    Nonempty (GluedStripPack S hm) := by
  let hm' := hm.shrinkEps
  have hε'_pos : 0 < hm'.ε := hm'.ε_pos
  have hε'_lt : hm'.ε < hm.ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hm.ε_pos)
  have hε'_q : hm'.ε ≤ hm.L_H / 4 := min_le_right _ _
  obtain ⟨l_dom, hl_dom_pos, hl_dom⟩ := exists_uniform_l_dom S
  obtain ⟨l_unif, hl_unif_pos, hl_unif_lt, hext_unif, hbij_unif⟩ :=
    exists_uniform_collar_radius S hl_dom_pos hl_dom
  let f : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun l s =>
    !![G_raw S hm l s 3 3, G_raw S hm l s 3 4; G_raw S hm l s 4 3, G_raw S hm l s 4 4]
  let fa_raw : ℝ → ℝ → Fin 2 → ℝ := fun l s i =>
    hadamardDivFst (fun l' s' => G_raw S hm l' s' 0 (if i = 0 then 3 else 4)) l s
  let fC_raw : ℝ → ℝ → Fin 2 → ℝ := fun l s i =>
    G_raw S hm l s 2 (if i = 0 then 3 else 4)
  obtain ⟨D_L, a_L, C_L, δ_L, hδL_pos, hδL_le, hDL_sm, hDL_det, hDL_pos, haL_sm, hCL_sm,
      hfaL, hfCL, hCL_hor, hparL⟩ :=
    pole_strip_cramer S hm hl_dom_pos hl_dom (Or.inl rfl) vL hvL
      (hm.s_pole_left (hm.γ 0) (hm.s_γ 0 ⟨le_rfl, hm.L_H_pos.le⟩))
  obtain ⟨D_R, a_R, C_R, δ_R, hδR_pos, hδR_le, hDR_sm, hDR_det, hDR_pos, haR_sm, hCR_sm,
      hfaR, hfCR, hCR_hor, hparR⟩ :=
    pole_strip_cramer S hm hl_dom_pos hl_dom (Or.inr rfl) vR hvR
      (hm.s_pole_right (hm.γ hm.L_H) (hm.s_γ hm.L_H ⟨hm.L_H_pos.le, le_rfl⟩))
  simp only [↓reduceIte] at hDL_pos haL_sm hCL_sm hfaL hfCL hCL_hor
  simp only [hm.L_H_pos.ne', ↓reduceIte] at hDR_pos haR_sm hCR_sm hfaR hfCR hCR_hor
  let δ_LR : ℝ := min δ_L δ_R
  have hδLR_pos : 0 < δ_LR := lt_min hδL_pos hδR_pos
  have hδLR_le_L : δ_LR ≤ δ_L := min_le_left _ _
  have hδLR_le_R : δ_LR ≤ δ_R := min_le_right _ _
  have hδLR_dom : δ_LR ≤ l_dom := hδLR_le_L.trans hδL_le
  have hoverlap : ∀ l ∈ Ioo (-δ_LR) δ_LR, ∀ s ∈ Icc (hm.L_H / 4) (3 * hm.L_H / 4),
      a_L l s = a_R l s ∧ C_L l s = C_R l s := by
    intro l hl s hs
    have hlL : l ∈ Ioo (-δ_L) δ_L := ⟨by linarith [hl.1, hδLR_le_L], by linarith [hl.2, hδLR_le_L]⟩
    have hlR : l ∈ Ioo (-δ_R) δ_R := ⟨by linarith [hl.1, hδLR_le_R], by linarith [hl.2, hδLR_le_R]⟩
    have hl_d : l ∈ Ioo (-l_dom) l_dom := ⟨by linarith [hl.1, hδLR_dom], by linarith [hl.2, hδLR_dom]⟩
    have hsL : s ∈ Icc (-hm'.ε) (3 * hm.L_H / 4) := ⟨by linarith [hs.1, hm.L_H_pos, hε'_pos], hs.2⟩
    have hsR : s ∈ Icc (hm.L_H / 4) (hm.L_H + hm'.ε) := ⟨hs.1, by linarith [hs.2, hm.L_H_pos, hε'_pos]⟩
    have hs_d : s ∈ Ioo (-hm.ε) (hm.L_H + hm.ε) :=
      ⟨by linarith [hs.1, hm.L_H_pos, hm.ε_pos], by linarith [hs.2, hm.L_H_pos, hm.ε_pos]⟩
    have hdet_pos : 0 < (f l s).det := by
      have h := hDL_det l hl_d s hs_d
      have hD := hDL_pos l hlL s hsL
      have hs0 : 0 < (s - 0) ^ 2 := sq_pos_of_pos (by linarith [hs.1, hm.L_H_pos])
      nlinarith
    have hinj : ∀ x y : Fin 2 → ℝ, f l s *ᵥ x = f l s *ᵥ y → x = y := fun x y hxy => by
      have hsub : f l s *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
      have h := congrArg ((f l s)⁻¹ *ᵥ ·) hsub
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_pos.ne'),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h
      exact sub_eq_zero.mp h
    exact ⟨hinj _ _ ((hfaL l hlL s hsL).trans (hfaR l hlR s hsR).symm),
      hinj _ _ ((hfCL l hlL s hsL).trans (hfCR l hlR s hsR).symm)⟩
  let a : ℝ → ℝ → Fin 2 → ℝ := fun l s => if s < hm.L_H / 2 then a_L l s else a_R l s
  let C : ℝ → ℝ → Fin 2 → ℝ := fun l s => if s < hm.L_H / 2 then C_L l s else C_R l s
  let β : ℝ → ℝ → ℝ := fun l s => G_raw S hm l s 2 2 - (C l s 0 * G_raw S hm l s 2 3 + C l s 1 * G_raw S hm l s 2 4)
  have ha_eq_L : ∀ l ∈ Ioo (-δ_LR) δ_LR, ∀ s ∈ Icc (-hm'.ε) (3 * hm.L_H / 4), a l s = a_L l s := by
    intro l hl s hs
    dsimp only [a]; split_ifs with hlt
    · rfl
    · exact (hoverlap l hl s ⟨by linarith [hm.L_H_pos], hs.2⟩).1.symm
  have ha_eq_R : ∀ l ∈ Ioo (-δ_LR) δ_LR, ∀ s ∈ Icc (hm.L_H / 4) (hm.L_H + hm'.ε), a l s = a_R l s := by
    intro l hl s hs
    dsimp only [a]; split_ifs with hlt
    · exact (hoverlap l hl s ⟨hs.1, by linarith [hm.L_H_pos]⟩).1
    · rfl
  have hC_eq_L : ∀ l ∈ Ioo (-δ_LR) δ_LR, ∀ s ∈ Icc (-hm'.ε) (3 * hm.L_H / 4), C l s = C_L l s := by
    intro l hl s hs
    dsimp only [C]; split_ifs with hlt
    · rfl
    · exact (hoverlap l hl s ⟨by linarith [hm.L_H_pos], hs.2⟩).2.symm
  have hC_eq_R : ∀ l ∈ Ioo (-δ_LR) δ_LR, ∀ s ∈ Icc (hm.L_H / 4) (hm.L_H + hm'.ε), C l s = C_R l s := by
    intro l hl s hs
    dsimp only [C]; split_ifs with hlt
    · exact (hoverlap l hl s ⟨hs.1, by linarith [hm.L_H_pos]⟩).2
    · rfl
  have ha_sm : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => a p.1 p.2 i)
      (Ioo (-δ_LR) δ_LR ×ˢ Ioo (-hm'.ε) (hm.L_H + hm'.ε)) := by
    intro i ⟨l, s⟩ ⟨hl, hs⟩
    by_cases hlt : s < 3 * hm.L_H / 4
    · let U := Ioo (-δ_LR) δ_LR ×ˢ Ioo (-hm'.ε) (3 * hm.L_H / 4)
      have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
      have hpU : (l, s) ∈ U := ⟨hl, hs.1, hlt⟩
      have hsm_L : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => a_L p.1 p.2 i) (l, s) :=
        (haL_sm i).contDiffAt ((isOpen_Ioo.prod isOpen_interior).mem_nhds
          ⟨⟨by linarith [hl.1, hδLR_le_L], by linarith [hl.2, hδLR_le_L]⟩,
            by rw [interior_Icc]; exact ⟨hs.1, hlt⟩⟩)
      refine (hsm_L.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [hU_open.mem_nhds hpU] with p hp
      exact congrFun (ha_eq_L p.1 hp.1 p.2 ⟨hp.2.1.le, hp.2.2.le⟩) i
    · let U := Ioo (-δ_LR) δ_LR ×ˢ Ioo (hm.L_H / 4) (hm.L_H + hm'.ε)
      have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
      have hpU : (l, s) ∈ U := ⟨hl, by linarith [hm.L_H_pos], hs.2⟩
      have hsm_R : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => a_R p.1 p.2 i) (l, s) :=
        (haR_sm i).contDiffAt ((isOpen_Ioo.prod isOpen_interior).mem_nhds
          ⟨⟨by linarith [hl.1, hδLR_le_R], by linarith [hl.2, hδLR_le_R]⟩,
            by rw [interior_Icc]; exact ⟨by linarith [hm.L_H_pos], hs.2⟩⟩)
      refine (hsm_R.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [hU_open.mem_nhds hpU] with p hp
      exact congrFun (ha_eq_R p.1 hp.1 p.2 ⟨hp.2.1.le, hp.2.2.le⟩) i
  have hC_sm : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => C p.1 p.2 i)
      (Ioo (-δ_LR) δ_LR ×ˢ Ioo (-hm'.ε) (hm.L_H + hm'.ε)) := by
    intro i ⟨l, s⟩ ⟨hl, hs⟩
    by_cases hlt : s < 3 * hm.L_H / 4
    · let U := Ioo (-δ_LR) δ_LR ×ˢ Ioo (-hm'.ε) (3 * hm.L_H / 4)
      have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
      have hpU : (l, s) ∈ U := ⟨hl, hs.1, hlt⟩
      have hsm_L : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => C_L p.1 p.2 i) (l, s) :=
        (hCL_sm i).contDiffAt ((isOpen_Ioo.prod isOpen_interior).mem_nhds
          ⟨⟨by linarith [hl.1, hδLR_le_L], by linarith [hl.2, hδLR_le_L]⟩,
            by rw [interior_Icc]; exact ⟨hs.1, hlt⟩⟩)
      refine (hsm_L.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [hU_open.mem_nhds hpU] with p hp
      exact congrFun (hC_eq_L p.1 hp.1 p.2 ⟨hp.2.1.le, hp.2.2.le⟩) i
    · let U := Ioo (-δ_LR) δ_LR ×ˢ Ioo (hm.L_H / 4) (hm.L_H + hm'.ε)
      have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
      have hpU : (l, s) ∈ U := ⟨hl, by linarith [hm.L_H_pos], hs.2⟩
      have hsm_R : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => C_R p.1 p.2 i) (l, s) :=
        (hCR_sm i).contDiffAt ((isOpen_Ioo.prod isOpen_interior).mem_nhds
          ⟨⟨by linarith [hl.1, hδLR_le_R], by linarith [hl.2, hδLR_le_R]⟩,
            by rw [interior_Icc]; exact ⟨by linarith [hm.L_H_pos], hs.2⟩⟩)
      refine (hsm_R.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [hU_open.mem_nhds hpU] with p hp
      exact congrFun (hC_eq_R p.1 hp.1 p.2 ⟨hp.2.1.le, hp.2.2.le⟩) i
  have hsub_LR : (Ioo (-δ_LR) δ_LR ×ˢ Ioo (-hm'.ε) (hm.L_H + hm'.ε)) ⊆
      (Ioo (-l_dom) l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε)) := fun p hp =>
    ⟨⟨by linarith [hp.1.1, hδLR_dom], by linarith [hp.1.2, hδLR_dom]⟩,
      ⟨by linarith [hp.2.1, hε'_lt], by linarith [hp.2.2, hε'_lt]⟩⟩
  have hβ_sm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => β p.1 p.2)
      (Ioo (-δ_LR) δ_LR ×ˢ Ioo (-hm'.ε) (hm.L_H + hm'.ε)) :=
    ((G_raw_smooth S hm hl_dom 2 2).mono hsub_LR).sub
      (((hC_sm 0).mul ((G_raw_smooth S hm hl_dom 2 3).mono hsub_LR)).add
        ((hC_sm 1).mul ((G_raw_smooth S hm hl_dom 2 4).mono hsub_LR)))
  have hfa_glob : ∀ l ∈ Ioo (-δ_LR) δ_LR, ∀ s ∈ Icc (-hm'.ε) (hm.L_H + hm'.ε),
      f l s *ᵥ a l s = fa_raw l s := by
    intro l hl s hs
    by_cases hlt : s < hm.L_H / 2
    · rw [ha_eq_L l hl s ⟨hs.1, by linarith [hm.L_H_pos]⟩]
      exact hfaL l ⟨by linarith [hl.1, hδLR_le_L], by linarith [hl.2, hδLR_le_L]⟩ s
        ⟨hs.1, by linarith [hm.L_H_pos]⟩
    · rw [ha_eq_R l hl s ⟨by linarith [hm.L_H_pos], hs.2⟩]
      exact hfaR l ⟨by linarith [hl.1, hδLR_le_R], by linarith [hl.2, hδLR_le_R]⟩ s
        ⟨by linarith [hm.L_H_pos], hs.2⟩
  have hfC_glob : ∀ l ∈ Ioo (-δ_LR) δ_LR, ∀ s ∈ Icc (-hm'.ε) (hm.L_H + hm'.ε),
      f l s *ᵥ C l s = fC_raw l s := by
    intro l hl s hs
    by_cases hlt : s < hm.L_H / 2
    · rw [hC_eq_L l hl s ⟨hs.1, by linarith [hm.L_H_pos]⟩]
      exact hfCL l ⟨by linarith [hl.1, hδLR_le_L], by linarith [hl.2, hδLR_le_L]⟩ s
        ⟨hs.1, by linarith [hm.L_H_pos]⟩
    · rw [hC_eq_R l hl s ⟨by linarith [hm.L_H_pos], hs.2⟩]
      exact hfCR l ⟨by linarith [hl.1, hδLR_le_R], by linarith [hl.2, hδLR_le_R]⟩ s
        ⟨by linarith [hm.L_H_pos], hs.2⟩
  have hC_hor : ∀ s ∈ Icc (-hm'.ε) (hm.L_H + hm'.ε), C 0 s = 0 := by
    intro s hs
    dsimp only [C]; split_ifs with hlt
    · exact hCL_hor s ⟨hs.1, by linarith [hm.L_H_pos]⟩
    · exact hCR_hor s ⟨by linarith [hm.L_H_pos], hs.2⟩
  have hβ_hor : ∀ s ∈ Ioo (-hm'.ε) (hm.L_H + hm'.ε), β 0 s = 1 := by
    intro s hs
    have hs_d : s ∈ Ioo (-hm.ε) (hm.L_H + hm.ε) := ⟨by linarith [hs.1, hε'_lt], by linarith [hs.2, hε'_lt]⟩
    have hh := G_raw_horizon_and_degenerate S hm hl_dom_pos hl_dom hs_d
    have hC0 := hC_hor s ⟨hs.1.le, hs.2.le⟩
    simp [β, hh.2.2.2.2.1, hC0]
  let Ω_β : Set (ℝ × ℝ) :=
    {p ∈ Ioo (-δ_LR) δ_LR ×ˢ Ioo (-hm'.ε) (hm.L_H + hm'.ε) | 0 < β p.1 p.2}
  have hΩβ_open : IsOpen Ω_β :=
    hβ_sm.continuousOn.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_Ioo) isOpen_Ioi
  have h0I_sub : ({(0 : ℝ)} ×ˢ Icc 0 hm.L_H) ⊆ Ω_β := by
    rintro ⟨l, s⟩ ⟨rfl, hs⟩
    have hs' : s ∈ Ioo (-hm'.ε) (hm.L_H + hm'.ε) := ⟨by linarith [hs.1, hε'_pos], by linarith [hs.2, hε'_pos]⟩
    exact ⟨⟨⟨by linarith, hδLR_pos⟩, hs'⟩, by rw [hβ_hor s hs']; norm_num⟩
  obtain ⟨Wβ, Vβ, hWβ_open, _, h0Wβ, hIVβ, hWVβ⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hΩβ_open h0I_sub
  obtain ⟨rβ, hrβ_pos, hrβ_sub⟩ := Metric.isOpen_iff.mp hWβ_open 0 (h0Wβ rfl)
  let l_safe : ℝ := min (min rβ δ_LR) l_unif
  have hl_safe_pos : 0 < l_safe := lt_min (lt_min hrβ_pos hδLR_pos) hl_unif_pos
  have hl_safe_rβ : l_safe ≤ rβ := (min_le_left _ _).trans (min_le_left _ _)
  have hl_safe_LR : l_safe ≤ δ_LR := (min_le_left _ _).trans (min_le_right _ _)
  have hl_safe_unif : l_safe ≤ l_unif := min_le_right _ _
  let l₀ : ℝ := l_safe / 2
  let ε_l : ℝ := l_safe / 4
  have hl₀_pos : 0 < l₀ := half_pos hl_safe_pos
  have hεl_pos : 0 < ε_l := by dsimp only [ε_l]; positivity
  have hrect_sub_LR : (Ioo (-ε_l) (l₀ + ε_l) ×ˢ Ioo (-hm'.ε) (hm.L_H + hm'.ε)) ⊆
      (Ioo (-δ_LR) δ_LR ×ˢ Ioo (-hm'.ε) (hm.L_H + hm'.ε)) := fun p hp =>
    ⟨⟨by dsimp only [l₀, ε_l] at hp; linarith [hp.1.1, hl_safe_LR, hl_safe_pos],
      by dsimp only [l₀, ε_l] at hp; linarith [hp.1.2, hl_safe_LR, hl_safe_pos]⟩, hp.2⟩
  have hβ_pos : ∀ l ∈ Icc 0 l₀, ∀ s ∈ Icc 0 hm.L_H, 0 < β l s := by
    intro l hl s hs
    have hl_ball : l ∈ Metric.ball (0 : ℝ) rβ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hl.1]
      dsimp only [l₀] at hl; linarith [hl.2, hl_safe_rβ, hl_safe_pos]
    exact (hWVβ (show (l, s) ∈ Wβ ×ˢ Vβ from ⟨hrβ_sub hl_ball, hIVβ hs⟩)).2
  have hdetf_pos : ∀ l ∈ Icc 0 l₀, ∀ s ∈ Ioo 0 hm.L_H, 0 < (f l s).det := by
    intro l hl s hs
    have hl_LR : l ∈ Ioo (-δ_LR) δ_LR :=
      ⟨by dsimp only [l₀] at hl; linarith [hl.1, hδLR_pos],
       by dsimp only [l₀] at hl; linarith [hl.2, hl_safe_LR, hl_safe_pos]⟩
    have hl_d : l ∈ Ioo (-l_dom) l_dom := ⟨by linarith [hl_LR.1, hδLR_dom], by linarith [hl_LR.2, hδLR_dom]⟩
    have hs_d : s ∈ Ioo (-hm.ε) (hm.L_H + hm.ε) :=
      ⟨by linarith [hs.1, hm.ε_pos], by linarith [hs.2, hm.ε_pos]⟩
    by_cases hlt : s < 3 * hm.L_H / 4
    · have hD := hDL_pos l ⟨by linarith [hl_LR.1, hδLR_le_L], by linarith [hl_LR.2, hδLR_le_L]⟩
        s ⟨by linarith [hs.1, hε'_pos], hlt.le⟩
      have hmul := hDL_det l hl_d s hs_d
      have hsq : 0 < (s - 0) ^ 2 := sq_pos_of_pos (by linarith [hs.1])
      nlinarith
    · have hD := hDR_pos l ⟨by linarith [hl_LR.1, hδLR_le_R], by linarith [hl_LR.2, hδLR_le_R]⟩
        s ⟨by linarith [hm.L_H_pos], by linarith [hs.2, hε'_pos]⟩
      have hmul := hDR_det l hl_d s hs_d
      have hsq : 0 < (s - hm.L_H) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hs.2.ne)
      nlinarith
  have haC_par : ∀ l ∈ Ioo (-ε_l) (l₀ + ε_l), ∀ t, |t| < hm'.ε →
      (a l (-t) = a l t ∧ C l (-t) = -C l t) ∧
      (a l (hm.L_H + t) = a l (hm.L_H - t) ∧ C l (hm.L_H + t) = -C l (hm.L_H - t)) := by
    intro l hl t ht
    have hl_LR : l ∈ Ioo (-δ_LR) δ_LR :=
      (hrect_sub_LR (show (l, (0 : ℝ)) ∈ Ioo (-ε_l) (l₀ + ε_l) ×ˢ Ioo (-hm'.ε) (hm.L_H + hm'.ε) from
        ⟨hl, ⟨by linarith [hε'_pos], by linarith [hm.L_H_pos, hε'_pos]⟩⟩)).1
    have hl_L : l ∈ Ioo (-δ_L) δ_L := ⟨by linarith [hl_LR.1, hδLR_le_L], by linarith [hl_LR.2, hδLR_le_L]⟩
    have hl_R : l ∈ Ioo (-δ_R) δ_R := ⟨by linarith [hl_LR.1, hδLR_le_R], by linarith [hl_LR.2, hδLR_le_R]⟩
    have ht_abs := abs_lt.mp ht
    have ht_lt_half : t < hm.L_H / 2 := by linarith [ht_abs.2, hε'_q, hm.L_H_pos]
    have hmt_lt_half : -t < hm.L_H / 2 := by linarith [ht_abs.1, hε'_q, hm.L_H_pos]
    have hLp_ge_half : ¬ (hm.L_H + t < hm.L_H / 2) := by linarith [ht_abs.1, hε'_q, hm.L_H_pos]
    have hLm_ge_half : ¬ (hm.L_H - t < hm.L_H / 2) := by linarith [ht_abs.2, hε'_q, hm.L_H_pos]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [a, hmt_lt_half, ht_lt_half, ↓reduceIte]; simpa using (hparL l hl_L t ht).1
    · simp only [C, hmt_lt_half, ht_lt_half, ↓reduceIte]; simpa using (hparL l hl_L t ht).2
    · simp only [a, hLp_ge_half, hLm_ge_half, ↓reduceIte]; exact (hparR l hl_R t ht).1.symm
    · simp only [C, hLp_ge_half, hLm_ge_half, ↓reduceIte]
      have h := (hparR l hl_R t ht).2
      ext i; have hi := congrFun h i; simp only [Pi.neg_apply] at hi ⊢; linarith
  exact ⟨{
    l_dom := l_dom
    hl_dom_pos := hl_dom_pos
    hl_dom := hl_dom
    l_unif := l_unif
    hl_unif_pos := hl_unif_pos
    hl_unif_lt := hl_unif_lt
    hext_unif := hext_unif
    hbij_unif := hbij_unif
    D_L := D_L
    D_R := D_R
    δ_L := δ_L
    δ_R := δ_R
    hδL_pos := hδL_pos
    hδR_pos := hδR_pos
    hDL_sm := hDL_sm
    hDR_sm := hDR_sm
    hDL_det := hDL_det
    hDR_det := hDR_det
    hDL_pos := hDL_pos
    hDR_pos := hDR_pos
    l₀ := l₀
    ε_l := ε_l
    hl₀_pos := hl₀_pos
    hεl_pos := hεl_pos
    hεl_lt_unif := by dsimp only [ε_l]; linarith [hl_safe_pos, hl_safe_unif]
    hl₀_plus_lt_unif := by dsimp only [l₀, ε_l]; linarith [hl_safe_pos, hl_safe_unif]
    a := a
    C := C
    β := β
    hβ_def := fun _ _ => rfl
    ha_sm := fun i => (ha_sm i).mono hrect_sub_LR
    hC_sm := fun i => (hC_sm i).mono hrect_sub_LR
    hβ_sm := hβ_sm.mono hrect_sub_LR
    hfa_glob := fun l hl s hs =>
      hfa_glob l (hrect_sub_LR (show (l, (0 : ℝ)) ∈ Ioo (-ε_l) (l₀ + ε_l) ×ˢ Ioo (-hm'.ε) (hm.L_H + hm'.ε) from
        ⟨hl, ⟨by linarith [hε'_pos], by linarith [hm.L_H_pos, hε'_pos]⟩⟩)).1 s hs
    hfC_glob := fun l hl s hs =>
      hfC_glob l (hrect_sub_LR (show (l, (0 : ℝ)) ∈ Ioo (-ε_l) (l₀ + ε_l) ×ˢ Ioo (-hm'.ε) (hm.L_H + hm'.ε) from
        ⟨hl, ⟨by linarith [hε'_pos], by linarith [hm.L_H_pos, hε'_pos]⟩⟩)).1 s hs
    hC_hor := hC_hor
    hβ_pos := hβ_pos
    hdetf_pos := hdetf_pos
    haC_par := haC_par }⟩

private theorem gluedCollarData_exists (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hvL : PrimitiveLatticeVec vL) (hvR : PrimitiveLatticeVec vR)
    (hm : HorizonMeridianData S vL vR) (hκ : S.κ = 0) :
    Nonempty (GluedCollarData S hm) := by
  obtain ⟨sp⟩ := gluedStripPack_exists S hvL hvR hm
  let hm' := hm.shrinkEps
  have hε'_pos : 0 < hm'.ε := hm'.ε_pos
  have hε'_lt : hm'.ε < hm.ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hm.ε_pos)
  let f : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun l s =>
    !![G_raw S hm l s 3 3, G_raw S hm l s 3 4; G_raw S hm l s 4 3, G_raw S hm l s 4 4]
  let hs : ℝ → ℝ → ℝ := hadamardDivFst (fun l s => G_raw S hm l s 0 2)
  let F : ℝ → ℝ → ℝ := hadamardDivFst (hadamardDivFst (fun l s => G_raw S hm l s 0 0))
  have hf_symm : ∀ l s, f l s 1 0 = f l s 0 1 := fun l s => G_raw_symm S hm l s 4 3
  have hf_sm : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2 i j)
      (Ioo (-sp.l_dom) sp.l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε)) := fun i j => by
    fin_cases i <;> fin_cases j <;> exact G_raw_smooth S hm sp.hl_dom _ _
  have hhs_sm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => hs p.1 p.2)
      (Ioo (-sp.l_dom) sp.l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε)) :=
    hadamardDivFst_smooth (by linarith [sp.hl_dom_pos]) sp.hl_dom_pos (G_raw_smooth S hm sp.hl_dom 0 2)
  have hF1_sm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => hadamardDivFst (fun l s => G_raw S hm l s 0 0) p.1 p.2)
      (Ioo (-sp.l_dom) sp.l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε)) :=
    hadamardDivFst_smooth (by linarith [sp.hl_dom_pos]) sp.hl_dom_pos (G_raw_smooth S hm sp.hl_dom 0 0)
  have hF_sm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2)
      (Ioo (-sp.l_dom) sp.l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε)) :=
    hadamardDivFst_smooth (by linarith [sp.hl_dom_pos]) sp.hl_dom_pos hF1_sm
  have hhs_mul : ∀ l ∈ Ioo (-sp.l_dom) sp.l_dom, ∀ s ∈ Ioo (-hm.ε) (hm.L_H + hm.ε),
      l * hs l s = G_raw S hm l s 0 2 := fun l hl s hs_m =>
    hadamardDivFst_mul (by linarith [sp.hl_dom_pos]) sp.hl_dom_pos (G_raw_smooth S hm sp.hl_dom 0 2) hl hs_m
      (G_raw_horizon_and_degenerate S hm sp.hl_dom_pos sp.hl_dom hs_m).2.1
  have hfa_mul : ∀ (i : Fin 2) (l : ℝ), l ∈ Ioo (-sp.l_dom) sp.l_dom → ∀ s ∈ Ioo (-hm.ε) (hm.L_H + hm.ε),
      l * hadamardDivFst (fun l' s' => G_raw S hm l' s' 0 (if i = 0 then 3 else 4)) l s =
        G_raw S hm l s 0 (if i = 0 then 3 else 4) := fun i l hl s hs_m => by
    have hh := G_raw_horizon_and_degenerate S hm sp.hl_dom_pos sp.hl_dom hs_m
    fin_cases i
    · exact hadamardDivFst_mul (by linarith [sp.hl_dom_pos]) sp.hl_dom_pos (G_raw_smooth S hm sp.hl_dom 0 3) hl hs_m hh.2.2.1
    · exact hadamardDivFst_mul (by linarith [sp.hl_dom_pos]) sp.hl_dom_pos (G_raw_smooth S hm sp.hl_dom 0 4) hl hs_m hh.2.2.2.1
  have hF_mul : ∀ l ∈ Ioo (-sp.l_dom) sp.l_dom, ∀ s ∈ Ioo (-hm.ε) (hm.L_H + hm.ε),
      l ^ 2 * F l s = G_raw S hm l s 0 0 := fun l hl s hs_m => by
    have hh := G_raw_horizon_and_degenerate S hm sp.hl_dom_pos sp.hl_dom hs_m
    have h1 := hadamardDivFst_mul (g := fun l' s' => G_raw S hm l' s' 0 0) (by linarith [sp.hl_dom_pos]) sp.hl_dom_pos
      (G_raw_smooth S hm sp.hl_dom 0 0) hl hs_m hh.1
    have hF1_0 : hadamardDivFst (fun l s => G_raw S hm l s 0 0) 0 s = 0 := by
      rw [hadamardDivFst_zero]; exact hh.2.2.2.2.2.2.2 hκ
    have h2 := hadamardDivFst_mul (g := hadamardDivFst (fun l' s' => G_raw S hm l' s' 0 0))
      (by linarith [sp.hl_dom_pos]) sp.hl_dom_pos hF1_sm hl hs_m hF1_0
    calc l ^ 2 * F l s = l * (l * F l s) := by ring
      _ = l * hadamardDivFst (fun l s => G_raw S hm l s 0 0) l s := by rw [h2]
      _ = G_raw S hm l s 0 0 := h1
  have hrect_sub_dom : (Ioo (-sp.ε_l) (sp.l₀ + sp.ε_l) ×ˢ Ioo (-hm'.ε) (hm.L_H + hm'.ε)) ⊆
      (Ioo (-sp.l_dom) sp.l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε)) := fun p hp =>
    ⟨⟨by linarith [hp.1.1, sp.hεl_lt_unif, sp.hl_unif_lt],
      by linarith [hp.1.2, sp.hl₀_plus_lt_unif, sp.hl_unif_lt]⟩,
     ⟨by linarith [hp.2.1, hε'_lt], by linarith [hp.2.2, hε'_lt]⟩⟩
  have hf_ker_L : ∀ l ∈ Icc 0 sp.l₀, f l 0 *ᵥ ![(vL.1 : ℝ), (vL.2 : ℝ)] = 0 := by
    intro l hl
    have hl_d : l ∈ Ioo (-sp.l_dom) sp.l_dom :=
      ⟨by linarith [hl.1, sp.hl_dom_pos], by linarith [hl.2, sp.hl₀_plus_lt_unif, sp.hεl_pos, sp.hl_unif_lt]⟩
    have hs0 : (0 : ℝ) ∈ Ioo (-hm.ε) (hm.L_H + hm.ε) := ⟨by linarith [hm.ε_pos], by linarith [hm.L_H_pos, hm.ε_pos]⟩
    have hbv := gaussianNullMap_basis_vectors S hm sp.hl_dom hl_d hs0
    have hv0 := (collarSec_pole_axial_vanish S hm sp.hl_dom hl_d).1
    ext i; fin_cases i
    · have h := congrArg (S.g.form (collarSec S hm l 0) (S.Φ₁ (collarSec S hm l 0))) hv0
      simp only [map_add, map_smul, map_zero, smul_eq_mul] at h
      simp only [f, G_raw, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        vec2_0, vec2_ofNat_0, vec2_ofNat_1, Pi.zero_apply, hbv.2.2.2.1, hbv.2.2.2.2]
      linarith
    · have h := congrArg (S.g.form (collarSec S hm l 0) (S.Φ₂ (collarSec S hm l 0))) hv0
      simp only [map_add, map_smul, map_zero, smul_eq_mul] at h
      simp only [f, G_raw, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        vec2_1, vec2_ofNat_0, vec2_ofNat_1, Pi.zero_apply, hbv.2.2.2.1, hbv.2.2.2.2]
      linarith
  have hf_ker_R : ∀ l ∈ Icc 0 sp.l₀, f l hm.L_H *ᵥ ![(vR.1 : ℝ), (vR.2 : ℝ)] = 0 := by
    intro l hl
    have hl_d : l ∈ Ioo (-sp.l_dom) sp.l_dom :=
      ⟨by linarith [hl.1, sp.hl_dom_pos], by linarith [hl.2, sp.hl₀_plus_lt_unif, sp.hεl_pos, sp.hl_unif_lt]⟩
    have hsL : hm.L_H ∈ Ioo (-hm.ε) (hm.L_H + hm.ε) := ⟨by linarith [hm.L_H_pos, hm.ε_pos], by linarith [hm.ε_pos]⟩
    have hbv := gaussianNullMap_basis_vectors S hm sp.hl_dom hl_d hsL
    have hv0 := (collarSec_pole_axial_vanish S hm sp.hl_dom hl_d).2
    ext i; fin_cases i
    · have h := congrArg (S.g.form (collarSec S hm l hm.L_H) (S.Φ₁ (collarSec S hm l hm.L_H))) hv0
      simp only [map_add, map_smul, map_zero, smul_eq_mul] at h
      simp only [f, G_raw, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        vec2_0, vec2_ofNat_0, vec2_ofNat_1, Pi.zero_apply, hbv.2.2.2.1, hbv.2.2.2.2]
      linarith
    · have h := congrArg (S.g.form (collarSec S hm l hm.L_H) (S.Φ₂ (collarSec S hm l hm.L_H))) hv0
      simp only [map_add, map_smul, map_zero, smul_eq_mul] at h
      simp only [f, G_raw, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        vec2_1, vec2_ofNat_0, vec2_ofNat_1, Pi.zero_apply, hbv.2.2.2.1, hbv.2.2.2.2]
      linarith
  obtain ⟨σ_ext, hσ_eq_det, hσ_sm, hσ_left_pos, hσ_right_neg⟩ :=
    glued_sigma_ext_exists hm.L_H_pos hε'_pos hε'_lt sp.hl_dom_pos sp.hδL_pos sp.hδR_pos
      f sp.D_L sp.D_R sp.hDL_sm sp.hDR_sm sp.hDL_det sp.hDR_det sp.hDL_pos sp.hDR_pos
  exact ⟨{
    l_dom := sp.l_dom
    hl_dom_pos := sp.hl_dom_pos
    hl_dom := sp.hl_dom
    l_unif := sp.l_unif
    hl_unif_pos := sp.hl_unif_pos
    hl_unif_lt := sp.hl_unif_lt
    hext_unif := sp.hext_unif
    hbij_unif := sp.hbij_unif
    l₀ := sp.l₀
    ε_l := sp.ε_l
    hl₀_pos := sp.hl₀_pos
    hεl_pos := sp.hεl_pos
    hεl_lt_unif := sp.hεl_lt_unif
    hl₀_plus_lt_unif := sp.hl₀_plus_lt_unif
    F := F
    hs := hs
    a := sp.a
    β := sp.β
    C := sp.C
    f := f
    hf_def := fun _ _ => rfl
    hf_symm := hf_symm
    hF_sm := hF_sm.mono hrect_sub_dom
    hhs_sm := hhs_sm.mono hrect_sub_dom
    ha_sm := sp.ha_sm
    hβ_sm := sp.hβ_sm
    hC_sm := sp.hC_sm
    hf_sm := fun i j => (hf_sm i j).mono hrect_sub_dom
    hC_hor := sp.hC_hor
    hβ_pos := sp.hβ_pos
    hdetf_pos := sp.hdetf_pos
    hdetf_L := fun l hl => by
      have hl_d : l ∈ Ioo (-sp.l_dom) sp.l_dom :=
        ⟨by linarith [hl.1, sp.hl_dom_pos], by linarith [hl.2, sp.hl₀_plus_lt_unif, sp.hεl_pos, sp.hl_unif_lt]⟩
      have h := sp.hDL_det l hl_d 0 ⟨by linarith [hm.ε_pos], by linarith [hm.L_H_pos, hm.ε_pos]⟩
      simpa [f] using h.symm
    hdetf_R := fun l hl => by
      have hl_d : l ∈ Ioo (-sp.l_dom) sp.l_dom :=
        ⟨by linarith [hl.1, sp.hl_dom_pos], by linarith [hl.2, sp.hl₀_plus_lt_unif, sp.hεl_pos, sp.hl_unif_lt]⟩
      have h := sp.hDR_det l hl_d hm.L_H ⟨by linarith [hm.L_H_pos, hm.ε_pos], by linarith [hm.ε_pos]⟩
      simpa [f] using h.symm
    hf_ker_L := hf_ker_L
    hf_ker_R := hf_ker_R
    hG_eq := fun l hl s hs_m i j => by
      have hdom := hrect_sub_dom (show (l, s) ∈ Ioo (-sp.ε_l) (sp.l₀ + sp.ε_l) ×ˢ Ioo (-hm'.ε) (hm.L_H + hm'.ε) from ⟨hl, hs_m⟩)
      have hfa := sp.hfa_glob l hl s ⟨hs_m.1.le, hs_m.2.le⟩
      have hfC := sp.hfC_glob l hl s ⟨hs_m.1.le, hs_m.2.le⟩
      exact glued_metricGN_eq S hm sp.hl_dom_pos sp.hl_dom hdom.1 hdom.2 rfl (hF_mul l hdom.1 s hdom.2)
        (hhs_mul l hdom.1 s hdom.2) (by rw [congrFun hfa 0]; exact hfa_mul 0 l hdom.1 s hdom.2)
        (by rw [congrFun hfa 1]; exact hfa_mul 1 l hdom.1 s hdom.2)
        (congrFun hfC 0) (congrFun hfC 1) (sp.hβ_def l s) i j
    hpar_all := fun l hl t ht => by
      have hl_d : l ∈ Ioo (-sp.l_dom) sp.l_dom :=
        ⟨by linarith [hl.1, sp.hεl_lt_unif, sp.hl_unif_lt],
         by linarith [hl.2, sp.hl₀_plus_lt_unif, sp.hl_unif_lt]⟩
      have hp := sp.haC_par l hl t ht
      exact glued_parities_all S hm sp.hl_dom_pos sp.hl_dom sp.hβ_def hl_d ht hp.1.1 hp.1.2 hp.2.1 hp.2.2
    σ_ext := σ_ext
    hσ_eq_det := hσ_eq_det
    hσ_sm := hσ_sm
    hσ_left_pos := hσ_left_pos
    hσ_right_neg := hσ_right_neg }⟩

/-- 5D pure-vacuum Einstein equations `ricci5 (metricGN_of ...) (l, s) i j = 0` on the open
exterior collar `(0, d.l₀) × (0, hm.L_H)`. -/
private theorem gluedCollar_vacuum (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    {hm : HorizonMeridianData S vL vR} (d : GluedCollarData S hm)
    (l : ℝ) (hl : l ∈ Ioo 0 d.l₀) (s : ℝ) (hs : s ∈ Ioo 0 hm.L_H) (i j : Slot5) :
    ricci5 (metricGN_of d.F d.hs d.a d.C d.β d.f) (l, s) i j = 0 := by
  let hm' := hm.shrinkEps
  have hε'_pos : 0 < hm'.ε := hm'.ε_pos
  have hε'_lt : hm'.ε < hm.ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hm.ε_pos)
  have hrect_sub_dom : (Ioo (-d.ε_l) (d.l₀ + d.ε_l) ×ˢ Ioo (-hm'.ε) (hm.L_H + hm'.ε)) ⊆
      (Ioo (-d.l_dom) d.l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε)) := fun p hp =>
    ⟨⟨by linarith [hp.1.1, d.hεl_lt_unif, d.hl_unif_lt],
      by linarith [hp.1.2, d.hl₀_plus_lt_unif, d.hl_unif_lt]⟩,
     ⟨by linarith [hp.2.1, hε'_lt], by linarith [hp.2.2, hε'_lt]⟩⟩
  let metricGN_fn := metricGN_of d.F d.hs d.a d.C d.β d.f
  let Ω : Set Coord5 := {y : Coord5 | y 1 ∈ Ioo (-d.ε_l) (d.l₀ + d.ε_l) ∧ y 2 ∈ Ioo (-hm'.ε) (hm.L_H + hm'.ε)}
  have hΩ_open : IsOpen Ω :=
    (isOpen_Ioo.preimage (continuous_apply (1 : Fin 5))).inter
      (isOpen_Ioo.preimage (continuous_apply (2 : Fin 5)))
  have hF_sm_Ω : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ (gaussianNullMap S (collarSec S hm)) Ω :=
    (gaussianNullMap_collarSec_smooth S hm d.hl_dom).mono fun y hy =>
      hrect_sub_dom (show (y 1, y 2) ∈ Ioo (-d.ε_l) (d.l₀ + d.ε_l) ×ˢ Ioo (-hm'.ε) (hm.L_H + hm'.ε) from ⟨hy.1, hy.2⟩)
  have hx₀_Ω : (![0, l, s, 0, 0] : Coord5) ∈ Ω :=
    show l ∈ Ioo (-d.ε_l) (d.l₀ + d.ε_l) ∧ s ∈ Ioo (-hm'.ε) (hm.L_H + hm'.ε) from
      ⟨⟨by linarith [hl.1, d.hεl_pos], by linarith [hl.2, d.hεl_pos]⟩,
       ⟨by linarith [hs.1, hε'_pos], by linarith [hs.2, hε'_pos]⟩⟩
  have hbij_x₀ : Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5)
      (gaussianNullMap S (collarSec S hm)) ![0, l, s, 0, 0]) :=
    collar_diffeo_base S hm d.hl_unif_lt.le d.hl_dom d.hbij_unif
      ⟨by linarith [hl.1, d.hl_unif_pos], by linarith [hl.2, d.hl₀_plus_lt_unif, d.hεl_pos]⟩ hs 0 0 0
  have hG_sm : ∀ a b : Slot5, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => metricGN_fn p a b)
      (Ioo (-d.ε_l) (d.l₀ + d.ε_l) ×ˢ Ioo (-hm'.ε) (hm.L_H + hm'.ε)) := by
    intro a b
    have heq : EqOn (fun p : ℝ × ℝ => metricGN_fn p a b) (fun p => G_raw S hm p.1 p.2 a b)
        (Ioo (-d.ε_l) (d.l₀ + d.ε_l) ×ˢ Ioo (-hm'.ε) (hm.L_H + hm'.ε)) := fun p hp =>
      (d.hG_eq p.1 hp.1 p.2 hp.2 a b).symm
    exact ((G_raw_smooth S hm d.hl_dom a b).mono hrect_sub_dom).congr heq
  have hG_det_open : ∀ p ∈ Ioo 0 d.l₀ ×ˢ Ioo 0 hm.L_H, (metricGN_fn p).det ≠ 0 := by
    intro ⟨l', s'⟩ ⟨hl', hs'⟩
    have hβp : 0 < d.β l' s' := d.hβ_pos l' (Ioo_subset_Icc_self hl') s' (Ioo_subset_Icc_self hs')
    have hfp : 0 < (d.f l' s').det := d.hdetf_pos l' (Ioo_subset_Icc_self hl') s' hs'
    have hsym : d.f l' s' 1 0 = d.f l' s' 0 1 := d.hf_symm l' s'
    intro hdet0
    obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have h1 : w 0 = 0 := by
      have hr := congrFun hw0 1
      simp only [metricGN_fn, metricGN_of, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.of_apply,
        vec5_ofNat_0, vec5_ofNat_1, vec5_ofNat_2, vec5_ofNat_3, vec5_ofNat_4, Pi.zero_apply] at hr
      linarith
    have hw2_zero : w 2 = 0 := by
      have hr2 := congrFun hw0 2
      have hr3 := congrFun hw0 3
      have hr4 := congrFun hw0 4
      simp only [metricGN_fn, metricGN_of, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.of_apply,
        vec5_ofNat_0, vec5_ofNat_1, vec5_ofNat_2, vec5_ofNat_3, vec5_ofNat_4, Pi.zero_apply, h1, hsym] at hr2 hr3 hr4
      have hcomb : d.β l' s' * w 2 = 0 := by
        linear_combination hr2 - d.C l' s' 0 * hr3 - d.C l' s' 1 * hr4
      exact (mul_eq_zero.mp hcomb).resolve_left hβp.ne'
    have hw34 : w 3 = 0 ∧ w 4 = 0 := by
      have hr3 := congrFun hw0 3
      have hr4 := congrFun hw0 4
      simp only [metricGN_fn, metricGN_of, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.of_apply,
        vec5_ofNat_0, vec5_ofNat_1, vec5_ofNat_2, vec5_ofNat_3, vec5_ofNat_4, Pi.zero_apply, h1, hw2_zero, hsym] at hr3 hr4
      have hdetf : d.f l' s' 0 0 * d.f l' s' 1 1 - d.f l' s' 0 1 * d.f l' s' 0 1 ≠ 0 := by
        rw [Matrix.det_fin_two, hsym] at hfp; exact hfp.ne'
      have h3 : (d.f l' s' 0 0 * d.f l' s' 1 1 - d.f l' s' 0 1 * d.f l' s' 0 1) * w 3 = 0 := by
        linear_combination d.f l' s' 1 1 * hr3 - d.f l' s' 0 1 * hr4
      have h4 : (d.f l' s' 0 0 * d.f l' s' 1 1 - d.f l' s' 0 1 * d.f l' s' 0 1) * w 4 = 0 := by
        linear_combination -d.f l' s' 0 1 * hr3 + d.f l' s' 0 0 * hr4
      exact ⟨(mul_eq_zero.mp h3).resolve_left hdetf, (mul_eq_zero.mp h4).resolve_left hdetf⟩
    have hw1 : w 1 = 0 := by
      have hr0 := congrFun hw0 0
      simp only [metricGN_fn, metricGN_of, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.of_apply,
        vec5_ofNat_0, vec5_ofNat_1, vec5_ofNat_2, vec5_ofNat_3, vec5_ofNat_4, Pi.zero_apply,
        h1, hw2_zero, hw34.1, hw34.2] at hr0
      linarith
    apply hw_ne; ext k
    fin_cases k
    · exact h1
    · exact hw1
    · exact hw2_zero
    · exact hw34.1
    · exact hw34.2
  have hΓ_diff : ∀ σ m n : Slot5,
      DifferentiableAt ℝ (fun p : ℝ × ℝ => Coordinate.christoffel rate5 metricGN_fn p σ m n) (l, s) := by
    intro σ m n
    have hopen_ls : (l, s) ∈ Ioo 0 d.l₀ ×ˢ Ioo 0 hm.L_H := ⟨hl, hs⟩
    have hsub_open : (Ioo 0 d.l₀ ×ˢ Ioo 0 hm.L_H) ⊆ (Ioo (-d.ε_l) (d.l₀ + d.ε_l) ×ˢ Ioo (-hm'.ε) (hm.L_H + hm'.ε)) :=
      fun p hp => ⟨⟨by linarith [hp.1.1, d.hεl_pos], by linarith [hp.1.2, d.hεl_pos]⟩,
        ⟨by linarith [hp.2.1, hε'_pos], by linarith [hp.2.2, hε'_pos]⟩⟩
    have hrate_sm : ∀ (k a b : Slot5),
        ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => rate5 k (fun q => metricGN_fn q a b) p) (l, s) := fun k a b => by
      have hsm := (hG_sm a b).mono hsub_open
      fin_cases k
      · exact contDiffAt_const
      · exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
          (hsm.fderiv_of_isOpen (isOpen_Ioo.prod isOpen_Ioo) (m := ∞) (by simp))).contDiffAt
          ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hopen_ls)
      · exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn
          (hsm.fderiv_of_isOpen (isOpen_Ioo.prod isOpen_Ioo) (m := ∞) (by simp))).contDiffAt
          ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hopen_ls)
      · exact contDiffAt_const
      · exact contDiffAt_const
    have hdet_of_sm : ∀ (M : ℝ × ℝ → Matrix Slot5 Slot5 ℝ),
        (∀ r c : Slot5, ContDiffAt ℝ ∞ (fun p => M p r c) (l, s)) →
        ContDiffAt ℝ ∞ (fun p => (M p).det) (l, s) := fun M hM => by
      have hform : (fun p => (M p).det) =
          fun p => ∑ σ : Equiv.Perm Slot5, (Equiv.Perm.sign σ : ℝ) *
            (M p (σ 0) 0 * M p (σ 1) 1 * M p (σ 2) 2 * M p (σ 3) 3 * M p (σ 4) 4) := by
        funext p; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul, Fin.prod_univ_five]
      rw [hform]
      exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul
        (((((hM (σ 0) 0).mul (hM (σ 1) 1)).mul (hM (σ 2) 2)).mul (hM (σ 3) 3)).mul (hM (σ 4) 4))
    have hinv_sm : ∀ a b : Slot5, ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (metricGN_fn p)⁻¹ a b) (l, s) := by
      intro a b
      have hdet_cd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (metricGN_fn p).det) (l, s) :=
        hdet_of_sm metricGN_fn fun r c =>
          (hG_sm r c).contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (hsub_open hopen_ls))
      have hadj_cd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (metricGN_fn p).adjugate a b) (l, s) := by
        have hform : (fun p : ℝ × ℝ => (metricGN_fn p).adjugate a b) =
            fun p => ((metricGN_fn p).updateRow b (Pi.single a 1)).det := by
          funext p; exact Matrix.adjugate_apply (metricGN_fn p) a b
        rw [hform]
        refine hdet_of_sm (fun p => (metricGN_fn p).updateRow b (Pi.single a 1)) fun r c => ?_
        by_cases hr : r = b
        · subst hr
          have hconst : (fun p : ℝ × ℝ => ((metricGN_fn p).updateRow r (Pi.single a 1)) r c) =
              fun _ => (Pi.single a (1 : ℝ) : Slot5 → ℝ) c := by
            funext p; simp [Matrix.updateRow_self]
          rw [hconst]; exact contDiffAt_const
        · have hne : (fun p : ℝ × ℝ => ((metricGN_fn p).updateRow b (Pi.single a 1)) r c) =
              fun p => metricGN_fn p r c := by
            funext p; simp [Matrix.updateRow_ne hr]
          rw [hne]
          exact (hG_sm r c).contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (hsub_open hopen_ls))
      have hform : (fun p : ℝ × ℝ => (metricGN_fn p)⁻¹ a b) =
          fun p => (metricGN_fn p).det⁻¹ * (metricGN_fn p).adjugate a b := by
        funext p; simp [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
      rw [hform]
      exact (hdet_cd.inv (hG_det_open (l, s) hopen_ls)).mul hadj_cd
    unfold Coordinate.christoffel
    have hsum_cd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (1 / 2 : ℝ) * ∑ k : Slot5,
        (metricGN_fn p)⁻¹ σ k *
          (rate5 m (fun q => metricGN_fn q n k) p +
           rate5 n (fun q => metricGN_fn q m k) p -
           rate5 k (fun q => metricGN_fn q m n) p)) (l, s) :=
      contDiffAt_const.mul (ContDiffAt.sum fun k _ =>
        (hinv_sm σ k).mul (((hrate_sm m n k).add (hrate_sm n m k)).sub (hrate_sm k m n)))
    exact hsum_cd.differentiableAt (by simp)
  refine coordinate_ricci5_of_chart S (collarSec S hm) metricGN_fn hΩ_open hF_sm_Ω hx₀_Ω hbij_x₀
    (fun y hy a b => by
      dsimp only [metricGN_fn]
      rw [← d.hG_eq (y 1) hy.1 (y 2) hy.2 a b, ← d.hG_eq (y 1) hy.1 (y 2) hy.2 b a]
      exact G_raw_symm S hm (y 1) (y 2) a b)
    ?_ (fun y hy a b => by
      have hy_dom := hrect_sub_dom (show (y 1, y 2) ∈ Ioo (-d.ε_l) (d.l₀ + d.ε_l) ×ˢ Ioo (-hm'.ε) (hm.L_H + hm'.ε) from ⟨hy.1, hy.2⟩)
      have hpm := gaussianNullMap_metric_eq_G_raw S hm d.hl_dom hy_dom.1 hy_dom.2
        (y 0) (y 3) (y 4) a b
      have hy_eq : (![y 0, y 1, y 2, y 3, y 4] : Coord5) = y := by ext k; fin_cases k <;> rfl
      rw [hy_eq] at hpm
      exact hpm.trans (d.hG_eq (y 1) hy.1 (y 2) hy.2 a b))
    ?_ hΓ_diff i j
  · have hpre : ∀ᶠ y : Coord5 in 𝓝 ![0, l, s, 0, 0], (y 1, y 2) ∈ Ioo 0 d.l₀ ×ˢ Ioo 0 hm.L_H :=
      ((continuous_apply (1 : Fin 5)).prodMk (continuous_apply (2 : Fin 5))).continuousAt.preimage_mem_nhds
        ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hl, hs⟩)
    filter_upwards [hpre] with y hy; exact hG_det_open (y 1, y 2) hy
  · filter_upwards [hΩ_open.mem_nhds hx₀_Ω] with y hy a b
    exact ((hG_sm a b).contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hy)).differentiableAt (by simp)

private def buildSmoothGaussianNullCollar (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hvL : PrimitiveLatticeVec vL) (hm : HorizonMeridianData S vL vR)
    (d : GluedCollarData S hm) : SmoothGaussianNullCollar :=
  let hm' := hm.shrinkEps
  have hε'_pos : 0 < hm'.ε := hm'.ε_pos
  have h1D_sm : ∀ (g : ℝ → ℝ → ℝ),
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2)
        (Ioo (-d.ε_l) (d.l₀ + d.ε_l) ×ˢ Ioo (-hm'.ε) (hm.L_H + hm'.ε)) →
      ContDiffOn ℝ ∞ (fun s => g 0 s) (Ioo (-hm'.ε) (hm.L_H + hm'.ε)) := fun g hg =>
    hg.comp (contDiffOn_const.prodMk contDiffOn_id) fun s hs => ⟨⟨by linarith [d.hεl_pos], by linarith [d.hl₀_pos, d.hεl_pos]⟩, hs⟩
  have hhs0_sm := h1D_sm d.hs d.hhs_sm
  have hβ0_sm := h1D_sm d.β d.hβ_sm
  have hf0_sm : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun s => d.f 0 s i j) (Ioo (-hm'.ε) (hm.L_H + hm'.ε)) :=
    fun i j => h1D_sm (fun l s => d.f l s i j) (d.hf_sm i j)
  { l₀ := d.l₀
    L := hm.L_H
    l₀_pos := d.hl₀_pos
    L_pos := hm.L_H_pos
    F := d.F
    hs := d.hs
    a := d.a
    β := d.β
    C := d.C
    f := d.f
    f_symm := d.hf_symm
    C_horizon := fun s hs => d.hC_hor s ⟨by linarith [hs.1, hε'_pos], by linarith [hs.2, hε'_pos]⟩
    β_pos := d.hβ_pos
    f00_pos := fun s hs => by
      have hs_d : s ∈ Ioo (-hm.ε) (hm.L_H + hm.ε) := ⟨by linarith [hs.1, hm.ε_pos], by linarith [hs.2, hm.ε_pos]⟩
      have h0_d : (0 : ℝ) ∈ Ioo (-d.l_dom) d.l_dom := ⟨by linarith [d.hl_dom_pos], d.hl_dom_pos⟩
      have hbv := gaussianNullMap_basis_vectors S hm d.hl_dom h0_d hs_d
      have hne : ΦH₁ S (hm.γ s) ≠ 0 := by
        intro h0
        have hc := hm.s_open_regular (hm.γ s) (by rw [hm.s_γ s (Ioo_subset_Icc_self hs)]; exact hs) ![1, 0]
          (by
            have h := congrArg (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb (hm.γ s)) h0
            rw [mfderiv_horizonEmb_ΦH₁, map_zero] at h
            simp [h])
        have h1 := congrFun hc 0; simp at h1
      have hgp := gH_pos S (hm.γ s) hne
      have hgp' : 0 < S.g.form (S.horizonEmb (hm.γ s))
          (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb (hm.γ s) (ΦH₁ S (hm.γ s)))
          (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb (hm.γ s) (ΦH₁ S (hm.γ s))) := hgp
      rw [mfderiv_horizonEmb_ΦH₁] at hgp'
      rw [d.hf_def]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, G_raw, hbv.2.2.2.1]
      rw [collarSec_horizon S hm s]
      exact hgp'
    detf_pos_open := d.hdetf_pos
    detf_axis_left := d.hdetf_L
    detf_axis_right := d.hdetf_R
    collapsing_pole := by
      refine ⟨(vL.1 : ℝ), (vL.2 : ℝ), ?_, ?_⟩
      · by_contra h; push Not at h
        have h1 : vL.1 = 0 := by exact_mod_cast h.1
        have h2 : vL.2 = 0 := by exact_mod_cast h.2
        have hg : Int.gcd vL.1 vL.2 = 1 := hvL
        rw [h1, h2] at hg; norm_num at hg
      · have hk := d.hf_ker_L 0 ⟨le_rfl, d.hl₀_pos.le⟩
        have hk0 : d.f 0 0 0 0 * (vL.1 : ℝ) + d.f 0 0 0 1 * (vL.2 : ℝ) = 0 := by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hk 0
        have hk1 : d.f 0 0 1 0 * (vL.1 : ℝ) + d.f 0 0 1 1 * (vL.2 : ℝ) = 0 := by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hk 1
        rw [d.hf_symm] at hk1
        linear_combination (vL.1 : ℝ) * hk0 + (vL.2 : ℝ) * hk1
    F_cont := d.hF_sm.continuousOn.mono fun p hp =>
      ⟨⟨by linarith [hp.1.1, d.hεl_pos], by linarith [hp.1.2, d.hεl_pos]⟩,
       ⟨by linarith [hp.2.1, hε'_pos], by linarith [hp.2.2, hε'_pos]⟩⟩
    hs_cont := d.hhs_sm.continuousOn.mono fun p hp =>
      ⟨⟨by linarith [hp.1.1, d.hεl_pos], by linarith [hp.1.2, d.hεl_pos]⟩,
       ⟨by linarith [hp.2.1, hε'_pos], by linarith [hp.2.2, hε'_pos]⟩⟩
    a_cont := fun i => (d.ha_sm i).continuousOn.mono fun p hp =>
      ⟨⟨by linarith [hp.1.1, d.hεl_pos], by linarith [hp.1.2, d.hεl_pos]⟩,
       ⟨by linarith [hp.2.1, hε'_pos], by linarith [hp.2.2, hε'_pos]⟩⟩
    β_cont := d.hβ_sm.continuousOn.mono fun p hp =>
      ⟨⟨by linarith [hp.1.1, d.hεl_pos], by linarith [hp.1.2, d.hεl_pos]⟩,
       ⟨by linarith [hp.2.1, hε'_pos], by linarith [hp.2.2, hε'_pos]⟩⟩
    C_cont := fun i => (d.hC_sm i).continuousOn.mono fun p hp =>
      ⟨⟨by linarith [hp.1.1, d.hεl_pos], by linarith [hp.1.2, d.hεl_pos]⟩,
       ⟨by linarith [hp.2.1, hε'_pos], by linarith [hp.2.2, hε'_pos]⟩⟩
    f_cont := by
      rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
      exact (d.hf_sm i j).continuousOn.mono fun p hp =>
        ⟨⟨by linarith [hp.1.1, d.hεl_pos], by linarith [hp.1.2, d.hεl_pos]⟩,
         ⟨by linarith [hp.2.1, hε'_pos], by linarith [hp.2.2, hε'_pos]⟩⟩
    F_c2 := fun l hl s hs => (d.hF_sm.contDiffAt
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨by linarith [hl.1, d.hεl_pos], by linarith [hl.2, d.hεl_pos]⟩,
        ⟨by linarith [hs.1, hε'_pos], by linarith [hs.2, hε'_pos]⟩⟩)).of_le (by simp)
    hs_c2 := fun l hl s hs => (d.hhs_sm.contDiffAt
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨by linarith [hl.1, d.hεl_pos], by linarith [hl.2, d.hεl_pos]⟩,
        ⟨by linarith [hs.1, hε'_pos], by linarith [hs.2, hε'_pos]⟩⟩)).of_le (by simp)
    a_c2 := fun i l hl s hs => ((d.ha_sm i).contDiffAt
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨by linarith [hl.1, d.hεl_pos], by linarith [hl.2, d.hεl_pos]⟩,
        ⟨by linarith [hs.1, hε'_pos], by linarith [hs.2, hε'_pos]⟩⟩)).of_le (by simp)
    β_c2 := fun l hl s hs => (d.hβ_sm.contDiffAt
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨by linarith [hl.1, d.hεl_pos], by linarith [hl.2, d.hεl_pos]⟩,
        ⟨by linarith [hs.1, hε'_pos], by linarith [hs.2, hε'_pos]⟩⟩)).of_le (by simp)
    C_c2 := fun i l hl s hs => ((d.hC_sm i).contDiffAt
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨by linarith [hl.1, d.hεl_pos], by linarith [hl.2, d.hεl_pos]⟩,
        ⟨by linarith [hs.1, hε'_pos], by linarith [hs.2, hε'_pos]⟩⟩)).of_le (by simp)
    f_c2 := fun i j l hl s hs => ((d.hf_sm i j).contDiffAt
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨by linarith [hl.1, d.hεl_pos], by linarith [hl.2, d.hεl_pos]⟩,
        ⟨by linarith [hs.1, hε'_pos], by linarith [hs.2, hε'_pos]⟩⟩)).of_le (by simp)
    hs0_left := by
      have h := (d.hpar_all 0 ⟨by linarith [d.hεl_pos], by linarith [d.hl₀_pos, d.hεl_pos]⟩ 0
        (by simpa using hε'_pos)).1.2.1
      simp only [neg_zero] at h; linarith
    hs0_right := by
      have h := (d.hpar_all 0 ⟨by linarith [d.hεl_pos], by linarith [d.hl₀_pos, d.hεl_pos]⟩ 0
        (by simpa using hε'_pos)).2.2.1
      simp only [add_zero, sub_zero] at h; linarith
    hs0' := deriv (fun t => d.hs 0 t)
    hs0_deriv := fun s hs => ((hhs0_sm.contDiffAt
      (isOpen_Ioo.mem_nhds ⟨by linarith [hs.1, hε'_pos], by linarith [hs.2, hε'_pos]⟩)).differentiableAt
      (by simp)).hasDerivAt.hasDerivWithinAt
    hs0'_cont := ((hhs0_sm.deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)).continuousOn).mono fun s hs =>
      ⟨by linarith [hs.1, hε'_pos], by linarith [hs.2, hε'_pos]⟩
    β0' := deriv (fun t => d.β 0 t)
    β0_deriv := fun s hs => ((hβ0_sm.contDiffAt
      (isOpen_Ioo.mem_nhds ⟨by linarith [hs.1, hε'_pos], by linarith [hs.2, hε'_pos]⟩)).differentiableAt
      (by simp)).hasDerivAt.hasDerivWithinAt
    β0'_cont := ((hβ0_sm.deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)).continuousOn).mono fun s hs =>
      ⟨by linarith [hs.1, hε'_pos], by linarith [hs.2, hε'_pos]⟩
    f0' := fun i j => deriv (fun t => d.f 0 t i j)
    f0'' := fun i j => deriv (deriv (fun t => d.f 0 t i j))
    f0_deriv := fun i j s hs => (((hf0_sm i j).contDiffAt
      (isOpen_Ioo.mem_nhds ⟨by linarith [hs.1, hε'_pos], by linarith [hs.2, hε'_pos]⟩)).differentiableAt
      (by simp)).hasDerivAt.hasDerivWithinAt
    f0'_deriv := fun i j s hs => ((((hf0_sm i j).deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)).contDiffAt
      (isOpen_Ioo.mem_nhds ⟨by linarith [hs.1, hε'_pos], by linarith [hs.2, hε'_pos]⟩)).differentiableAt
      (by simp)).hasDerivAt.hasDerivWithinAt
    f0'_cont := fun i j => (((hf0_sm i j).deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)).continuousOn).mono
      fun s hs => ⟨by linarith [hs.1, hε'_pos], by linarith [hs.2, hε'_pos]⟩
    f0''_cont := fun i j => ((((hf0_sm i j).deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)).deriv_of_isOpen
      isOpen_Ioo (m := ∞) (by simp)).continuousOn).mono fun s hs =>
      ⟨by linarith [hs.1, hε'_pos], by linarith [hs.2, hε'_pos]⟩
    f0'_left := fun i j => by
      have hd : HasDerivAt (fun t => d.f 0 t i j) (deriv (fun t => d.f 0 t i j) 0) 0 :=
        ((hf0_sm i j).contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith [hm.L_H_pos]⟩)).differentiableAt
          (by simp) |>.hasDerivAt
      have hd0 : HasDerivAt (fun t => d.f 0 t i j) (deriv (fun t => d.f 0 t i j) 0) (-0) := by
        simpa only [neg_zero] using hd
      have hd_neg := hd0.comp (0 : ℝ) (hasDerivAt_id' (0 : ℝ)).fun_neg
      have hev : ((fun t => d.f 0 t i j) ∘ fun t : ℝ => -t) =ᶠ[𝓝 (0 : ℝ)] fun t => d.f 0 t i j := by
        filter_upwards [(isOpen_Ioo (a := -hm'.ε) (b := hm'.ε)).mem_nhds ⟨by linarith, hε'_pos⟩] with t ht
        have hp := (d.hpar_all 0 ⟨by linarith [d.hεl_pos], by linarith [d.hl₀_pos, d.hεl_pos]⟩ t
          (abs_lt.mpr ht)).1.2.2.2.2.2
        exact congrFun (congrFun hp i) j
      have heq := (hd_neg.congr_of_eventuallyEq hev.symm).unique hd
      linarith
    f0'_right := fun i j => by
      have hd : HasDerivAt (fun t => d.f 0 t i j) (deriv (fun t => d.f 0 t i j) hm.L_H) hm.L_H :=
        ((hf0_sm i j).contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [hm.L_H_pos], by linarith⟩)).differentiableAt
          (by simp) |>.hasDerivAt
      have hdp0 : HasDerivAt (fun t => d.f 0 t i j) (deriv (fun t => d.f 0 t i j) hm.L_H) (hm.L_H + 0) := by
        simpa only [add_zero] using hd
      have hdm0 : HasDerivAt (fun t => d.f 0 t i j) (deriv (fun t => d.f 0 t i j) hm.L_H) (hm.L_H - 0) := by
        simpa only [sub_zero] using hd
      have hd_p := hdp0.comp (0 : ℝ) ((hasDerivAt_const (0 : ℝ) hm.L_H).fun_add (hasDerivAt_id' (0 : ℝ)))
      have hd_m := hdm0.comp (0 : ℝ) ((hasDerivAt_const (0 : ℝ) hm.L_H).fun_sub (hasDerivAt_id' (0 : ℝ)))
      have hev : ((fun t => d.f 0 t i j) ∘ fun t : ℝ => hm.L_H + t) =ᶠ[𝓝 (0 : ℝ)]
          ((fun t => d.f 0 t i j) ∘ fun t : ℝ => hm.L_H - t) := by
        filter_upwards [(isOpen_Ioo (a := -hm'.ε) (b := hm'.ε)).mem_nhds ⟨by linarith, hε'_pos⟩] with t ht
        have hp := (d.hpar_all 0 ⟨by linarith [d.hεl_pos], by linarith [d.hl₀_pos, d.hεl_pos]⟩ t
          (abs_lt.mpr ht)).2.2.2.2.2.2
        exact congrFun (congrFun hp i) j
      have heq := (hd_p.congr_of_eventuallyEq hev.symm).unique hd_m
      linarith
    sqrtDetf0' := deriv d.σ_ext
    sqrtDetf0_deriv := fun s hs =>
      (((d.hσ_sm.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [hs.1, hε'_pos], by linarith [hs.2, hε'_pos]⟩)).differentiableAt
        (by simp)).hasDerivAt.hasDerivWithinAt).congr (fun t ht => (d.hσ_eq_det t ht).symm) (d.hσ_eq_det s hs).symm
    sqrtDetf0'_cont := ((d.hσ_sm.deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)).continuousOn).mono fun s hs =>
      ⟨by linarith [hs.1, hε'_pos], by linarith [hs.2, hε'_pos]⟩
    sqrtDetf0'_left_pos := d.hσ_left_pos
    sqrtDetf0'_right_neg := d.hσ_right_neg
    vacuum := gluedCollar_vacuum S d }

private theorem gluedCollar_gram (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hvL : PrimitiveLatticeVec vL) (hm : HorizonMeridianData S vL vR)
    (d : GluedCollarData S hm)
    {l : ℝ} (hl : l ∈ Icc 0 d.l₀) {s : ℝ} (hs : s ∈ Icc 0 hm.L_H) :
    let BΩ : Mat := !![1, 0, 0; S.Ω₁, 1, 0; S.Ω₂, 0, 1]
    let gn := buildSmoothGaussianNullCollar S hvL hm d
    BΩᵀ * S.killingGram (collarSec S hm l s) * BΩ =
      corotatingGram (fun i => l * gn.a l s i) (l ^ 2 * gn.D l s) (gn.f l s) := by
  dsimp only
  let hm' := hm.shrinkEps
  have hε'_pos : 0 < hm'.ε := hm'.ε_pos
  have hε'_lt : hm'.ε < hm.ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hm.ε_pos)
  have hl_rect : l ∈ Ioo (-d.ε_l) (d.l₀ + d.ε_l) := ⟨by linarith [hl.1, d.hεl_pos], by linarith [hl.2, d.hεl_pos]⟩
  have hs_rect : s ∈ Ioo (-hm'.ε) (hm.L_H + hm'.ε) := ⟨by linarith [hs.1, hε'_pos], by linarith [hs.2, hε'_pos]⟩
  have hl_d : l ∈ Ioo (-d.l_dom) d.l_dom :=
    ⟨by linarith [hl_rect.1, d.hεl_lt_unif, d.hl_unif_lt],
     by linarith [hl_rect.2, d.hl₀_plus_lt_unif, d.hl_unif_lt]⟩
  have hs_d : s ∈ Ioo (-hm.ε) (hm.L_H + hm.ε) := ⟨by linarith [hs_rect.1, hε'_lt], by linarith [hs_rect.2, hε'_lt]⟩
  have hbv := gaussianNullMap_basis_vectors S hm d.hl_dom hl_d hs_d
  let p := collarSec S hm l s
  have hK_eq : S.horizon.generator p = S.T p + S.Ω₁ • S.Φ₁ p + S.Ω₂ • S.Φ₂ p := S.horizon_generator_eq p
  have hG00 : G_raw S hm l s 0 0 = S.g.form p (S.horizon.generator p) (S.horizon.generator p) := by
    simp [G_raw, hbv.1, p]
  have hG03 : G_raw S hm l s 0 3 = S.g.form p (S.horizon.generator p) (S.Φ₁ p) := by
    simp [G_raw, hbv.1, hbv.2.2.2.1, p]
  have hG04 : G_raw S hm l s 0 4 = S.g.form p (S.horizon.generator p) (S.Φ₂ p) := by
    simp [G_raw, hbv.1, hbv.2.2.2.2, p]
  have hG33 : G_raw S hm l s 3 3 = S.g.form p (S.Φ₁ p) (S.Φ₁ p) := by
    simp [G_raw, hbv.2.2.2.1, p]
  have hG34 : G_raw S hm l s 3 4 = S.g.form p (S.Φ₁ p) (S.Φ₂ p) := by
    simp [G_raw, hbv.2.2.2.1, hbv.2.2.2.2, p]
  have hG43 : G_raw S hm l s 4 3 = S.g.form p (S.Φ₂ p) (S.Φ₁ p) := by
    simp [G_raw, hbv.2.2.2.1, hbv.2.2.2.2, p]
  have hG44 : G_raw S hm l s 4 4 = S.g.form p (S.Φ₂ p) (S.Φ₂ p) := by
    simp [G_raw, hbv.2.2.2.2, p]
  have h00_m := d.hG_eq l hl_rect s hs_rect 0 0
  have h03_m := d.hG_eq l hl_rect s hs_rect 0 3
  have h04_m := d.hG_eq l hl_rect s hs_rect 0 4
  have hsym_g : ∀ u v, S.g.form p u v = S.g.form p v u := S.g.symmetric p
  have hf_eq := d.hf_def l s
  simp only [metricGN_of, hf_eq, Matrix.of_apply, vec5_ofNat_3, vec5_ofNat_4,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h00_m h03_m h04_m
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [SmoothVacuumBlackHoleExterior.killingGram, corotatingGram, SmoothGaussianNullCollar.D,
      buildSmoothGaussianNullCollar, hf_eq, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fin.sum_univ_three, vec3_0, vec3_1, vec3_2, vec3_ofNat_2,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · have hbil : S.g.form p (S.horizon.generator p) (S.horizon.generator p) =
        S.g.form p (S.T p) (S.T p) + 2 * S.Ω₁ * S.g.form p (S.T p) (S.Φ₁ p) +
        2 * S.Ω₂ * S.g.form p (S.T p) (S.Φ₂ p) + S.Ω₁ ^ 2 * S.g.form p (S.Φ₁ p) (S.Φ₁ p) +
        2 * S.Ω₁ * S.Ω₂ * S.g.form p (S.Φ₁ p) (S.Φ₂ p) + S.Ω₂ ^ 2 * S.g.form p (S.Φ₂ p) (S.Φ₂ p) := by
      rw [hK_eq]
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
      rw [hsym_g (S.Φ₁ p) (S.T p), hsym_g (S.Φ₂ p) (S.T p), hsym_g (S.Φ₂ p) (S.Φ₁ p)]; ring
    rw [hsym_g (S.Φ₁ p) (S.T p), hsym_g (S.Φ₂ p) (S.T p), hsym_g (S.Φ₂ p) (S.Φ₁ p)]
    linear_combination -hbil - hG00 + h00_m
  · have hbil : S.g.form p (S.horizon.generator p) (S.Φ₁ p) =
        S.g.form p (S.T p) (S.Φ₁ p) + S.Ω₁ * S.g.form p (S.Φ₁ p) (S.Φ₁ p) +
        S.Ω₂ * S.g.form p (S.Φ₂ p) (S.Φ₁ p) := by
      rw [hK_eq]; simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    linear_combination -hbil - hG03 + h03_m
  · have hbil : S.g.form p (S.horizon.generator p) (S.Φ₂ p) =
        S.g.form p (S.T p) (S.Φ₂ p) + S.Ω₁ * S.g.form p (S.Φ₁ p) (S.Φ₂ p) +
        S.Ω₂ * S.g.form p (S.Φ₂ p) (S.Φ₂ p) := by
      rw [hK_eq]; simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    linear_combination -hbil - hG04 + h04_m
  · have hbil : S.g.form p (S.horizon.generator p) (S.Φ₁ p) =
        S.g.form p (S.Φ₁ p) (S.T p) + S.Ω₁ * S.g.form p (S.Φ₁ p) (S.Φ₁ p) +
        S.Ω₂ * S.g.form p (S.Φ₁ p) (S.Φ₂ p) := by
      rw [hK_eq]; simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
      rw [hsym_g (S.T p) (S.Φ₁ p), hsym_g (S.Φ₂ p) (S.Φ₁ p)]
    linear_combination -hbil - hG03 + h03_m
  · linear_combination -hG33
  · linear_combination -hG34
  · have hbil : S.g.form p (S.horizon.generator p) (S.Φ₂ p) =
        S.g.form p (S.Φ₂ p) (S.T p) + S.Ω₁ * S.g.form p (S.Φ₂ p) (S.Φ₁ p) +
        S.Ω₂ * S.g.form p (S.Φ₂ p) (S.Φ₂ p) := by
      rw [hK_eq]; simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
      rw [hsym_g (S.T p) (S.Φ₂ p), hsym_g (S.Φ₁ p) (S.Φ₂ p)]
    linear_combination -hbil - hG04 + h04_m
  · linear_combination -hG43
  · linear_combination -hG44

/-- Unconditional existence of the smooth circular 5D Gaussian-null collar `DegenerateCollarData`
around a degenerate (`S.κ = 0`) horizon cross-section with shrunk meridian collar `hm.shrinkEps`. -/
theorem degenerateCollarData_exists (S : SmoothVacuumBlackHoleExterior) {vL vR : ℤ × ℤ}
    (hvL : PrimitiveLatticeVec vL) (hvR : PrimitiveLatticeVec vR)
    (hm : HorizonMeridianData S vL vR) (hκ : S.κ = 0) :
    Nonempty (DegenerateCollarData S vL vR hm.shrinkEps) := by
  obtain ⟨d⟩ := gluedCollarData_exists S hvL hvR hm hκ
  let hm' := hm.shrinkEps
  have hε'_pos : 0 < hm'.ε := hm'.ε_pos
  have hε'_lt : hm'.ε < hm.ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hm.ε_pos)
  have hrect_sub_dom : (Ioo (-d.ε_l) (d.l₀ + d.ε_l) ×ˢ Ioo (-hm'.ε) (hm.L_H + hm'.ε)) ⊆
      (Ioo (-d.l_dom) d.l_dom ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε)) := fun p hp =>
    ⟨⟨by linarith [hp.1.1, d.hεl_lt_unif, d.hl_unif_lt],
      by linarith [hp.1.2, d.hl₀_plus_lt_unif, d.hl_unif_lt]⟩,
     ⟨by linarith [hp.2.1, hε'_lt], by linarith [hp.2.2, hε'_lt]⟩⟩
  have hreg_l0 : ∀ l ∈ Ioo 0 d.l₀, ∀ s ∈ Icc 0 hm'.L_H,
      collarSec S hm l s ∈ regularExterior S ↔ s ∈ Ioo 0 hm'.L_H := fun l hl s hs =>
    collarSec_regular_iff_base S hvL hvR hm d.hl_unif_lt.le d.hl_dom d.hext_unif d.hbij_unif
      ⟨hl.1, by linarith [hl.2, d.hl₀_plus_lt_unif, d.hεl_pos]⟩ hs
  have hsc_poles := sliceCollar_pole_base S hvL hvR hm d.hl_dom_pos d.hl₀_pos
    (by linarith [d.hl₀_plus_lt_unif, d.hεl_pos, d.hl_unif_lt]) d.hl_dom hreg_l0
  refine ⟨{
    gn := buildSmoothGaussianNullCollar S hvL hm d
    gn_L := rfl
    ε_l := d.ε_l
    ε_l_pos := d.hεl_pos
    F_smooth := d.hF_sm
    hs_smooth := d.hhs_sm
    a_smooth := d.ha_sm
    β_smooth := d.hβ_sm
    C_smooth := d.hC_sm
    f_smooth := d.hf_sm
    gn_parity_left := fun l hl t ht => (d.hpar_all l hl t ht).1
    gn_parity_right := fun l hl t ht => (d.hpar_all l hl t ht).2
    f_kernel_left := d.hf_ker_L
    f_kernel_right := d.hf_ker_R
    collarSec := collarSec S hm
    collarSec_smooth := (collarSec_smooth S hm d.hl_dom).mono hrect_sub_dom
    collarSec_horizon := fun s _ => collarSec_horizon S hm s
    collarSec_mem_exterior := fun l hl s _ =>
      d.hext_unif 0 l ⟨hl.1, by
        have hl2 : l ≤ d.l₀ := hl.2
        linarith [hl2, d.hl₀_plus_lt_unif, d.hεl_pos]⟩ (hm.γ s)
    collarSec_regular_iff := fun l hl s hs =>
      collarSec_regular_iff_base S hvL hvR hm d.hl_unif_lt.le d.hl_dom d.hext_unif d.hbij_unif
        ⟨hl.1, by
          have hl2 : l ≤ d.l₀ := hl.2
          linarith [hl2, d.hl₀_plus_lt_unif, d.hεl_pos]⟩ hs
    collarSec_reflect_left := fun l hl t ht =>
      collarSec_reflect_left S hm d.hl_dom
        (hrect_sub_dom (show (l, (0 : ℝ)) ∈ Ioo (-d.ε_l) (d.l₀ + d.ε_l) ×ˢ Ioo (-hm'.ε) (hm.L_H + hm'.ε) from
          ⟨hl, ⟨by linarith [hε'_pos], by linarith [hm.L_H_pos, hε'_pos]⟩⟩)).1
        (lt_trans ht hε'_lt)
    collarSec_reflect_right := fun l hl t ht =>
      collarSec_reflect_right S hm d.hl_dom
        (hrect_sub_dom (show (l, (0 : ℝ)) ∈ Ioo (-d.ε_l) (d.l₀ + d.ε_l) ×ˢ Ioo (-hm'.ε) (hm.L_H + hm'.ε) from
          ⟨hl, ⟨by linarith [hε'_pos], by linarith [hm.L_H_pos, hε'_pos]⟩⟩)).1
        (lt_trans ht hε'_lt)
    collar_metric := fun l hl s hs v φ₁ φ₂ i j =>
      (gaussianNullMap_metric_eq_G_raw S hm d.hl_dom
        (hrect_sub_dom (show (l, s) ∈ Ioo (-d.ε_l) (d.l₀ + d.ε_l) ×ˢ Ioo (-hm'.ε) (hm.L_H + hm'.ε) from ⟨hl, hs⟩)).1
        (hrect_sub_dom (show (l, s) ∈ Ioo (-d.ε_l) (d.l₀ + d.ε_l) ×ˢ Ioo (-hm'.ε) (hm.L_H + hm'.ε) from ⟨hl, hs⟩)).2 v φ₁ φ₂ i j).trans (d.hG_eq l hl s hs i j)
    collar_diffeo := fun l hl s hs v φ₁ φ₂ =>
      collar_diffeo_base S hm d.hl_unif_lt.le d.hl_dom d.hbij_unif
        ⟨by linarith [hl.1, d.hεl_lt_unif], by
          have hl2 : l < d.l₀ + d.ε_l := hl.2
          linarith [hl2, d.hl₀_plus_lt_unif]⟩ hs v φ₁ φ₂
    collar_gram := fun l hl s hs => gluedCollar_gram S hvL hm d hl hs
    collar_nhds := fun q δ_l hδl δ_s hδs =>
      collar_nhds_base S hm d.hl_dom_pos d.hl₀_pos d.hl_dom q hδl hδs
    sliceCollar_pole_left := hsc_poles.1
    sliceCollar_pole_right := hsc_poles.2 }⟩

end DegenerateCollarAssembly

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold
