module

public import TruthMines.Results.AsymptoticallyKasnerInextendibility.AnisotropicHornSeparation
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Slice-Velocity Blow-Up Obstruction, Global Non-Compact `C⁰`-Inextendibility, and Fournodavlos–Luk Reductions

This module completes the contradiction argument for local and global `C⁰`-inextendibility of
inhomogeneous, sub-ballistic asymptotically Kasner-like and Fournodavlos–Luk `(1.4)`–`(1.5)`
spacetimes:

1. **Pointwise 1D Implicit-Graph Slice-Velocity Obstruction (`kasnerCrushingFutureBoundary4_eq_empty`):**
   Combining `exists_firstExitBoxGraph4` and `exists_collarCylinder_in_underGraph4`, every point
   `p_ext ∈ kasnerCrushingFutureBoundary4 g T C g_ext ι` admits a small collar cylinder
   `(0, τ_cyl] × closedBall x_center δ_cyl` mapped under `G.c_al ∘ ι` into the open under-graph
   region `{-G.h₀ / 5 < y₀ < G.f(z)}` (contained in `Ω = {-G.h₀ / 4 < y₀ < G.f(z), ‖z‖ < G.r_sp}`).
   Along the straight spatial chord `z_line` connecting the `G.c_al`-images of `(ε, x_center - δ_x e₀)`
   and `(ε, x_center + δ_x e₀)` (`0 < ε ≪ τ_cyl`), strict monotonicity of `y₀ ↦ τ(y₀, z)` yields a
   `C¹` implicit level-set curve `s ↦ (φ s, z_line s)` in `Ω` on `{τ = ε}`. By the 1D Mean Value
   Theorem (`exists_deriv_eq_slope`), at some single point `s_star ∈ (0, 1)` the induced tangent
   vector `v_star` has `τ`-velocity `0` and expanding `0`-th spatial collar velocity `2 δ_x`, forcing
   `g(v_star, v_star) ≥ 4 δ_x² B.lam_min ε^{2 B.α_neg_max}` while the `(1 / 500)`-nearly-Minkowski
   boundary chart bounds `g(v_star, v_star) ≤ 2 G.r_sp²`, contradicting `ε^{2 B.α_neg_max} → +∞`
   as `ε → 0⁺` without needing Cauchy hypersurfaces, spatial isometries, or exponent block-commutation.
2. **Global Non-Compact `(0, T₀) × ℝ³` `C⁰`-Inextendibility
   (`not_isFutureC0Extendible4_of_globalAsymptoticallyKasner`):**
   Integrable coordinate speed envelopes (`M_speed`, `M_R ∈ L¹(0, T₀)`) confine every exiting
   future-timelike curve on `(0, T₀) × ℝ³` to a bounded `j_lead`-slab and then extract a finite
   spatial limit `x_star ∈ ℝ³` as `τ ↓ 0`, reducing global future `C⁰`-inextendibility directly to
   `kasnerCrushingFutureBoundary4_eq_empty`.
3. **Specialization to Local and Global `FournodavlosLukCollar4`:**
   Every synchronous non-diagonal `F : FournodavlosLukCollar4 g` with `p₁(x) < p₂(x) < p₃(x) < 1`
   on the Kasner circle satisfies `p₁(x) < 0` and `-1 / 3 ≤ p_i(x)` and canonically induces an
   `AsymptoticallyKasnerCollar4` (`q = 0`, `N = 1`, `A_{ij}(t, x) = a_{ij}(t, x) t^{p_{max} - p_{min}} →
   diag(c₀(x)_{ii})`), yielding both local collar boundary emptiness and global future/past
   `C⁰`-inextendibility on `(0, T₀) × ℝ³`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle MeasureTheory
open scoped Manifold ContDiff Matrix BigOperators Classical

namespace TruthMines.Results.AsymptoticallyKasnerInextendibility

open TruthMines.Core.Geometry.Lorentzian.TimeSpatialCoordinates4 (
  spatialProj4 joinTimeSpatial4 joinTimeSpatial4_zero joinTimeSpatial4_succ
  spatialProj4_joinTimeSpatial4 joinTimeSpatial4_spatialProj4 continuous_joinTimeSpatial4
  joinTimeSpatialCLE4)

open TruthMines.Core.Geometry.Lorentzian

local notation "I₄" => 𝓘(ℝ, Vec4)

/-! ### 1. Elementary 1D Implicit Level-Set Differentiability for Strictly Decreasing Smooth Functions -/

/-- Elementary 1D implicit-function existence, uniqueness, continuity, and differentiability:
if `H : ℝ × ℝ → ℝ` is `C^∞` on an open set `U ⊆ ℝ × ℝ` containing `[y_lo, y_hi(s)) × [0, 1]`
with `∂_y H < 0`, `H(y_lo, s) > ε > 0`, and `lim_{y ↑ y_hi(s)} H(y, s) = 0`, then for every
`s ∈ [0, 1]` there is a unique `φ(s) ∈ (y_lo, y_hi(s))` with `H(φ(s), s) = ε`, `φ` is continuous
on `[0, 1]`, and `φ` is differentiable at every `s ∈ (0, 1)`. -/
lemma exists_implicit_level_curve_hasDerivAt
    {U : Set (ℝ × ℝ)} (_hU_open : IsOpen U)
    {H : ℝ × ℝ → ℝ} (hH_diff : ∀ p ∈ U, ContDiffAt ℝ (⊤ : ℕ∞) H p)
    {y_lo : ℝ} {y_hi : ℝ → ℝ} (hy_hi_cont : ContinuousOn y_hi (Set.Icc (0 : ℝ) 1))
    (hdom_U : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Ico y_lo (y_hi s), (y, s) ∈ U)
    (hlo_lt_hi : ∀ s ∈ Set.Icc (0 : ℝ) 1, y_lo < y_hi s)
    (hderiv_y_neg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Ico y_lo (y_hi s),
      deriv (fun u : ℝ => H (u, s)) y < 0)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hH_lo : ∀ s ∈ Set.Icc (0 : ℝ) 1, ε < H (y_lo, s))
    (hH_tendsto : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun y : ℝ => H (y, s)) (nhdsWithin (y_hi s) (Set.Iio (y_hi s))) (nhds 0)) :
    ∃ φ : ℝ → ℝ,
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        φ s ∈ Set.Ioo y_lo (y_hi s) ∧ H (φ s, s) = ε ∧
        ∀ y ∈ Set.Ico y_lo (y_hi s), H (y, s) = ε → y = φ s) ∧
      ContinuousOn φ (Set.Icc (0 : ℝ) 1) ∧
      ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        ∃ φ' : ℝ, HasDerivAt φ φ' s := by
  have h_strict : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      StrictAntiOn (fun y : ℝ => H (y, s)) (Set.Ico y_lo (y_hi s)) := by
    intro s hs
    refine strictAntiOn_of_deriv_neg (convex_Ico y_lo (y_hi s)) ?_ ?_
    · intro y hy
      exact (ContinuousAt.comp (f := fun y' : ℝ => (y', s))
        (hH_diff (y, s) (hdom_U s hs y hy)).continuousAt
        (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt
    · intro y hy
      exact hderiv_y_neg s hs y (interior_subset hy)
  have h_ex_uniq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∃ y ∈ Set.Ioo y_lo (y_hi s), H (y, s) = ε ∧
        ∀ y' ∈ Set.Ico y_lo (y_hi s), H (y', s) = ε → y' = y := by
    intro s hs
    have hlt_ev : ∀ᶠ y in nhdsWithin (y_hi s) (Set.Iio (y_hi s)), H (y, s) < ε :=
      (hH_tendsto s hs).eventually (isOpen_Iio.mem_nhds hε_pos)
    rw [eventually_nhdsWithin_iff] at hlt_ev
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.eventually_nhds_iff.mp hlt_ev
    let y_r : ℝ := max ((y_lo + y_hi s) / 2) (y_hi s - δ / 2)
    have hy_r_lt : y_r < y_hi s := max_lt (by linarith [hlo_lt_hi s hs]) (by linarith)
    have hy_r_gt : y_lo < y_r := lt_of_lt_of_le (by linarith [hlo_lt_hi s hs]) (le_max_left _ _)
    have hy_r_dist : dist y_r (y_hi s) < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy_r_lt)]
      have : y_hi s - δ / 2 ≤ y_r := le_max_right _ _
      linarith
    have hH_yr : H (y_r, s) < ε := hδ_lt hy_r_dist hy_r_lt
    have hcont_seg : ContinuousOn (fun y : ℝ => H (y, s)) (Set.Icc y_lo y_r) := by
      intro y hy
      exact (ContinuousAt.comp (f := fun y' : ℝ => (y', s))
        (hH_diff (y, s) (hdom_U s hs y ⟨hy.1, hy.2.trans_lt hy_r_lt⟩)).continuousAt
        (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt
    have hmem_ivt : ε ∈ (fun y : ℝ => H (y, s)) '' Set.Icc y_lo y_r :=
      intermediate_value_Icc' hy_r_gt.le hcont_seg ⟨hH_yr.le, (hH_lo s hs).le⟩
    rcases hmem_ivt with ⟨y, hy_Icc, hHy⟩
    have hy_gt : y_lo < y := lt_of_le_of_ne hy_Icc.1 fun heq => by
      rw [← heq] at hHy; exact (hH_lo s hs).ne' hHy
    have hy_lt : y < y_hi s := hy_Icc.2.trans_lt hy_r_lt
    refine ⟨y, ⟨hy_gt, hy_lt⟩, hHy, fun y' hy' hHy' => ?_⟩
    have hanti := h_strict s hs
    rcases lt_trichotomy y' y with hlt | rfl | hgt
    · have := hanti hy' ⟨hy_gt.le, hy_lt⟩ hlt; linarith
    · rfl
    · have := hanti ⟨hy_gt.le, hy_lt⟩ hy' hgt; linarith
  let φ : ℝ → ℝ := fun s => if hs : s ∈ Set.Icc (0 : ℝ) 1 then (h_ex_uniq s hs).choose else y_lo
  have hφ_spec : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      φ s ∈ Set.Ioo y_lo (y_hi s) ∧ H (φ s, s) = ε ∧
      ∀ y ∈ Set.Ico y_lo (y_hi s), H (y, s) = ε → y = φ s := by
    intro s hs
    have hdef : φ s = (h_ex_uniq s hs).choose := by simp only [φ, hs, ↓reduceDIte]
    rw [hdef]
    exact ⟨(h_ex_uniq s hs).choose_spec.1, (h_ex_uniq s hs).choose_spec.2.1,
      (h_ex_uniq s hs).choose_spec.2.2⟩
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) := by
    intro s₀ hs₀
    rw [Metric.continuousWithinAt_iff]
    intro η hη_pos
    obtain ⟨hφ_Ioo, hH_eq0, _⟩ := hφ_spec s₀ hs₀
    let δ_y : ℝ := min (η / 2) (min ((φ s₀ - y_lo) / 2) ((y_hi s₀ - φ s₀) / 2))
    have hδ_y_pos : 0 < δ_y :=
      lt_min (half_pos hη_pos) (lt_min (by linarith [hφ_Ioo.1]) (by linarith [hφ_Ioo.2]))
    have hy_minus_gt : y_lo < φ s₀ - δ_y := by
      have : δ_y ≤ (φ s₀ - y_lo) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [hφ_Ioo.1]
    have hy_plus_lt0 : φ s₀ + δ_y < y_hi s₀ := by
      have : δ_y ≤ (y_hi s₀ - φ s₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith [hφ_Ioo.2]
    have hanti0 := h_strict s₀ hs₀
    have hH_minus_gt : ε < H (φ s₀ - δ_y, s₀) := by
      rw [← hH_eq0]
      exact hanti0 ⟨hy_minus_gt.le, by linarith [hφ_Ioo.2]⟩ ⟨hφ_Ioo.1.le, hφ_Ioo.2⟩ (by linarith)
    have hH_plus_lt : H (φ s₀ + δ_y, s₀) < ε := by
      rw [← hH_eq0]
      exact hanti0 ⟨hφ_Ioo.1.le, hφ_Ioo.2⟩ ⟨by linarith [hφ_Ioo.1], hy_plus_lt0⟩ (by linarith)
    have hc_minus : ContinuousAt (fun s : ℝ => H (φ s₀ - δ_y, s)) s₀ :=
      (hH_diff (φ s₀ - δ_y, s₀)
        (hdom_U s₀ hs₀ _ ⟨hy_minus_gt.le, by linarith [hφ_Ioo.2]⟩)).continuousAt.comp
        (continuous_const.prodMk continuous_id).continuousAt
    have hc_plus : ContinuousAt (fun s : ℝ => H (φ s₀ + δ_y, s)) s₀ :=
      (hH_diff (φ s₀ + δ_y, s₀)
        (hdom_U s₀ hs₀ _ ⟨by linarith [hφ_Ioo.1], hy_plus_lt0⟩)).continuousAt.comp
        (continuous_const.prodMk continuous_id).continuousAt
    have hev_hi : ∀ᶠ s in nhdsWithin s₀ (Set.Icc (0 : ℝ) 1), φ s₀ + δ_y < y_hi s :=
      (hy_hi_cont s₀ hs₀).eventually (isOpen_Ioi.mem_nhds hy_plus_lt0)
    have hev_m : ∀ᶠ s in nhdsWithin s₀ (Set.Icc (0 : ℝ) 1), ε < H (φ s₀ - δ_y, s) :=
      (hc_minus.tendsto.mono_left nhdsWithin_le_nhds).eventually (isOpen_Ioi.mem_nhds hH_minus_gt)
    have hev_p : ∀ᶠ s in nhdsWithin s₀ (Set.Icc (0 : ℝ) 1), H (φ s₀ + δ_y, s) < ε :=
      (hc_plus.tendsto.mono_left nhdsWithin_le_nhds).eventually (isOpen_Iio.mem_nhds hH_plus_lt)
    have hev_all := hev_hi.and (hev_m.and hev_p)
    rw [eventually_nhdsWithin_iff] at hev_all
    obtain ⟨ρ, hρ_pos, hρ_prop⟩ := Metric.eventually_nhds_iff.mp hev_all
    refine ⟨ρ, hρ_pos, fun s hs_Icc hs_dist => ?_⟩
    obtain ⟨hhi_s, hm_s, hp_s⟩ := hρ_prop hs_dist hs_Icc
    obtain ⟨hφs_Ioo, hHs_eq, _⟩ := hφ_spec s hs_Icc
    have hanti_s := h_strict s hs_Icc
    have hgt_m : φ s₀ - δ_y < φ s := by
      by_contra hle; push Not at hle
      have hge := hanti_s.antitoneOn ⟨hφs_Ioo.1.le, hφs_Ioo.2⟩
        ⟨hy_minus_gt.le, by linarith⟩ hle
      linarith
    have hlt_p : φ s < φ s₀ + δ_y := by
      by_contra hge; push Not at hge
      have hle := hanti_s.antitoneOn ⟨by linarith [hy_minus_gt], hhi_s⟩
        ⟨hφs_Ioo.1.le, hφs_Ioo.2⟩ hge
      linarith
    rw [Real.dist_eq, abs_lt]
    have hδ_le_η : δ_y ≤ η / 2 := min_le_left _ _
    exact ⟨by linarith, by linarith⟩
  refine ⟨φ, hφ_spec, hφ_cont, fun s₀ hs₀ => ?_⟩
  have hs₀_Icc : s₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hs₀.1.le, hs₀.2.le⟩
  obtain ⟨hφ0_Ioo, hH0_eq, _⟩ := hφ_spec s₀ hs₀_Icc
  have hp0_U : (φ s₀, s₀) ∈ U := hdom_U s₀ hs₀_Icc (φ s₀) ⟨hφ0_Ioo.1.le, hφ0_Ioo.2⟩
  have hH_fd : HasFDerivAt H (fderiv ℝ H (φ s₀, s₀)) (φ s₀, s₀) :=
    ((hH_diff (φ s₀, s₀) hp0_U).differentiableAt (by simp)).hasFDerivAt
  let L := fderiv ℝ H (φ s₀, s₀)
  let a : ℝ := L (1, 0)
  let b : ℝ := L (0, 1)
  have ha_eq : deriv (fun u : ℝ => H (u, s₀)) (φ s₀) = a := by
    have hcomp := (hH_fd.comp (φ s₀)
      ((hasDerivAt_id (φ s₀)).hasFDerivAt.prodMk
        (hasDerivAt_const (φ s₀) s₀).hasFDerivAt)).hasDerivAt
    have hfn : (fun u : ℝ => H (u, s₀)) = (H ∘ fun u : ℝ => (id u, s₀)) := rfl
    rw [hfn, hcomp.deriv]
    simp [a, L]
  have ha_neg : a < 0 := by
    rw [← ha_eq]; exact hderiv_y_neg s₀ hs₀_Icc (φ s₀) ⟨hφ0_Ioo.1.le, hφ0_Ioo.2⟩
  have ha_abs_pos : 0 < |a| := abs_pos.mpr ha_neg.ne
  have hL_apply : ∀ dy ds : ℝ, L (dy, ds) = a * dy + b * ds := by
    intro dy ds
    have hdecomp : (dy, ds) = dy • ((1 : ℝ), (0 : ℝ)) + ds • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    (conv_lhs => rw [hdecomp])
    rw [map_add, map_smul, map_smul]
    dsimp [a, b]; ring
  let m : ℝ := -b / a
  refine ⟨m, ?_⟩
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc_pos
  have hφ_contAt : ContinuousAt φ s₀ :=
    (hφ_cont s₀ hs₀_Icc).continuousAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs₀) Set.Ioo_subset_Icc_self)
  let K_lip : ℝ := (2 * |b| + |a|) / |a|
  have hK_pos : 0 < K_lip := div_pos (by positivity) ha_abs_pos
  let η₁ : ℝ := min (|a| / 2) (c * |a| / (2 * (1 + K_lip)))
  have hη₁_pos : 0 < η₁ :=
    lt_min (half_pos ha_abs_pos) (div_pos (mul_pos hc_pos ha_abs_pos) (by positivity))
  have hfd_o := Asymptotics.isLittleO_iff.mp hH_fd.isLittleO hη₁_pos
  have hmap_tend : Tendsto (fun h : ℝ => (φ (s₀ + h), s₀ + h)) (nhds 0) (nhds (φ s₀, s₀)) := by
    have hadd0 : ContinuousAt (fun h : ℝ => s₀ + h) 0 :=
      (continuous_const.add continuous_id).continuousAt
    have h0_eq : s₀ + 0 = s₀ := add_zero s₀
    have hφ_h : ContinuousAt (fun h : ℝ => φ (s₀ + h)) 0 := by
      refine ContinuousAt.comp (g := φ) (f := fun h : ℝ => s₀ + h) ?_ hadd0
      rwa [h0_eq]
    have hlim_pt : (φ (s₀ + 0), s₀ + 0) = (φ s₀, s₀) := by simp
    rw [← hlim_pt]
    exact hφ_h.tendsto.prodMk_nhds hadd0.tendsto
  have hev_fd : ∀ᶠ h : ℝ in nhds 0,
      ‖H (φ (s₀ + h), s₀ + h) - H (φ s₀, s₀) - L ((φ (s₀ + h), s₀ + h) - (φ s₀, s₀))‖ ≤
        η₁ * ‖(φ (s₀ + h), s₀ + h) - (φ s₀, s₀)‖ :=
    hmap_tend.eventually hfd_o
  have hev_in : ∀ᶠ h : ℝ in nhds 0, s₀ + h ∈ Set.Ioo (0 : ℝ) 1 :=
    ((continuous_const.add continuous_id).continuousAt (x := (0 : ℝ))).eventually
      (isOpen_Ioo.mem_nhds (by simpa using hs₀))
  filter_upwards [hev_fd, hev_in] with h hh_fd hh_in
  have hh_Icc : s₀ + h ∈ Set.Icc (0 : ℝ) 1 := ⟨hh_in.1.le, hh_in.2.le⟩
  have hH_h : H (φ (s₀ + h), s₀ + h) = ε := (hφ_spec (s₀ + h) hh_Icc).2.1
  rw [hH_h, hH0_eq, sub_self, zero_sub, norm_neg] at hh_fd
  let dy : ℝ := φ (s₀ + h) - φ s₀
  have hdiff_pair : (φ (s₀ + h), s₀ + h) - (φ s₀, s₀) = (dy, h) := by
    ext <;> simp [dy]
  rw [hdiff_pair, hL_apply dy h] at hh_fd
  have hnorm_prod_le : ‖(dy, h)‖ ≤ |dy| + |h| := by
    calc ‖(dy, h)‖ = max ‖dy‖ ‖h‖ := Prod.norm_def (dy, h)
      _ ≤ ‖dy‖ + ‖h‖ := max_le (le_add_of_nonneg_right (norm_nonneg _))
          (le_add_of_nonneg_left (norm_nonneg _))
      _ = |dy| + |h| := by simp [Real.norm_eq_abs]
  rw [Real.norm_eq_abs] at hh_fd
  have hrem_bd : |a * dy + b * h| ≤ η₁ * (|dy| + |h|) :=
    hh_fd.trans (mul_le_mul_of_nonneg_left hnorm_prod_le hη₁_pos.le)
  have hdy_lip : |dy| ≤ K_lip * |h| := by
    have h1 : |a| * |dy| - |b| * |h| ≤ |a * dy + b * h| := by
      have htri := abs_add_le (a * dy + b * h) (-(b * h))
      have hsum_eq : (a * dy + b * h) + -(b * h) = a * dy := by ring
      rw [hsum_eq, abs_neg, abs_mul, abs_mul] at htri
      linarith
    have hη_half : η₁ ≤ |a| / 2 := min_le_left _ _
    have h2 : |a * dy + b * h| ≤ (|a| / 2) * (|dy| + |h|) :=
      hrem_bd.trans (mul_le_mul_of_nonneg_right hη_half (by positivity))
    have h3 : |dy| * |a| ≤ (2 * |b| + |a|) * |h| := by linarith
    rw [← le_div_iff₀ ha_abs_pos] at h3
    dsimp [K_lip]; rw [div_mul_eq_mul_div]; exact h3
  have hgoal_eq : ‖φ (s₀ + h) - φ s₀ - h • m‖ = |dy - m * h| := by
    simp only [Real.norm_eq_abs, dy, smul_eq_mul, mul_comm h m]
  rw [hgoal_eq, Real.norm_eq_abs]
  have hquot : dy - m * h = (a * dy + b * h) / a := by
    dsimp [m]; have hne : a ≠ 0 := ha_neg.ne; field_simp [hne]; ring
  rw [hquot, abs_div]
  have hη_c : η₁ ≤ c * |a| / (2 * (1 + K_lip)) := min_le_right _ _
  calc |a * dy + b * h| / |a|
      ≤ (η₁ * (|dy| + |h|)) / |a| := div_le_div_of_nonneg_right hrem_bd ha_abs_pos.le
    _ ≤ (η₁ * (K_lip * |h| + |h|)) / |a| :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith [hdy_lip]) hη₁_pos.le) ha_abs_pos.le
    _ = (η₁ * (1 + K_lip) / |a|) * |h| := by ring
    _ ≤ ((c * |a| / (2 * (1 + K_lip))) * (1 + K_lip) / |a|) * |h| := by
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg h)
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hη_c (by positivity)) ha_abs_pos.le
    _ = (c / 2) * |h| := by
        have hK1 : 1 + K_lip ≠ 0 := by positivity
        have ha0 : |a| ≠ 0 := ha_abs_pos.ne'
        field_simp [hK1, ha0]
    _ ≤ c * |h| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg h)

/-! ### 2. Local Inhomogeneous Collar `C⁰` Obstruction (`kasnerCrushingFutureBoundary4 = ∅`) -/

set_option maxHeartbeats 600000 in
/-- **Part 1 of the Headline Theorem (`kasnerCrushingFutureBoundary4_eq_empty`):**
Every smooth 4D time-oriented Lorentzian manifold `(M, g, T)` carrying a local inhomogeneous
`C : AsymptoticallyKasnerCollar4 g T` has `kasnerCrushingFutureBoundary4 g T C g_ext ι = ∅`
in every proper `C⁰` Lorentzian extension `(M_ext, g_ext, ι)`. -/
theorem kasnerCrushingFutureBoundary4_eq_empty
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation g)
    (C : AsymptoticallyKasnerCollar4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext)
    (h_ext : IsProperC0Extension4 g g_ext ι) :
    kasnerCrushingFutureBoundary4 g T C g_ext ι = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro p_ext hp_ext
  obtain ⟨G⟩ := exists_firstExitBoxGraph4 C h_ext hp_ext
  obtain ⟨x_center, τ_cyl, δ_cyl, hτ_cyl_pos, hτ_cyl_hi, hδ_cyl_pos, _hδ_cyl_cb, hcyl_map⟩ :=
    exists_collarCylinder_in_underGraph4 C h_ext G
  let B := G.B
  let x_star := G.x_star
  let cp₀ := pullbackChart4 h_ext G.c_al G.hc_al (G.x_stem (-G.h₀))
  have hcp₀ : cp₀ ∈ IsManifold.maximalAtlas I₄ ∞ M :=
    pullbackChart4_mem_maximalAtlas h_ext G.c_al G.hc_al (G.x_stem (-G.h₀))
  let Ω : Set (ℝ × Vec3) :=
    {p : ℝ × Vec3 | ‖p.2‖ < G.r_sp ∧ -G.h₀ / 4 < p.1 ∧ p.1 < G.f p.2}
  have hΩ_open : IsOpen Ω := by
    rw [Metric.isOpen_iff]
    rintro ⟨y₀, z⟩ ⟨hz_lt, hy_lo, hy_hi⟩
    let gap : ℝ := min (G.r_sp - ‖z‖) (min (y₀ - (-G.h₀ / 4)) ((G.f z - y₀) / 3))
    have hgap_pos : 0 < gap :=
      lt_min (sub_pos.mpr hz_lt) (lt_min (sub_pos.mpr hy_lo) (by linarith))
    refine ⟨gap / 4, by positivity, ?_⟩
    rintro ⟨y', z'⟩ hdist
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hdist
    have hdy : |y' - y₀| < gap / 4 := by simpa [Real.dist_eq] using hdist.1
    have hdz : ‖z' - z‖ < gap / 4 := by simpa [dist_eq_norm] using hdist.2
    have hgap1 : gap ≤ G.r_sp - ‖z‖ := min_le_left _ _
    have hgap2 : gap ≤ y₀ - (-G.h₀ / 4) := (min_le_right _ _).trans (min_le_left _ _)
    have hgap3 : gap ≤ (G.f z - y₀) / 3 := (min_le_right _ _).trans (min_le_right _ _)
    have hz'_lt : ‖z'‖ < G.r_sp := by
      have htri : ‖z'‖ ≤ ‖z' - z‖ + ‖z‖ := by
        have heq : z' = (z' - z) + z := by abel
        (conv_lhs => rw [heq]); exact norm_add_le _ _
      linarith
    have hf_diff : |G.f z' - G.f z| ≤ (7 / 4 : ℝ) * ‖z' - z‖ :=
      G.hf_lip z' (by simpa [Metric.mem_closedBall, dist_zero_right] using hz'_lt.le)
        z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz_lt.le)
    refine ⟨hz'_lt, ?_, ?_⟩
    · linarith [(abs_lt.mp hdy).1]
    · linarith [(abs_lt.mp hdy).2, (abs_le.mp hf_diff).1]
  have hΩ_props : ∀ p ∈ Ω,
      joinTimeSpatial4 p.1 p.2 ∈ cylSet4 G.ε₀ G.R₁ ∧
      joinTimeSpatial4 p.1 p.2 ∈ cp₀.target ∧
      cp₀.symm (joinTimeSpatial4 p.1 p.2) ∈ B.openBox ∧
      g_ext.form (ι (cp₀.symm (joinTimeSpatial4 p.1 p.2)))
        (mfderiv I₄ I₄ ι (cp₀.symm (joinTimeSpatial4 p.1 p.2))
          (T.field (cp₀.symm (joinTimeSpatial4 p.1 p.2))))
        (AtlasChart.field G.c_al (basisVec4 0) (ι (cp₀.symm (joinTimeSpatial4 p.1 p.2)))) < 0 := by
    rintro ⟨y₀, z⟩ ⟨hz_lt, hy_lo, hy_hi⟩
    have hz_cb : z ∈ Metric.closedBall (0 : Vec3) G.r_sp := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz_lt.le
    obtain ⟨hcyl, q, hq_box, hq_eq, hq_T⟩ := G.hunder_openBox z hz_cb y₀ ⟨hy_lo.le, hy_hi⟩
    have hcp_tgt : joinTimeSpatial4 y₀ z ∈ cp₀.target := ⟨G.hcyl_target hcyl, ⟨q, hq_eq⟩⟩
    have hsymm_eq : cp₀.symm (joinTimeSpatial4 y₀ z) = q := by
      apply h_ext.injective
      rw [pullbackChart4_symm_ι h_ext G.c_al G.hc_al (G.x_stem (-G.h₀)) hcp_tgt, hq_eq]
    rw [hsymm_eq]
    exact ⟨hcyl, hcp_tgt, hq_box, hq_T⟩
  let Y_Ω : ℝ × Vec3 → Vec4 := fun p => C.chart (cp₀.symm (joinTimeSpatial4 p.1 p.2))
  let F_tau : ℝ × Vec3 → ℝ := fun p => (Y_Ω p) 0
  have hY_diff : ∀ p ∈ Ω, ContDiffAt ℝ (⊤ : ℕ∞) Y_Ω p := by
    intro p hp
    obtain ⟨_, hcp_tgt, hq_box, _⟩ := hΩ_props p hp
    have hcm1 : ContMDiffAt 𝓘(ℝ, ℝ × Vec3) I₄ ∞
        (fun r : ℝ × Vec3 => joinTimeSpatialCLE4 r) p :=
      joinTimeSpatialCLE4.contDiff.contMDiff.contMDiffAt
    have hcm2 : ContMDiffAt I₄ I₄ ∞ cp₀.symm (joinTimeSpatial4 p.1 p.2) :=
      contMDiffAt_symm_of_mem_maximalAtlas hcp₀ hcp_tgt
    have hcm3 : ContMDiffAt I₄ I₄ ∞ C.chart (cp₀.symm (joinTimeSpatial4 p.1 p.2)) :=
      contMDiffAt_of_mem_maximalAtlas C.chart_mem hq_box.1
    have hcm : ContMDiffAt 𝓘(ℝ, ℝ × Vec3) I₄ ∞ Y_Ω p :=
      hcm3.comp p (hcm2.comp p hcm1)
    exact contMDiffAt_iff_contDiffAt.mp hcm
  have hF_diff : ∀ p ∈ Ω, ContDiffAt ℝ (⊤ : ℕ∞) F_tau p := fun p hp =>
    (coordCLM4 0).contDiff.contDiffAt.comp p (hY_diff p hp)
  have hF_deriv_neg : ∀ p ∈ Ω, deriv (fun u : ℝ => F_tau (u, p.2)) p.1 < 0 := by
    rintro ⟨y₀, z⟩ hp
    obtain ⟨hcyl, hcp_tgt, hq_box, hq_T⟩ := hΩ_props (y₀, z) hp
    let q := cp₀.symm (joinTimeSpatial4 y₀ z)
    have hq_cp_src : q ∈ cp₀.source := cp₀.map_target hcp_tgt
    let α_u : ℝ → Vec4 := fun u => joinTimeSpatial4 u z
    have hα_u_smooth : ContDiff ℝ (⊤ : ℕ∞) α_u := by
      have heq : α_u = fun u => joinTimeSpatialCLE4 (u, z) := rfl
      rw [heq]; exact joinTimeSpatialCLE4.contDiff.comp (contDiff_id.prodMk contDiff_const)
    let γ_u : ℝ → M := fun u => cp₀.symm (α_u u)
    have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ γ_u y₀ :=
      ((contMDiffAt_symm_of_mem_maximalAtlas hcp₀ hcp_tgt).comp y₀
        hα_u_smooth.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
    have hderiv_α : deriv α_u y₀ = basisVec4 0 := by
      have hp_fd := (hasDerivAt_id y₀).hasFDerivAt.prodMk (hasDerivAt_const y₀ z).hasFDerivAt
      have hd := ((joinTimeSpatialCLE4 : (ℝ × Vec3) →L[ℝ] Vec4).hasFDerivAt.comp y₀ hp_fd).hasDerivAt
      have hfn : α_u = ⇑(joinTimeSpatialCLE4 : (ℝ × Vec3) →L[ℝ] Vec4) ∘ fun u => (id u, z) := rfl
      rw [hfn, hd.deriv]
      ext a; refine Fin.cases ?_ (fun i => ?_) a <;> simp [joinTimeSpatialCLE4, joinTimeSpatial4, basisVec4_apply]
    have hvel_u : curveVelocity (I := I₄) γ_u y₀ = AtlasChart.field cp₀ (basisVec4 0) q := by
      obtain ⟨Jc, hJc⟩ := AtlasConnection.mvfderiv_chart_isInvertible cp₀ hcp₀ hq_cp_src
      apply Jc.injective
      change Jc.toContinuousLinearMap (curveVelocity (I := I₄) γ_u y₀) =
        Jc.toContinuousLinearMap (AtlasChart.field cp₀ (basisVec4 0) q)
      rw [hJc]; unfold mvfderiv; simp only [ContinuousLinearMap.comp_apply]; congr 1
      rw [AtlasChart.push_field cp₀ hcp₀ (basisVec4 0) hq_cp_src]
      have hcp_md : MDifferentiableAt I₄ I₄ cp₀ q :=
        (contMDiffAt_of_mem_maximalAtlas hcp₀ hq_cp_src).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp y₀ hcp_md hγ_md
      have h1 : mfderiv I₄ I₄ cp₀ q (curveVelocity (I := I₄) γ_u y₀) =
          mfderiv 𝓘(ℝ, ℝ) I₄ (cp₀ ∘ γ_u) y₀ (1 : ℝ) := by
        dsimp [curveVelocity]; rw [hcomp]; rfl
      have hev_eq : (cp₀ ∘ γ_u) =ᶠ[𝓝 y₀] α_u := by
        filter_upwards [(cp₀.open_target.preimage hα_u_smooth.continuous).mem_nhds hcp_tgt] with u hu
        exact cp₀.right_inv hu
      rw [h1, mfderiv_eq_fderiv]
      change deriv (cp₀ ∘ γ_u) y₀ = basisVec4 0
      rw [hev_eq.deriv_eq, hderiv_α]
    let v0 : TangentSpace I₄ q := AtlasChart.field cp₀ (basisVec4 0) q
    have hpush_v0 : mfderiv I₄ I₄ ι q v0 = AtlasChart.field G.c_al (basisVec4 0) (ι q) :=
      mfderiv_ι_field_pullbackChart4 h_ext G.c_al G.hc_al (G.x_stem (-G.h₀)) hq_cp_src (basisVec4 0)
    have hιq_eq : ι q = G.c_al.symm (joinTimeSpatial4 y₀ z) :=
      pullbackChart4_symm_ι h_ext G.c_al G.hc_al (G.x_stem (-G.h₀)) hcp_tgt
    have hv0_time : g.form q v0 v0 < 0 := by
      rw [← h_ext.isometry, hpush_v0, hιq_eq,
        cMetricInChart4_form_field4 g_ext G.c_al (G.hcyl_target hcyl)]
      have h0 := (abs_le.mp (G.hM_near _ hcyl 0 0)).2
      have hmink : minkowskiMat4 0 0 = -1 := by simp [minkowskiMat4]
      have hM00 : cMetricInChart4 g_ext G.c_al (joinTimeSpatial4 y₀ z) 0 0 < 0 := by linarith
      simpa [Fin.sum_univ_four, basisVec4_apply] using hM00
    have hv0_fut : g.form q (T.field q) v0 < 0 := by
      rw [← h_ext.isometry, hpush_v0]; exact hq_T
    obtain ⟨hw0_neg, _, _⟩ := collarBox_timelike_velocity_bounds4 B hq_box.1
      ⟨hq_box.2.1.1, hq_box.2.1.2.le⟩
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [B.hR_pos]) hq_box.2.2))
      hv0_time hv0_fut
    have hderiv_Y : deriv (C.chart ∘ γ_u) y₀ = mvfderiv I₄ C.chart q v0 := by
      have hC_md : MDifferentiableAt I₄ I₄ C.chart q :=
        (contMDiffAt_of_mem_maximalAtlas C.chart_mem hq_box.1).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp y₀ hC_md hγ_md
      have h1 : mfderiv I₄ I₄ C.chart q (curveVelocity (I := I₄) γ_u y₀) =
          mfderiv 𝓘(ℝ, ℝ) I₄ (C.chart ∘ γ_u) y₀ (1 : ℝ) := by
        dsimp [curveVelocity]; rw [hcomp]; rfl
      dsimp only [v0]
      rw [← hvel_u]
      unfold mvfderiv
      change deriv (C.chart ∘ γ_u) y₀ = mfderiv I₄ I₄ C.chart q (curveVelocity (I := I₄) γ_u y₀)
      rw [h1, mfderiv_eq_fderiv]
      have hcd_Y : ContDiffAt ℝ (⊤ : ℕ∞) (C.chart ∘ γ_u) y₀ :=
        ContDiffAt.comp (g := Y_Ω) (f := fun u : ℝ => (u, z)) y₀
          (hY_diff (y₀, z) hp) (contDiff_id.prodMk contDiff_const).contDiffAt
      exact (hcd_Y.differentiableAt (by simp)).hasDerivAt.deriv
    have hF_deriv_eq : deriv (fun u : ℝ => F_tau (u, z)) y₀ = (deriv (C.chart ∘ γ_u) y₀) 0 := by
      have hcd_Y : ContDiffAt ℝ (⊤ : ℕ∞) (C.chart ∘ γ_u) y₀ :=
        ContDiffAt.comp (g := Y_Ω) (f := fun u : ℝ => (u, z)) y₀
          (hY_diff (y₀, z) hp) (contDiff_id.prodMk contDiff_const).contDiffAt
      have hd := ((coordCLM4 0).hasFDerivAt.comp y₀
        (hcd_Y.differentiableAt (by simp)).hasFDerivAt).hasDerivAt
      have hfn : (fun u : ℝ => F_tau (u, z)) = ((coordCLM4 0) ∘ (C.chart ∘ γ_u)) := rfl
      rw [hfn, hd.deriv]
      simp [coordCLM4]
    rw [hF_deriv_eq, hderiv_Y]
    exact hw0_neg
  -- Lower base altitude y_lo = -G.h₀ / 5 is strictly inside Ω for all z ∈ closedBall 0 (G.r_sp / 2)
  let y_lo : ℝ := -G.h₀ / 5
  have hy_lo_Ω : ∀ z ∈ Metric.closedBall (0 : Vec3) (G.r_sp / 2), (y_lo, z) ∈ Ω := by
    intro z hz
    have hz_n : ‖z‖ ≤ G.r_sp / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hr_def := G.hr_sp_def
    have hh_pos := G.hh₀_pos
    have hz_lt : ‖z‖ < G.r_sp := by linarith
    have hf_bd := (abs_le.mp (G.hf_bound z
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hz_lt.le))).1
    refine ⟨hz_lt, by dsimp [y_lo]; linarith, by dsimp [y_lo]; linarith⟩
  have hbase_cont : ContinuousOn (fun z : Vec3 => F_tau (y_lo, z))
      (Metric.closedBall (0 : Vec3) (G.r_sp / 2)) := by
    intro z hz
    exact ((hF_diff (y_lo, z) (hy_lo_Ω z hz)).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  obtain ⟨z_min, hz_min_mem, hz_min_le⟩ :=
    (isCompact_closedBall (0 : Vec3) (G.r_sp / 2)).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self (by linarith [G.hr_sp_pos])⟩ hbase_cont
  let τ_base : ℝ := F_tau (y_lo, z_min)
  have hτ_base_pos : 0 < τ_base := (hΩ_props (y_lo, z_min) (hy_lo_Ω z_min hz_min_mem)).2.2.1.2.1.1
  -- Pick small ε > 0 so 4 * δ_x^2 * B.lam_min * ε^(2 * B.α_neg_max) > 2 * G.r_sp^2
  let δ_x : ℝ := δ_cyl / 2
  have hδ_x_pos : 0 < δ_x := half_pos hδ_cyl_pos
  let γ_exp : ℝ := -2 * B.α_neg_max
  have hγ_exp_pos : 0 < γ_exp := by dsimp [γ_exp]; linarith [B.hα_neg]
  let C_target : ℝ := (2 * G.r_sp ^ 2 + 1) / (4 * δ_x ^ 2 * B.lam_min)
  have h_inv_tend : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h_blowup : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ γ_exp) atTop atTop :=
    (tendsto_rpow_atTop hγ_exp_pos).comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have h_small_ev : ∀ᶠ n : ℕ in atTop,
      1 / ((n : ℝ) + 1) < min τ_cyl (τ_base / 2) :=
    h_inv_tend.eventually (isOpen_Iio.mem_nhds (lt_min hτ_cyl_pos (half_pos hτ_base_pos)))
  have h_large_ev : ∀ᶠ n : ℕ in atTop, C_target < ((n : ℝ) + 1) ^ γ_exp :=
    h_blowup.eventually (Filter.eventually_gt_atTop C_target)
  obtain ⟨n₀, hn_small, hn_large⟩ := (h_small_ev.and h_large_ev).exists
  let ε : ℝ := 1 / ((n₀ : ℝ) + 1)
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_lt_cyl : ε < τ_cyl := hn_small.trans_le (min_le_left _ _)
  have hε_lt_base : ε < τ_base / 2 := hn_small.trans_le (min_le_right _ _)
  have hε_le_one : ε ≤ 1 := by
    dsimp [ε]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n₀]) (by positivity)
  have hε_blow : 2 * G.r_sp ^ 2 < 4 * δ_x ^ 2 * B.lam_min * Real.rpow ε (2 * B.α_neg_max) := by
    have hrpow_eq : Real.rpow ε (2 * B.α_neg_max) = ((n₀ : ℝ) + 1) ^ γ_exp := by
      simp only [real_rpow_eq_pow]; dsimp [ε, γ_exp]
      rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
      congr 1; ring
    rw [hrpow_eq]
    have hdenom_pos : 0 < 4 * δ_x ^ 2 * B.lam_min :=
      mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hδ_x_pos)) B.hlam_min_pos
    have hmul := (div_lt_iff₀ hdenom_pos).mp hn_large
    linarith
  -- Endpoints x_p, x_q ∈ closedBall x_center δ_cyl on the {τ = ε} slice
  have hnorm_b3_0 : ‖basisVec3 0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [basisVec3]
  let x_p : Vec3 := x_center - δ_x • basisVec3 0
  let x_q : Vec3 := x_center + δ_x • basisVec3 0
  have hxp_cb : x_p ∈ Metric.closedBall x_center δ_cyl := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have : x_p - x_center = -(δ_x • basisVec3 0) := by dsimp [x_p]; abel
    rw [this, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_x_pos, hnorm_b3_0, mul_one]
    dsimp [δ_x]; linarith
  have hxq_cb : x_q ∈ Metric.closedBall x_center δ_cyl := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have : x_q - x_center = δ_x • basisVec3 0 := by dsimp [x_q]; abel
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_x_pos, hnorm_b3_0, mul_one]
    dsimp [δ_x]; linarith
  obtain ⟨hp_tgt, hp_box, hp_csrc, hzp_n, hyp_lo, hyp_hi⟩ :=
    hcyl_map ε ⟨hε_pos, hε_lt_cyl.le⟩ x_p hxp_cb
  obtain ⟨hq_tgt, hq_box, hq_csrc, hzq_n, hyq_lo, hyq_hi⟩ :=
    hcyl_map ε ⟨hε_pos, hε_lt_cyl.le⟩ x_q hxq_cb
  let p_ε : M := C.chart.symm (joinTimeSpatial4 ε x_p)
  let q_ε : M := C.chart.symm (joinTimeSpatial4 ε x_q)
  let y_p : Vec4 := G.c_al (ι p_ε)
  let y_q : Vec4 := G.c_al (ι q_ε)
  let z_p : Vec3 := spatialProj4 y_p
  let z_q : Vec3 := spatialProj4 y_q
  let z_line : ℝ → Vec3 := fun s => (1 - s) • z_p + s • z_q
  have hz_line_cb : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      z_line s ∈ Metric.closedBall (0 : Vec3) (G.r_sp / 2) := by
    intro s hs
    exact (convex_closedBall (0 : Vec3) (G.r_sp / 2))
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hzp_n)
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hzq_n)
      (by linarith [hs.2]) hs.1 (by ring)
  let U_2d : Set (ℝ × ℝ) := (fun p : ℝ × ℝ => (p.1, z_line p.2)) ⁻¹' Ω
  let H_2d : ℝ × ℝ → ℝ := fun p => F_tau (p.1, z_line p.2)
  have hz_line_smooth : ContDiff ℝ (⊤ : ℕ∞) z_line :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const)
  have hU2d_open : IsOpen U_2d :=
    hΩ_open.preimage (continuous_fst.prodMk (hz_line_smooth.continuous.comp continuous_snd))
  have hH2d_diff : ∀ p ∈ U_2d, ContDiffAt ℝ (⊤ : ℕ∞) H_2d p := fun p hp =>
    ContDiffAt.comp (g := F_tau) (f := fun q : ℝ × ℝ => (q.1, z_line q.2)) p
      (hF_diff (p.1, z_line p.2) hp)
      (contDiff_fst.prodMk (hz_line_smooth.comp contDiff_snd)).contDiffAt
  have hy_hi_cont : ContinuousOn (fun s : ℝ => G.f (z_line s)) (Set.Icc (0 : ℝ) 1) := by
    have hf_cont : ContinuousOn G.f (Metric.closedBall (0 : Vec3) G.r_sp) := by
      intro z₁ hz₁
      rw [Metric.continuousWithinAt_iff]
      intro η hη
      refine ⟨η / 2, half_pos hη, fun z₂ hz₂ hd => ?_⟩
      rw [Real.dist_eq]; rw [dist_eq_norm] at hd
      have hlip := G.hf_lip z₂ hz₂ z₁ hz₁
      linarith
    exact hf_cont.comp hz_line_smooth.continuous.continuousOn fun s hs =>
      Metric.closedBall_subset_closedBall (by linarith [G.hr_sp_pos]) (hz_line_cb s hs)
  have hdom_U2d : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Ico y_lo (G.f (z_line s)), (y, s) ∈ U_2d := by
    intro s hs y hy
    have hlo := hy_lo_Ω (z_line s) (hz_line_cb s hs)
    exact ⟨hlo.1, lt_of_lt_of_le hlo.2.1 hy.1, hy.2⟩
  have hlo_lt_hi : ∀ s ∈ Set.Icc (0 : ℝ) 1, y_lo < G.f (z_line s) := fun s hs =>
    (hy_lo_Ω (z_line s) (hz_line_cb s hs)).2.2
  have hH2d_deriv_neg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Ico y_lo (G.f (z_line s)),
      deriv (fun u : ℝ => H_2d (u, s)) y < 0 := fun s hs y hy =>
    hF_deriv_neg (y, z_line s) (hdom_U2d s hs y hy)
  have hH2d_lo : ∀ s ∈ Set.Icc (0 : ℝ) 1, ε < H_2d (y_lo, s) := by
    intro s hs
    have hge : τ_base ≤ F_tau (y_lo, z_line s) := hz_min_le (hz_line_cb s hs)
    dsimp [H_2d]; linarith
  have hH2d_tend : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun y : ℝ => H_2d (y, s))
        (nhdsWithin (G.f (z_line s)) (Set.Iio (G.f (z_line s)))) (nhds 0) := by
    intro s hs
    have hz_cb : z_line s ∈ Metric.closedBall (0 : Vec3) G.r_sp :=
      Metric.closedBall_subset_closedBall (by linarith [G.hr_sp_pos]) (hz_line_cb s hs)
    let q_fn : ℝ → M := fun y₀ => cp₀.symm (joinTimeSpatial4 y₀ (z_line s))
    have hq_fn : ∀ y₀ ∈ Set.Ico (-G.h₀ / 4) (G.f (z_line s)),
        q_fn y₀ ∈ C.chart.source ∧ ι (q_fn y₀) = G.c_al.symm (joinTimeSpatial4 y₀ (z_line s)) := by
      intro y₀ hy₀
      obtain ⟨hcyl, q, hq_box, hq_eq, _⟩ := G.hunder_openBox (z_line s) hz_cb y₀ hy₀
      have hcp_t : joinTimeSpatial4 y₀ (z_line s) ∈ cp₀.target := ⟨G.hcyl_target hcyl, ⟨q, hq_eq⟩⟩
      have hι_q : ι (q_fn y₀) = G.c_al.symm (joinTimeSpatial4 y₀ (z_line s)) :=
        pullbackChart4_symm_ι h_ext G.c_al G.hc_al (G.x_stem (-G.h₀)) hcp_t
      have hsame : q_fn y₀ = q := h_ext.injective (hι_q.trans hq_eq.symm)
      exact ⟨hsame.symm ▸ hq_box.1, hι_q⟩
    exact G.hunder_tau_tendsto_zero (z_line s) hz_cb q_fn hq_fn
  obtain ⟨φ, hφ_spec, hφ_cont, hφ_deriv⟩ := exists_implicit_level_curve_hasDerivAt
    hU2d_open hH2d_diff hy_hi_cont hdom_U2d hlo_lt_hi hH2d_deriv_neg hε_pos hH2d_lo hH2d_tend
  -- Identify φ 0 = y_p 0 and φ 1 = y_q 0 by uniqueness
  have hcp_yp : cp₀.symm (joinTimeSpatial4 (y_p 0) z_p) = p_ε := by
    have hjs : joinTimeSpatial4 (y_p 0) z_p = y_p := joinTimeSpatial4_spatialProj4 y_p
    have hy_p_tgt : y_p ∈ cp₀.target := ⟨G.c_al.map_source hp_csrc, ⟨p_ε, (G.c_al.left_inv hp_csrc).symm⟩⟩
    rw [hjs]
    apply h_ext.injective
    rw [pullbackChart4_symm_ι h_ext G.c_al G.hc_al (G.x_stem (-G.h₀)) hy_p_tgt, G.c_al.left_inv hp_csrc]
  have hcp_yq : cp₀.symm (joinTimeSpatial4 (y_q 0) z_q) = q_ε := by
    have hjs : joinTimeSpatial4 (y_q 0) z_q = y_q := joinTimeSpatial4_spatialProj4 y_q
    have hy_q_tgt : y_q ∈ cp₀.target := ⟨G.c_al.map_source hq_csrc, ⟨q_ε, (G.c_al.left_inv hq_csrc).symm⟩⟩
    rw [hjs]
    apply h_ext.injective
    rw [pullbackChart4_symm_ι h_ext G.c_al G.hc_al (G.x_stem (-G.h₀)) hy_q_tgt, G.c_al.left_inv hq_csrc]
  have hz_0 : z_line 0 = z_p := by dsimp [z_line]; simp
  have hz_1 : z_line 1 = z_q := by dsimp [z_line]; simp
  have hφ_0 : φ 0 = y_p 0 := by
    symm
    refine (hφ_spec 0 ⟨le_rfl, zero_le_one⟩).2.2 (y_p 0) ?_ ?_
    · rw [hz_0]; exact ⟨by dsimp [y_lo]; linarith [G.hh₀_pos, hyp_lo], hyp_hi⟩
    · dsimp [H_2d, F_tau, Y_Ω]; rw [hz_0, hcp_yp, C.chart.right_inv hp_tgt, joinTimeSpatial4_zero]
  have hφ_1 : φ 1 = y_q 0 := by
    symm
    refine (hφ_spec 1 ⟨zero_le_one, le_rfl⟩).2.2 (y_q 0) ?_ ?_
    · rw [hz_1]; exact ⟨by dsimp [y_lo]; linarith [G.hh₀_pos, hyq_lo], hyq_hi⟩
    · dsimp [H_2d, F_tau, Y_Ω]; rw [hz_1, hcp_yq, C.chart.right_inv hq_tgt, joinTimeSpatial4_zero]
  -- Apply 1D Mean Value Theorem to the 0-th spatial collar coordinate (index 1 in Vec4)
  let X0_fn : ℝ → ℝ := fun s => (Y_Ω (φ s, z_line s)) 1
  have hX0_cont : ContinuousOn X0_fn (Set.Icc (0 : ℝ) 1) := by
    intro s hs
    have hp_Ω : (φ s, z_line s) ∈ Ω :=
      hdom_U2d s hs (φ s) ⟨(hφ_spec s hs).1.1.le, (hφ_spec s hs).1.2⟩
    have hcY : ContinuousAt (fun p : ℝ × Vec3 => (Y_Ω p) 1) (φ s, z_line s) :=
      ContinuousAt.comp (f := Y_Ω) (coordCLM4 1).continuous.continuousAt
        (hY_diff _ hp_Ω).continuousAt
    exact ContinuousAt.comp_continuousWithinAt (f := fun x : ℝ => (φ x, z_line x)) hcY
      ((hφ_cont s hs).prodMk (hz_line_smooth.continuous.continuousWithinAt))
  have hY_slice_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      ∃ (φ' : ℝ) (w_col : Vec4),
        HasDerivAt φ φ' s ∧
        HasDerivAt (fun r : ℝ => Y_Ω (φ r, z_line r)) w_col s ∧
        w_col 0 = 0 ∧
        mvfderiv I₄ C.chart (cp₀.symm (joinTimeSpatial4 (φ s) (z_line s)))
          (AtlasChart.field cp₀ (joinTimeSpatial4 φ' (z_q - z_p))
            (cp₀.symm (joinTimeSpatial4 (φ s) (z_line s)))) = w_col := by
    intro s hs
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    obtain ⟨φ', hφ'_hd⟩ := hφ_deriv s hs
    have hp_Ω : (φ s, z_line s) ∈ Ω :=
      hdom_U2d s hs_Icc (φ s) ⟨(hφ_spec s hs_Icc).1.1.le, (hφ_spec s hs_Icc).1.2⟩
    obtain ⟨_, hcp_tgt, hq_s_box, _⟩ := hΩ_props (φ s, z_line s) hp_Ω
    have hdz : HasDerivAt z_line (z_q - z_p) s := by
      have h1 := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).smul_const z_p
      have h2 := (hasDerivAt_id s).smul_const z_q
      have hsum := h1.add h2
      have hval : ((0 : ℝ) - 1) • z_p + (1 : ℝ) • z_q = z_q - z_p := by ext i; simp; ring
      rw [hval] at hsum
      exact hsum
    have hp_fd := hφ'_hd.hasFDerivAt.prodMk hdz.hasFDerivAt
    have hd_Y := ((hY_diff (φ s, z_line s) hp_Ω).differentiableAt (by simp)).hasFDerivAt.comp s hp_fd
    let w_col : Vec4 := (fderiv ℝ Y_Ω (φ s, z_line s)) (φ', z_q - z_p)
    have hd_Y_deriv : HasDerivAt (fun r : ℝ => Y_Ω (φ r, z_line r)) w_col s := by
      have h := hd_Y.hasDerivAt
      have hfn : (fun r : ℝ => Y_Ω (φ r, z_line r)) = (Y_Ω ∘ fun r : ℝ => (φ r, z_line r)) := rfl
      rw [hfn]
      simpa [w_col] using h
    -- w_col 0 = 0 since F_tau (φ r, z_line r) = ε on [0, 1]
    have hw0 : w_col 0 = 0 := by
      have hd0 : HasDerivAt (fun r : ℝ => (Y_Ω (φ r, z_line r)) 0) (w_col 0) s :=
        ((coordCLM4 0).hasFDerivAt.comp s hd_Y_deriv.hasFDerivAt).hasDerivAt |> fun h => by
          have hfn : (fun r : ℝ => (Y_Ω (φ r, z_line r)) 0) =
              ((coordCLM4 0) ∘ fun r : ℝ => Y_Ω (φ r, z_line r)) := rfl
          rw [hfn]; simpa [coordCLM4] using h
      have hev_const : (fun r : ℝ => (Y_Ω (φ r, z_line r)) 0) =ᶠ[𝓝 s] fun _ => ε := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
        exact (hφ_spec r ⟨hr.1.le, hr.2.le⟩).2.1
      rw [← hd0.deriv, hev_const.deriv_eq, deriv_const]
    -- Identify mvfderiv C.chart (AtlasChart.field cp₀ (joinTimeSpatial4 φ' (z_q - z_p))) = w_col
    -- along the affine tangent curve r ↦ (φ s + (r - s) * φ', z_line s + (r - s) • (z_q - z_p))
    let q_s := cp₀.symm (joinTimeSpatial4 (φ s) (z_line s))
    have hqs_cp_src : q_s ∈ cp₀.source := cp₀.map_target hcp_tgt
    let lin_p : ℝ → ℝ × Vec3 := fun r =>
      (φ s + (r - s) * φ', z_line s + (r - s) • (z_q - z_p))
    have hlin_s : lin_p s = (φ s, z_line s) := by dsimp [lin_p]; simp
    have hlin_smooth : ContDiff ℝ (⊤ : ℕ∞) lin_p :=
      (contDiff_const.add ((contDiff_id.sub contDiff_const).mul contDiff_const)).prodMk
        (contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const))
    have hlin_fd : HasFDerivAt lin_p
        (((ContinuousLinearMap.id ℝ ℝ).smulRight φ').prod
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (z_q - z_p))) s := by
      have h1 := (((hasDerivAt_id s).sub_const s).mul_const φ').const_add (φ s)
      have h1' : HasDerivAt (fun r => φ s + (r - s) * φ') φ' s := by
        have hm : (1 : ℝ) * φ' = φ' := one_mul _; rwa [hm] at h1
      have h2 := (((hasDerivAt_id s).sub_const s).smul_const (z_q - z_p)).const_add (z_line s)
      have h2' : HasDerivAt (fun r => z_line s + (r - s) • (z_q - z_p)) (z_q - z_p) s := by
        have hm : (1 : ℝ) • (z_q - z_p) = z_q - z_p := one_smul _ _; rwa [hm] at h2
      exact h1'.hasFDerivAt.prodMk h2'.hasFDerivAt
    have hd_Y_lin : deriv (Y_Ω ∘ lin_p) s = w_col := by
      have hY_fd_lin : HasFDerivAt Y_Ω (fderiv ℝ Y_Ω (φ s, z_line s)) (lin_p s) := by
        rw [hlin_s]
        exact ((hY_diff (φ s, z_line s) hp_Ω).differentiableAt (by simp)).hasFDerivAt
      have hc := (hY_fd_lin.comp s hlin_fd).hasDerivAt
      simpa [w_col] using hc.deriv
    let α_lin : ℝ → Vec4 := fun r => joinTimeSpatial4 (lin_p r).1 (lin_p r).2
    have hα_lin_smooth : ContDiff ℝ (⊤ : ℕ∞) α_lin := by
      have heq : α_lin = fun r => joinTimeSpatialCLE4 (lin_p r) := rfl
      rw [heq]; exact joinTimeSpatialCLE4.contDiff.comp hlin_smooth
    have hα_lin_s : α_lin s = joinTimeSpatial4 (φ s) (z_line s) := by
      dsimp [α_lin]; rw [hlin_s]
    have hderiv_α_lin : deriv α_lin s = joinTimeSpatial4 φ' (z_q - z_p) := by
      have hc := ((joinTimeSpatialCLE4 : (ℝ × Vec3) →L[ℝ] Vec4).hasFDerivAt.comp s hlin_fd).hasDerivAt
      have hfn : α_lin = (⇑(joinTimeSpatialCLE4 : (ℝ × Vec3) →L[ℝ] Vec4) ∘ lin_p) := rfl
      rw [hfn, hc.deriv]; simp [joinTimeSpatialCLE4]
    let γ_lin : ℝ → M := fun r => cp₀.symm (α_lin r)
    have hγ_lin_s : γ_lin s = q_s := by dsimp [γ_lin, q_s]; rw [hα_lin_s]
    have hγ_lin_md : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ γ_lin s :=
      ((contMDiffAt_symm_of_mem_maximalAtlas hcp₀ (by rw [hα_lin_s]; exact hcp_tgt)).comp s
        hα_lin_smooth.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
    have hvel_lin : curveVelocity (I := I₄) γ_lin s =
        AtlasChart.field cp₀ (joinTimeSpatial4 φ' (z_q - z_p)) q_s := by
      rw [← hγ_lin_s]
      obtain ⟨Jc, hJc⟩ := AtlasConnection.mvfderiv_chart_isInvertible cp₀ hcp₀ (p := γ_lin s)
        (by rw [hγ_lin_s]; exact hqs_cp_src)
      apply Jc.injective
      change Jc.toContinuousLinearMap (curveVelocity (I := I₄) γ_lin s) =
        Jc.toContinuousLinearMap (AtlasChart.field cp₀ (joinTimeSpatial4 φ' (z_q - z_p)) (γ_lin s))
      rw [hJc]; unfold mvfderiv; simp only [ContinuousLinearMap.comp_apply]; congr 1
      rw [AtlasChart.push_field cp₀ hcp₀ _ (by rw [hγ_lin_s]; exact hqs_cp_src)]
      have hcp_md : MDifferentiableAt I₄ I₄ cp₀ (γ_lin s) :=
        (contMDiffAt_of_mem_maximalAtlas hcp₀
          (by rw [hγ_lin_s]; exact hqs_cp_src)).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp s hcp_md hγ_lin_md
      have h1 : mfderiv I₄ I₄ cp₀ (γ_lin s) (curveVelocity (I := I₄) γ_lin s) =
          mfderiv 𝓘(ℝ, ℝ) I₄ (cp₀ ∘ γ_lin) s (1 : ℝ) := by
        dsimp [curveVelocity]; rw [hcomp]; rfl
      have hev_lin : (cp₀ ∘ γ_lin) =ᶠ[𝓝 s] α_lin := by
        filter_upwards [(cp₀.open_target.preimage hα_lin_smooth.continuous).mem_nhds
          (show s ∈ α_lin ⁻¹' cp₀.target by rw [Set.mem_preimage, hα_lin_s]; exact hcp_tgt)] with r hr
        exact cp₀.right_inv hr
      rw [h1, mfderiv_eq_fderiv]
      change deriv (cp₀ ∘ γ_lin) s = _
      rw [hev_lin.deriv_eq, hderiv_α_lin]
    have hmv_eq : mvfderiv I₄ C.chart q_s
        (AtlasChart.field cp₀ (joinTimeSpatial4 φ' (z_q - z_p)) q_s) = w_col := by
      rw [← hvel_lin]
      have hC_md : MDifferentiableAt I₄ I₄ C.chart (γ_lin s) :=
        (contMDiffAt_of_mem_maximalAtlas C.chart_mem
          (by rw [hγ_lin_s]; exact hq_s_box.1)).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp s hC_md hγ_lin_md
      have h1 : mfderiv I₄ I₄ C.chart (γ_lin s) (curveVelocity (I := I₄) γ_lin s) =
          mfderiv 𝓘(ℝ, ℝ) I₄ (C.chart ∘ γ_lin) s (1 : ℝ) := by
        dsimp [curveVelocity]; rw [hcomp]; rfl
      rw [← hγ_lin_s]; unfold mvfderiv
      change mfderiv I₄ I₄ C.chart (γ_lin s) (curveVelocity (I := I₄) γ_lin s) = w_col
      rw [h1, mfderiv_eq_fderiv]
      change deriv (Y_Ω ∘ lin_p) s = w_col
      exact hd_Y_lin
    exact ⟨φ', w_col, hφ'_hd, hd_Y_deriv, hw0, hmv_eq⟩
  have hX0_diff : DifferentiableOn ℝ X0_fn (Set.Ioo (0 : ℝ) 1) := by
    intro s hs
    obtain ⟨_, w_col, _, hd_Y_s, _, _⟩ := hY_slice_deriv s hs
    have hd1 : HasDerivAt X0_fn (w_col 1) s := by
      have h := ((coordCLM4 1).hasFDerivAt.comp s hd_Y_s.hasFDerivAt).hasDerivAt
      have hfn : X0_fn = ((coordCLM4 1) ∘ fun r : ℝ => Y_Ω (φ r, z_line r)) := rfl
      rw [hfn]; simpa [coordCLM4] using h
    exact hd1.differentiableAt.differentiableWithinAt
  obtain ⟨s_star, hs_star, hX0_mvt⟩ :=
    exists_deriv_eq_slope X0_fn zero_lt_one hX0_cont hX0_diff
  have hX0_0 : X0_fn 0 = x_center 0 - δ_x := by
    dsimp [X0_fn, Y_Ω]; rw [hφ_0, hz_0, hcp_yp, C.chart.right_inv hp_tgt]
    change (joinTimeSpatial4 ε x_p) (0 : Fin 3).succ = _
    rw [joinTimeSpatial4_succ]; simp [x_p, basisVec3]
  have hX0_1 : X0_fn 1 = x_center 0 + δ_x := by
    dsimp [X0_fn, Y_Ω]; rw [hφ_1, hz_1, hcp_yq, C.chart.right_inv hq_tgt]
    change (joinTimeSpatial4 ε x_q) (0 : Fin 3).succ = _
    rw [joinTimeSpatial4_succ]; simp [x_q, basisVec3]
  have hslope_eq : (X0_fn 1 - X0_fn 0) / (1 - 0) = 2 * δ_x := by
    rw [hX0_0, hX0_1]; ring
  rw [hslope_eq] at hX0_mvt
  obtain ⟨φ'_star, w_col, _, hd_Y_star, hw_col0, hmv_star⟩ := hY_slice_deriv s_star hs_star
  have hw_col1 : w_col 1 = 2 * δ_x := by
    have hd1 : HasDerivAt X0_fn (w_col 1) s_star := by
      have h := ((coordCLM4 1).hasFDerivAt.comp s_star hd_Y_star.hasFDerivAt).hasDerivAt
      have hfn : X0_fn = ((coordCLM4 1) ∘ fun r : ℝ => Y_Ω (φ r, z_line r)) := rfl
      rw [hfn]; simpa [coordCLM4] using h
    rw [← hd1.deriv, hX0_mvt]
  -- Evaluate g(v_star, v_star) in both charts at q_star = cp₀.symm (joinTimeSpatial4 (φ s_star) (z_line s_star))
  have hs_star_Icc : s_star ∈ Set.Icc (0 : ℝ) 1 := ⟨hs_star.1.le, hs_star.2.le⟩
  have hp_star_Ω : (φ s_star, z_line s_star) ∈ Ω :=
    hdom_U2d s_star hs_star_Icc (φ s_star)
      ⟨(hφ_spec s_star hs_star_Icc).1.1.le, (hφ_spec s_star hs_star_Icc).1.2⟩
  obtain ⟨hcyl_star, hcp_tgt_star, hq_star_box, _⟩ := hΩ_props (φ s_star, z_line s_star) hp_star_Ω
  let q_star : M := cp₀.symm (joinTimeSpatial4 (φ s_star) (z_line s_star))
  let v_al : Vec4 := joinTimeSpatial4 φ'_star (z_q - z_p)
  let v_star : TangentSpace I₄ q_star := AtlasChart.field cp₀ v_al q_star
  -- 1. Upper bound in G.c_al: g.form q_star v_star v_star ≤ 2 * G.r_sp ^ 2
  have hQ_upper : g.form q_star v_star v_star ≤ 2 * G.r_sp ^ 2 := by
    have hqs_src : q_star ∈ cp₀.source := cp₀.map_target hcp_tgt_star
    have hpush : mfderiv I₄ I₄ ι q_star v_star = AtlasChart.field G.c_al v_al (ι q_star) :=
      mfderiv_ι_field_pullbackChart4 h_ext G.c_al G.hc_al (G.x_stem (-G.h₀)) hqs_src v_al
    have hι_qs : ι q_star = G.c_al.symm (joinTimeSpatial4 (φ s_star) (z_line s_star)) :=
      pullbackChart4_symm_ι h_ext G.c_al G.hc_al (G.x_stem (-G.h₀)) hcp_tgt_star
    rw [← h_ext.isometry, hpush, hι_qs,
      cMetricInChart4_form_field4 g_ext G.c_al (G.hcyl_target hcyl_star)]
    have hpert := (abs_le.mp (nearlyMinkowski_quad_perturbation_bound
      (cMetricInChart4 g_ext G.c_al (joinTimeSpatial4 (φ s_star) (z_line s_star)))
      (G.hM_near _ hcyl_star) v_al)).2
    rw [joinTimeSpatial4_zero, spatialProj4_joinTimeSpatial4] at hpert
    have hzq_zp : ‖z_q - z_p‖ ≤ G.r_sp := by
      calc ‖z_q - z_p‖ ≤ ‖z_q‖ + ‖z_p‖ := norm_sub_le _ _
        _ ≤ G.r_sp / 2 + G.r_sp / 2 := add_le_add hzq_n hzp_n
        _ = G.r_sp := by ring
    have hsq_zp : ‖z_q - z_p‖ ^ 2 ≤ G.r_sp ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hzq_zp 2
    nlinarith [sq_nonneg φ'_star, hpert, hsq_zp]
  -- 2. Lower bound in C.chart: g.form q_star v_star v_star ≥ 4 * δ_x^2 * B.lam_min * ε^(2 * B.α_neg_max)
  have hQ_lower :
      4 * δ_x ^ 2 * B.lam_min * Real.rpow ε (2 * B.α_neg_max) ≤ g.form q_star v_star v_star := by
    obtain ⟨hQ_col, _⟩ := collar_metric_quad_and_pair4 C hq_star_box.1 v_star
    have hτ_qs : (C.chart q_star) 0 = ε := (hφ_spec s_star hs_star_Icc).2.1
    let x_qs : Vec3 := spatialProj4 (C.chart q_star)
    have hx_qs_cb : x_qs ∈ Metric.closedBall x_star B.R_star :=
      Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith [B.hR_pos]) hq_star_box.2.2)
    change g.form q_star v_star v_star =
      -(Real.rpow ((C.chart q_star) 0) (2 * C.q_exp x_qs) *
          (C.N_lapse ((C.chart q_star) 0) x_qs) ^ 2) *
          ((mvfderiv I₄ C.chart q_star v_star) 0) ^ 2 +
      ∑ i : Fin 3, ∑ j : Fin 3,
        Real.rpow ((C.chart q_star) 0) (C.α_exp i x_qs + C.α_exp j x_qs) *
          C.A_sp ((C.chart q_star) 0) x_qs i j *
          (mvfderiv I₄ C.chart q_star v_star) i.succ *
          (mvfderiv I₄ C.chart q_star v_star) j.succ at hQ_col
    rw [hmv_star, hw_col0, hτ_qs] at hQ_col
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at hQ_col
    let u_qs : Vec3 :=
      WithLp.toLp 2 (fun i : Fin 3 => Real.rpow ε (C.α_exp i x_qs) * w_col i.succ)
    have hsum_u : ∑ i : Fin 3, ∑ j : Fin 3,
        Real.rpow ε (C.α_exp i x_qs + C.α_exp j x_qs) *
          C.A_sp ε x_qs i j * w_col i.succ * w_col j.succ =
        ∑ i : Fin 3, ∑ j : Fin 3, C.A_sp ε x_qs i j * u_qs i * u_qs j := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp [u_qs]
      rw [Real.rpow_add hε_pos]
      ring
    rw [hsum_u] at hQ_col
    have hε_le_T1 : ε ≤ B.T₁ := by
      have h1 : ε < G.B.T₁ / 2 := hε_lt_cyl.trans_le hτ_cyl_hi
      dsimp only [B]; linarith [G.B.hT₁_pos]
    have hA_lo := (B.hA_bounds ε ⟨hε_pos, hε_le_T1⟩ x_qs hx_qs_cb u_qs).1
    have hu0_sq : (Real.rpow ε (C.α_exp 0 x_qs) * (2 * δ_x)) ^ 2 ≤ ‖u_qs‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h0_mem : (0 : Fin 3) ∈ (Finset.univ : Finset (Fin 3)) := Finset.mem_univ 0
      have hle_sum := Finset.single_le_sum (fun i _ => sq_nonneg ‖u_qs i‖) h0_mem
      have h0_val : ‖u_qs 0‖ ^ 2 = (Real.rpow ε (C.α_exp 0 x_qs) * (2 * δ_x)) ^ 2 := by
        dsimp [u_qs]
        rw [hw_col1, sq_abs]
      rwa [h0_val] at hle_sum
    have hrpow_ge : Real.rpow ε B.α_neg_max ≤ Real.rpow ε (C.α_exp 0 x_qs) :=
      rpow_le_rpow_of_le_one_of_ge hε_pos hε_le_one (B.hα0_bound x_qs hx_qs_cb)
    have hsq_ge : (Real.rpow ε B.α_neg_max * (2 * δ_x)) ^ 2 ≤
        (Real.rpow ε (C.α_exp 0 x_qs) * (2 * δ_x)) ^ 2 :=
      pow_le_pow_left₀
        (mul_nonneg (by rw [real_rpow_eq_pow]; exact Real.rpow_nonneg hε_pos.le _) (by linarith [hδ_x_pos]))
        (mul_le_mul_of_nonneg_right hrpow_ge (by linarith [hδ_x_pos])) 2
    have hrpow_2 : (Real.rpow ε B.α_neg_max) ^ 2 = Real.rpow ε (2 * B.α_neg_max) := by
      simp only [real_rpow_eq_pow]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε_pos.le]
      congr 1; push_cast; ring
    calc 4 * δ_x ^ 2 * B.lam_min * Real.rpow ε (2 * B.α_neg_max)
        = B.lam_min * (Real.rpow ε B.α_neg_max * (2 * δ_x)) ^ 2 := by
          rw [mul_pow, hrpow_2]; ring
      _ ≤ B.lam_min * ‖u_qs‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (hsq_ge.trans hu0_sq) B.hlam_min_pos.le
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, C.A_sp ε x_qs i j * u_qs i * u_qs j := hA_lo
      _ = g.form q_star v_star v_star := hQ_col.symm
  linarith [hQ_upper, hQ_lower, hε_blow]

/-! ### 3. Global Non-Compact `(0, T₀) × ℝ³` `C⁰`-Inextendibility -/

/-- Helper: if `τ : ℝ → ℝ` and `g_coord : ℝ → ℝ` are `C^∞` at every `s ∈ [1/2, 1)` with
`τ(s) ∈ (0, T₀)`, `τ'(s) < 0`, and `|g'_coord(s)| ≤ M_env(τ(s)) * (-τ'(s))` where `M_env ≥ 0`
is continuous and `IntegrableOn` `(0, T₀)`, then `g_coord(s)` converges to a finite real limit
as `s → 1⁻`. -/
lemma tendsto_coord_of_integrable_speed_envelope
    {T₀ : ℝ} (_hT₀ : 0 < T₀)
    {M_env : ℝ → ℝ} (hM_cont : ContinuousOn M_env (Set.Ioo 0 T₀))
    (hM_int : IntegrableOn M_env (Set.Ioo 0 T₀) volume)
    (hM_nn : ∀ t ∈ Set.Ioo 0 T₀, 0 ≤ M_env t)
    {τ g_coord : ℝ → ℝ}
    (hτ_diff : ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1, ContDiffAt ℝ (⊤ : ℕ∞) τ s)
    (hg_diff : ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1, ContDiffAt ℝ (⊤ : ℕ∞) g_coord s)
    (hτ_in : ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1, τ s ∈ Set.Ioo 0 T₀)
    (hτ_deriv_neg : ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1, deriv τ s < 0)
    (hg_speed : ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1,
      |deriv g_coord s| ≤ M_env (τ s) * (-deriv τ s)) :
    ∃ L_lim : ℝ, Tendsto g_coord (nhdsWithin 1 (Set.Iio 1)) (nhds L_lim) := by
  let τ_ref : ℝ := τ (1 / 2)
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hτ_ref_in : τ_ref ∈ Set.Ioo 0 T₀ := hτ_in (1 / 2) hhalf_mem
  have hτ_anti : StrictAntiOn τ (Set.Ico (1 / 2 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico (1 / 2) 1) ?_ ?_
    · intro s hs; exact (hτ_diff s hs).continuousAt.continuousWithinAt
    · intro s hs; exact hτ_deriv_neg s (interior_subset hs)
  have hτ_le_ref : ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1, τ s ≤ τ_ref := fun s hs =>
    hτ_anti.antitoneOn hhalf_mem hs hs.1
  let G_int : ℝ → ℝ := fun u => ∫ t in u..τ_ref, M_env t
  have hG_deriv : ∀ u ∈ Set.Ioo 0 T₀, HasDerivAt G_int (-M_env u) u := by
    intro u hu
    have hIcc_sub : Set.uIcc τ_ref u ⊆ Set.Ioo 0 T₀ := fun x hx =>
      ⟨lt_of_lt_of_le (lt_min hτ_ref_in.1 hu.1) hx.1,
        lt_of_le_of_lt hx.2 (max_lt hτ_ref_in.2 hu.2)⟩
    have hint_seg : IntervalIntegrable M_env volume τ_ref u :=
      (hM_int.mono_set hIcc_sub).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter M_env (nhds u) volume :=
      hM_cont.stronglyMeasurableAtFilter isOpen_Ioo u hu
    have hcont_u : ContinuousAt M_env u := hM_cont.continuousAt (isOpen_Ioo.mem_nhds hu)
    have hd_right : HasDerivAt (fun x : ℝ => ∫ t in τ_ref..x, M_env t) (M_env u) u :=
      intervalIntegral.integral_hasDerivAt_right hint_seg hmeas hcont_u
    have hsymm : G_int = fun x : ℝ => -∫ t in τ_ref..x, M_env t := by
      ext x; dsimp [G_int]; exact intervalIntegral.integral_symm τ_ref x
    rw [hsymm]
    exact hd_right.neg
  let Φ_s : ℝ → ℝ := fun s => G_int (τ s)
  have hΦ_deriv : ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1,
      HasDerivAt Φ_s (M_env (τ s) * (-deriv τ s)) s := by
    intro s hs
    have hd1 := (hG_deriv (τ s) (hτ_in s hs)).comp s ((hτ_diff s hs).differentiableAt (by simp)).hasDerivAt
    have hm : (-M_env (τ s)) * deriv τ s = M_env (τ s) * (-deriv τ s) := by ring
    rwa [hm] at hd1
  have hΦ_mono : MonotoneOn Φ_s (Set.Ico (1 / 2 : ℝ) 1) := by
    intro s₁ hs₁ s₂ hs₂ h12
    have hanti_neg : AntitoneOn (fun s => -Φ_s s) (Set.Icc s₁ s₂) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc s₁ s₂) ?_ ?_ ?_
      · intro s hs
        exact (hΦ_deriv s ⟨hs₁.1.trans hs.1, hs.2.trans_lt hs₂.2⟩).neg.continuousAt.continuousWithinAt
      · intro s hs
        have hsi := interior_subset hs
        exact (hΦ_deriv s ⟨hs₁.1.trans hsi.1, hsi.2.trans_lt hs₂.2⟩).neg.differentiableAt.differentiableWithinAt
      · intro s hs
        have hsi := interior_subset hs
        have hs_mem : s ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨hs₁.1.trans hsi.1, hsi.2.trans_lt hs₂.2⟩
        have hdn : HasDerivAt (fun r => -Φ_s r) (-(M_env (τ s) * (-deriv τ s))) s :=
          (hΦ_deriv s hs_mem).neg
        rw [hdn.deriv]
        have hnn : 0 ≤ M_env (τ s) * (-deriv τ s) :=
          mul_nonneg (hM_nn (τ s) (hτ_in s hs_mem)) (by linarith [hτ_deriv_neg s hs_mem])
        linarith
    have h := hanti_neg ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12
    linarith
  have hΦ_bdd : BddAbove (Φ_s '' Set.Ico (1 / 2 : ℝ) 1) := by
    refine ⟨∫ t in Set.Ioo 0 T₀, M_env t, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    dsimp [Φ_s, G_int]
    rw [intervalIntegral.integral_of_le (hτ_le_ref s hs)]
    refine setIntegral_mono_set hM_int ?_ ?_
    · exact Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioo) fun t ht =>
        hM_nn t ht
    · exact Filter.Eventually.of_forall fun t ht =>
        ⟨lt_of_lt_of_le (hτ_in s hs).1 ht.1.le, lt_of_le_of_lt ht.2 hτ_ref_in.2⟩
  have hstep_g : ∀ {s₁ s₂ : ℝ}, s₁ ∈ Set.Ico (1 / 2 : ℝ) 1 → s₂ ∈ Set.Ico (1 / 2 : ℝ) 1 →
      s₁ ≤ s₂ → |g_coord s₂ - g_coord s₁| ≤ Φ_s s₂ - Φ_s s₁ := by
    intro s₁ s₂ hs₁ hs₂ h12
    rw [abs_le]
    constructor
    · -- -(Φ_s s₂ - Φ_s s₁) ≤ g_coord s₂ - g_coord s₁, i.e. (-g_coord - Φ_s) antitone
      let ψ : ℝ → ℝ := fun s => -g_coord s - Φ_s s
      have hψ_anti : AntitoneOn ψ (Set.Icc s₁ s₂) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc s₁ s₂) ?_ ?_ ?_
        · intro s hs
          have hsm : s ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨hs₁.1.trans hs.1, hs.2.trans_lt hs₂.2⟩
          exact (((hg_diff s hsm).differentiableAt (by simp)).hasDerivAt.neg.sub
            (hΦ_deriv s hsm)).continuousAt.continuousWithinAt
        · intro s hs
          have hsi := interior_subset hs
          have hsm : s ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨hs₁.1.trans hsi.1, hsi.2.trans_lt hs₂.2⟩
          exact (((hg_diff s hsm).differentiableAt (by simp)).hasDerivAt.neg.sub
            (hΦ_deriv s hsm)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hsi := interior_subset hs
          have hsm : s ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨hs₁.1.trans hsi.1, hsi.2.trans_lt hs₂.2⟩
          have hd : HasDerivAt ψ (-deriv g_coord s - M_env (τ s) * (-deriv τ s)) s :=
            ((hg_diff s hsm).differentiableAt (by simp)).hasDerivAt.neg.sub (hΦ_deriv s hsm)
          rw [hd.deriv]
          have hbd := (abs_le.mp (hg_speed s hsm)).1
          linarith
      have h := hψ_anti ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12
      dsimp [ψ] at h; linarith
    · -- g_coord s₂ - g_coord s₁ ≤ Φ_s s₂ - Φ_s s₁, i.e. (g_coord - Φ_s) antitone
      let ψ : ℝ → ℝ := fun s => g_coord s - Φ_s s
      have hψ_anti : AntitoneOn ψ (Set.Icc s₁ s₂) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc s₁ s₂) ?_ ?_ ?_
        · intro s hs
          have hsm : s ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨hs₁.1.trans hs.1, hs.2.trans_lt hs₂.2⟩
          exact (((hg_diff s hsm).differentiableAt (by simp)).hasDerivAt.sub
            (hΦ_deriv s hsm)).continuousAt.continuousWithinAt
        · intro s hs
          have hsi := interior_subset hs
          have hsm : s ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨hs₁.1.trans hsi.1, hsi.2.trans_lt hs₂.2⟩
          exact (((hg_diff s hsm).differentiableAt (by simp)).hasDerivAt.sub
            (hΦ_deriv s hsm)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hsi := interior_subset hs
          have hsm : s ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨hs₁.1.trans hsi.1, hsi.2.trans_lt hs₂.2⟩
          have hd : HasDerivAt ψ (deriv g_coord s - M_env (τ s) * (-deriv τ s)) s :=
            ((hg_diff s hsm).differentiableAt (by simp)).hasDerivAt.sub (hΦ_deriv s hsm)
          rw [hd.deriv]
          have hbd := (abs_le.mp (hg_speed s hsm)).2
          linarith
      have h := hψ_anti ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12
      dsimp [ψ] at h; linarith
  -- Φ_s converges to sSup (Φ_s '' Ico (1/2) 1) as s → 1⁻, so g_coord is Cauchy along nhdsWithin 1 (Iio 1)
  let S_Φ : Set ℝ := Φ_s '' Set.Ico (1 / 2 : ℝ) 1
  have hS_ne : S_Φ.Nonempty := ⟨Φ_s (1 / 2), 1 / 2, hhalf_mem, rfl⟩
  let Φ_lim : ℝ := sSup S_Φ
  have hΦ_tend : Tendsto Φ_s (nhdsWithin 1 (Set.Iio 1)) (nhds Φ_lim) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨v, ⟨s₁, hs₁_mem, rfl⟩, hs₁_gt⟩ := (lt_csSup_iff hΦ_bdd hS_ne).mp
      (sub_lt_self Φ_lim hε)
    refine ⟨1 - s₁, sub_pos.mpr hs₁_mem.2, fun s₂ hs₂_lt hs₂_dist => ?_⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs₂_lt)] at hs₂_dist
    have hs₁_le_s₂ : s₁ ≤ s₂ := by linarith
    have hs₂_mem : s₂ ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨hs₁_mem.1.trans hs₁_le_s₂, hs₂_lt⟩
    have h_le : Φ_s s₂ ≤ Φ_lim := le_csSup hΦ_bdd ⟨s₂, hs₂_mem, rfl⟩
    have h_ge : Φ_s s₁ ≤ Φ_s s₂ := hΦ_mono hs₁_mem hs₂_mem hs₁_le_s₂
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h_le)]
    linarith
  have hg_cauchy : Cauchy (Filter.map g_coord (nhdsWithin 1 (Set.Iio 1))) := by
    have hne_bot : (nhdsWithin (1 : ℝ) (Set.Iio 1)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Iio]; exact le_rfl)
    rw [Metric.cauchy_iff]
    refine ⟨hne_bot.map _, fun ε hε => ?_⟩
    have hΦ_ev : ∀ᶠ s in nhdsWithin 1 (Set.Iio 1), dist (Φ_s s) Φ_lim < ε / 2 :=
      hΦ_tend.eventually (Metric.ball_mem_nhds Φ_lim (half_pos hε))
    have hIco_ev : ∀ᶠ s in nhdsWithin 1 (Set.Iio 1), s ∈ Set.Ico (1 / 2 : ℝ) 1 := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with s hs1 hs2
      exact ⟨hs2.le, hs1⟩
    refine ⟨g_coord '' {s ∈ Set.Ico (1 / 2 : ℝ) 1 | dist (Φ_s s) Φ_lim < ε / 2}, ?_, ?_⟩
    · rw [Filter.mem_map]
      filter_upwards [hIco_ev, hΦ_ev] with s hs1 hs2
      exact ⟨s, ⟨hs1, hs2⟩, rfl⟩
    · rintro _ ⟨s₁, ⟨hs₁_mem, hs₁_d⟩, rfl⟩ _ ⟨s₂, ⟨hs₂_mem, hs₂_d⟩, rfl⟩
      rw [Real.dist_eq] at hs₁_d hs₂_d ⊢
      rcases le_total s₁ s₂ with h12 | h21
      · have hst := hstep_g hs₁_mem hs₂_mem h12
        have hle1 := le_csSup hΦ_bdd ⟨s₁, hs₁_mem, rfl⟩
        have hle2 := le_csSup hΦ_bdd ⟨s₂, hs₂_mem, rfl⟩
        rw [abs_of_nonpos (sub_nonpos.mpr hle1)] at hs₁_d
        rw [abs_of_nonpos (sub_nonpos.mpr hle2)] at hs₂_d
        rw [abs_sub_comm]; linarith
      · have hst := hstep_g hs₂_mem hs₁_mem h21
        have hle1 := le_csSup hΦ_bdd ⟨s₁, hs₁_mem, rfl⟩
        have hle2 := le_csSup hΦ_bdd ⟨s₂, hs₂_mem, rfl⟩
        rw [abs_of_nonpos (sub_nonpos.mpr hle1)] at hs₁_d
        rw [abs_of_nonpos (sub_nonpos.mpr hle2)] at hs₂_d
        linarith
  exact cauchy_map_iff_exists_tendsto.mp hg_cauchy

set_option maxHeartbeats 600000 in
/-- Helper showing that `futureBoundary4 g T g_ext ι` cannot be nonempty for any proper `C⁰`
extension `ι` of a global `IsGlobalAsymptoticallyKasnerSpacetime4 C`. -/
lemma not_nonempty_futureBoundary4_of_globalAsymptoticallyKasner
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation g)
    (C : AsymptoticallyKasnerCollar4 g T)
    (hglob : IsGlobalAsymptoticallyKasnerSpacetime4 C)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext)
    (h_ext : IsProperC0Extension4 g g_ext ι) :
    ¬ (futureBoundary4 g T g_ext ι).Nonempty := by
  intro hfb_ne
  obtain ⟨p_ext, hp_fb⟩ := hfb_ne
  rcases hp_fb with ⟨hp_not_range, γ, hγ_smooth, hγ1, hγ_time, hγ_fut⟩
  -- Pick basepoint p_def ∈ M (since (1/2) ∈ [0, 1))
  have hhalf_01 : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let p_def : M := (hγ_fut (1 / 2) hhalf_01).choose
  let q : ℝ → M := fun s => if hs : s ∈ Set.Ico (0 : ℝ) 1 then (hγ_fut s hs).choose else p_def
  have hq_spec : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      q s ∈ C.chart.source ∧ ι (q s) = γ s ∧
      g_ext.form (ι (q s)) (mfderiv I₄ I₄ ι (q s) (T.field (q s)))
        (curveVelocity (I := I₄) γ s) < 0 := by
    intro s hs
    have hdef : q s = (hγ_fut s hs).choose := by simp only [q, hs, ↓reduceDIte]
    rw [hdef, hglob.hsource_univ]
    exact ⟨Set.mem_univ _, (hγ_fut s hs).choose_spec.1, (hγ_fut s hs).choose_spec.2⟩
  -- Smoothness and velocity of q and Y = C.chart ∘ q at every s ∈ [1/2, 1)
  let Y : ℝ → Vec4 := fun s => C.chart (q s)
  let τ_fn : ℝ → ℝ := fun s => (Y s) 0
  let X_fn : ℝ → Vec3 := fun s => spatialProj4 (Y s)
  have hY_smooth_step : ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1,
      ContDiffAt ℝ (⊤ : ℕ∞) Y s ∧
      τ_fn s ∈ Set.Ioo 0 C.T₀ ∧
      deriv τ_fn s < 0 ∧
      ∑ i : Fin 3, ∑ j : Fin 3,
        Real.rpow (τ_fn s) (C.α_exp i (X_fn s) + C.α_exp j (X_fn s)) *
          C.A_sp (τ_fn s) (X_fn s) i j * (deriv Y s) i.succ * (deriv Y s) j.succ <
        (Real.rpow (τ_fn s) (2 * C.q_exp (X_fn s)) * (C.N_lapse (τ_fn s) (X_fn s)) ^ 2) *
          (deriv τ_fn s) ^ 2 := by
    intro s hs
    have hs01 : s ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    obtain ⟨hq_src, hι_q, hfut_q⟩ := hq_spec s hs01
    let c_e := chartAt Vec4 (γ s)
    have hc_e : c_e ∈ IsManifold.maximalAtlas I₄ ∞ M_ext :=
      IsManifold.chart_mem_maximalAtlas (γ s)
    let cp_s := pullbackChart4 h_ext c_e hc_e (q s)
    have hcp_s : cp_s ∈ IsManifold.maximalAtlas I₄ ∞ M :=
      pullbackChart4_mem_maximalAtlas h_ext c_e hc_e (q s)
    have hγs_src : γ s ∈ c_e.source := mem_chart_source Vec4 (γ s)
    have hcs_tgt : c_e (γ s) ∈ cp_s.target :=
      ⟨c_e.map_source hγs_src, ⟨q s, by rw [hι_q, c_e.left_inv hγs_src]⟩⟩
    let U_loc : Set ℝ := Set.Ioo (1 / 4 : ℝ) 1 ∩ (γ ⁻¹' c_e.source)
    have hU_open : IsOpen U_loc :=
      isOpen_Ioo.inter (c_e.open_source.preimage hγ_smooth.continuous)
    have hs_U : s ∈ U_loc := ⟨⟨by linarith [hs.1], hs.2⟩, hγs_src⟩
    let q_loc : ℝ → M := fun r => cp_s.symm (c_e (γ r))
    have hev_q : q =ᶠ[𝓝 s] q_loc := by
      filter_upwards [hU_open.mem_nhds hs_U] with r ⟨hr_Ioo, hr_src⟩
      have hr01 : r ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hr_Ioo.1], hr_Ioo.2⟩
      obtain ⟨_, hι_r, _⟩ := hq_spec r hr01
      have hcr_tgt : c_e (γ r) ∈ cp_s.target :=
        ⟨c_e.map_source hr_src, ⟨q r, by rw [hι_r, c_e.left_inv hr_src]⟩⟩
      apply h_ext.injective
      rw [hι_r, pullbackChart4_symm_ι h_ext c_e hc_e (q s) hcr_tgt, c_e.left_inv hr_src]
    have hqloc_cm : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ q_loc s :=
      (contMDiffAt_symm_of_mem_maximalAtlas hcp_s hcs_tgt).comp s
        ((contMDiffAt_of_mem_maximalAtlas hc_e hγs_src).comp s hγ_smooth.contMDiffAt)
    have hq_cm : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ q s :=
      hqloc_cm.congr_of_eventuallyEq hev_q
    have hY_cm : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ Y s :=
      (contMDiffAt_of_mem_maximalAtlas C.chart_mem hq_src).comp s hq_cm
    have hY_cd : ContDiffAt ℝ (⊤ : ℕ∞) Y s := contMDiffAt_iff_contDiffAt.mp hY_cm
    have hY_tgt : Y s ∈ C.chart.target := C.chart.map_source hq_src
    rw [C.htarget] at hY_tgt
    -- Pushforward of curveVelocity q s under ι equals curveVelocity γ s
    have hι_q_ev : (ι ∘ q) =ᶠ[𝓝 s] γ := by
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith [hs.1], hs.2⟩ : s ∈ Set.Ioo 0 1)] with r hr
      exact (hq_spec r ⟨hr.1.le, hr.2⟩).2.1
    have hpush_vel : mfderiv I₄ I₄ ι (q s) (curveVelocity (I := I₄) q s) =
        curveVelocity (I := I₄) γ s := by
      have hcomp := mfderiv_comp s
        (h_ext.smooth_emb.contMDiffAt.mdifferentiableAt (by simp))
        (hq_cm.mdifferentiableAt (by simp))
      have h1 : mfderiv I₄ I₄ ι (q s) (curveVelocity (I := I₄) q s) =
          mfderiv 𝓘(ℝ, ℝ) I₄ (ι ∘ q) s (1 : ℝ) := by
        dsimp [curveVelocity]; rw [hcomp]; rfl
      rw [h1, hι_q_ev.mfderiv_eq, hι_q]; rfl
    have hq_time : g.form (q s) (curveVelocity (I := I₄) q s) (curveVelocity (I := I₄) q s) < 0 := by
      rw [← h_ext.isometry, hpush_vel, hι_q]; exact hγ_time s ⟨hs01.1, hs01.2.le⟩
    have hq_fut : g.form (q s) (T.field (q s)) (curveVelocity (I := I₄) q s) < 0 := by
      rw [← h_ext.isometry, hpush_vel]; exact hfut_q
    obtain ⟨hw0, hsp_lt⟩ := (collar_futureTimelike_iff4 C hq_src (curveVelocity (I := I₄) q s)).mp
      ⟨hq_time, hq_fut⟩
    have hvel_Y : mvfderiv I₄ C.chart (q s) (curveVelocity (I := I₄) q s) = deriv Y s := by
      have hcomp := mfderiv_comp s
        ((contMDiffAt_of_mem_maximalAtlas C.chart_mem hq_src).mdifferentiableAt (by simp))
        (hq_cm.mdifferentiableAt (by simp))
      have h1 : mfderiv I₄ I₄ C.chart (q s) (curveVelocity (I := I₄) q s) =
          mfderiv 𝓘(ℝ, ℝ) I₄ (C.chart ∘ q) s (1 : ℝ) := by
        dsimp [curveVelocity]; rw [hcomp]; rfl
      unfold mvfderiv
      change mfderiv I₄ I₄ C.chart (q s) (curveVelocity (I := I₄) q s) = deriv Y s
      rw [h1, mfderiv_eq_fderiv]
      exact (hY_cd.differentiableAt (by simp)).hasDerivAt.deriv
    have hdτ_eq : deriv τ_fn s = (deriv Y s) 0 := by
      have hd := ((coordCLM4 0).hasFDerivAt.comp s
        (hY_cd.differentiableAt (by simp)).hasFDerivAt).hasDerivAt
      have hfn : τ_fn = ((coordCLM4 0) ∘ Y) := rfl
      rw [hfn, hd.deriv]; simp [coordCLM4]
    rw [hvel_Y] at hw0 hsp_lt
    rw [← hdτ_eq] at hw0 hsp_lt
    exact ⟨hY_cd, hY_tgt.1, hw0, hsp_lt⟩
  have hτ_diff : ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1, ContDiffAt ℝ (⊤ : ℕ∞) τ_fn s := fun s hs =>
    (coordCLM4 0).contDiff.contDiffAt.comp s (hY_smooth_step s hs).1
  have hX_coord_diff : ∀ (i : Fin 3), ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1,
      ContDiffAt ℝ (⊤ : ℕ∞) (fun r => (Y r) i.succ) s ∧
      deriv (fun r => (Y r) i.succ) s = (deriv Y s) i.succ := by
    intro i s hs
    have hcd := (coordCLM4 i.succ).contDiff.contDiffAt.comp s (hY_smooth_step s hs).1
    have hd := ((coordCLM4 i.succ).hasFDerivAt.comp s
      ((hY_smooth_step s hs).1.differentiableAt (by simp)).hasFDerivAt).hasDerivAt
    have hfn : (fun r => (Y r) i.succ) = ((coordCLM4 i.succ) ∘ Y) := rfl
    refine ⟨hcd, ?_⟩
    rw [hfn, hd.deriv]; simp [coordCLM4]
  -- Unpack global integrable speed envelopes
  obtain ⟨j_lead, M_speed, hMs_cont, hMs_int, hMs_nn, hMs_est, hMR_ex⟩ :=
    hglob.hexists_speed_env
  -- Step 1: j_lead coordinate converges as s → 1⁻, hence is bounded on [1/2, 1)
  have hj_speed : ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1,
      |deriv (fun r => (Y r) j_lead.succ) s| ≤ M_speed (τ_fn s) * (-deriv τ_fn s) := by
    intro s hs
    obtain ⟨_, hτ_in, hτ_neg, hsp_lt⟩ := hY_smooth_step s hs
    rw [(hX_coord_diff j_lead s hs).2]
    let ξ : Vec3 := spatialProj4 (deriv Y s)
    have hξ_apply : ∀ i : Fin 3, ξ i = (deriv Y s) i.succ := fun _ => rfl
    have hest := hMs_est (τ_fn s) hτ_in (X_fn s) ξ
    have hX_U : X_fn s ∈ C.U_sp := by rw [hglob.hU_univ]; exact Set.mem_univ _
    have hlap_pos : 0 < Real.rpow (τ_fn s) (C.q_exp (X_fn s)) * C.N_lapse (τ_fn s) (X_fn s) :=
      mul_pos (Real.rpow_pos_of_pos hτ_in.1 _) (C.hN_pos (τ_fn s) hτ_in (X_fn s) hX_U)
    have hlap_sq : (Real.rpow (τ_fn s) (C.q_exp (X_fn s)) * C.N_lapse (τ_fn s) (X_fn s)) ^ 2 =
        Real.rpow (τ_fn s) (2 * C.q_exp (X_fn s)) * (C.N_lapse (τ_fn s) (X_fn s)) ^ 2 := by
      rw [mul_pow]; congr 1
      simp only [real_rpow_eq_pow]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ_in.1.le]; congr 1; push_cast; ring
    have hMs_nn_s : 0 ≤ M_speed (τ_fn s) := hMs_nn (τ_fn s) hτ_in
    have hsq_bd : (ξ j_lead * (Real.rpow (τ_fn s) (C.q_exp (X_fn s)) *
        C.N_lapse (τ_fn s) (X_fn s))) ^ 2 ≤
        (M_speed (τ_fn s) * (-deriv τ_fn s) *
          (Real.rpow (τ_fn s) (C.q_exp (X_fn s)) * C.N_lapse (τ_fn s) (X_fn s))) ^ 2 := by
      have h1 : (M_speed (τ_fn s)) ^ 2 *
          (∑ i : Fin 3, ∑ j : Fin 3,
            Real.rpow (τ_fn s) (C.α_exp i (X_fn s) + C.α_exp j (X_fn s)) *
              C.A_sp (τ_fn s) (X_fn s) i j * ξ i * ξ j) ≤
          (M_speed (τ_fn s)) ^ 2 *
            ((Real.rpow (τ_fn s) (2 * C.q_exp (X_fn s)) * (C.N_lapse (τ_fn s) (X_fn s)) ^ 2) *
              (deriv τ_fn s) ^ 2) :=
        mul_le_mul_of_nonneg_left hsp_lt.le (sq_nonneg _)
      have h2 := hest.trans h1
      have hrhs : (M_speed (τ_fn s) * (-deriv τ_fn s) *
          (Real.rpow (τ_fn s) (C.q_exp (X_fn s)) * C.N_lapse (τ_fn s) (X_fn s))) ^ 2 =
          (M_speed (τ_fn s)) ^ 2 *
            ((Real.rpow (τ_fn s) (2 * C.q_exp (X_fn s)) * (C.N_lapse (τ_fn s) (X_fn s)) ^ 2) *
              (deriv τ_fn s) ^ 2) := by
        rw [mul_pow, mul_pow, hlap_sq]; ring
      rwa [← hrhs] at h2
    have hsq_cancel : (ξ j_lead) ^ 2 ≤ (M_speed (τ_fn s) * (-deriv τ_fn s)) ^ 2 := by
      rw [mul_pow (ξ j_lead), mul_pow (M_speed (τ_fn s) * (-deriv τ_fn s))] at hsq_bd
      exact le_of_mul_le_mul_right hsq_bd (sq_pos_of_pos hlap_pos)
    have hrhs_nn : 0 ≤ M_speed (τ_fn s) * (-deriv τ_fn s) :=
      mul_nonneg hMs_nn_s (by linarith)
    rw [← hξ_apply j_lead, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt hsq_cancel
  obtain ⟨L_lead, hlead_tend⟩ := tendsto_coord_of_integrable_speed_envelope C.hT₀_pos
    hMs_cont hMs_int hMs_nn hτ_diff (fun s hs => (hX_coord_diff j_lead s hs).1)
    (fun s hs => (hY_smooth_step s hs).2.1) (fun s hs => (hY_smooth_step s hs).2.2.1) hj_speed
  -- Extract s₀ ∈ [1/2, 1) such that |(X_fn s) j_lead| ≤ |L_lead| + 1 for all s ∈ [s₀, 1)
  have hlead_ev : ∀ᶠ s in nhdsWithin 1 (Set.Iio 1),
      dist ((Y s) j_lead.succ) L_lead < 1 :=
    hlead_tend.eventually (Metric.ball_mem_nhds L_lead zero_lt_one)
  rw [eventually_nhdsWithin_iff] at hlead_ev
  obtain ⟨δ_lead, hδ_lead_pos, hδ_lead_prop⟩ := Metric.eventually_nhds_iff.mp hlead_ev
  let s₀ : ℝ := max (1 / 2 : ℝ) (1 - δ_lead / 2)
  have hs₀_lt1 : s₀ < 1 := max_lt (by norm_num) (by linarith)
  have hs₀_ge_half : (1 / 2 : ℝ) ≤ s₀ := le_max_left _ _
  -- Extend slab bound to all of [1/2, 1) by compactness of [1/2, s₀]
  have hlead_cont_prefix : ContinuousOn (fun s : ℝ => |(Y s) j_lead.succ|) (Set.Icc (1 / 2 : ℝ) s₀) := by
    intro s hs
    exact ((hX_coord_diff j_lead s ⟨hs.1, hs.2.trans_lt hs₀_lt1⟩).1.continuousAt.abs).continuousWithinAt
  obtain ⟨s_max, hs_max_mem, hs_max_ge⟩ := isCompact_Icc.exists_isMaxOn
    ⟨1 / 2, le_rfl, hs₀_ge_half⟩ hlead_cont_prefix
  let R_slab : ℝ := max (|(Y s_max) j_lead.succ| + 1) (|L_lead| + 1)
  have hR_slab_pos : 0 < R_slab := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hslab_all : ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1, |(X_fn s) j_lead| ≤ R_slab := by
    intro s hs
    change |(Y s) j_lead.succ| ≤ R_slab
    by_cases hle : s ≤ s₀
    · have h1 : |(Y s) j_lead.succ| ≤ |(Y s_max) j_lead.succ| := hs_max_ge ⟨hs.1, hle⟩
      have h2 : |(Y s_max) j_lead.succ| + 1 ≤ R_slab := le_max_left _ _
      linarith
    · push Not at hle
      have hd : dist s 1 < δ_lead := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]
        have : 1 - δ_lead / 2 ≤ s₀ := le_max_right _ _
        linarith
      have h1 := hδ_lead_prop hd hs.2
      rw [Real.dist_eq] at h1
      have htri : |(Y s) j_lead.succ| ≤ |(Y s) j_lead.succ - L_lead| + |L_lead| := by
        have heq : (Y s) j_lead.succ = ((Y s) j_lead.succ - L_lead) + L_lead := by ring
        (conv_lhs => rw [heq]); exact abs_add_le _ _
      have h2 : |L_lead| + 1 ≤ R_slab := le_max_right _ _
      linarith
  -- Step 2: Full ℝ³ spatial limit x_star via M_R on the slab |x j_lead| ≤ R_slab
  obtain ⟨M_R, hMR_cont, hMR_int, hMR_nn, hMR_est⟩ := hMR_ex R_slab hR_slab_pos
  have hall_coord_speed : ∀ (i : Fin 3), ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1,
      |deriv (fun r => (Y r) i.succ) s| ≤ M_R (τ_fn s) * (-deriv τ_fn s) := by
    intro i s hs
    obtain ⟨_, hτ_in, hτ_neg, hsp_lt⟩ := hY_smooth_step s hs
    rw [(hX_coord_diff i s hs).2]
    let ξ : Vec3 := spatialProj4 (deriv Y s)
    have hest := hMR_est (τ_fn s) hτ_in (X_fn s) ξ (hslab_all s hs)
    have hX_U : X_fn s ∈ C.U_sp := by rw [hglob.hU_univ]; exact Set.mem_univ _
    have hlap_pos : 0 < Real.rpow (τ_fn s) (C.q_exp (X_fn s)) * C.N_lapse (τ_fn s) (X_fn s) :=
      mul_pos (Real.rpow_pos_of_pos hτ_in.1 _) (C.hN_pos (τ_fn s) hτ_in (X_fn s) hX_U)
    have hlap_sq : (Real.rpow (τ_fn s) (C.q_exp (X_fn s)) * C.N_lapse (τ_fn s) (X_fn s)) ^ 2 =
        Real.rpow (τ_fn s) (2 * C.q_exp (X_fn s)) * (C.N_lapse (τ_fn s) (X_fn s)) ^ 2 := by
      rw [mul_pow]; congr 1
      simp only [real_rpow_eq_pow]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ_in.1.le]; congr 1; push_cast; ring
    have hMR_nn_s : 0 ≤ M_R (τ_fn s) := hMR_nn (τ_fn s) hτ_in
    have hsq_bd : (‖ξ‖ * (Real.rpow (τ_fn s) (C.q_exp (X_fn s)) *
        C.N_lapse (τ_fn s) (X_fn s))) ^ 2 ≤
        (M_R (τ_fn s) * (-deriv τ_fn s) *
          (Real.rpow (τ_fn s) (C.q_exp (X_fn s)) * C.N_lapse (τ_fn s) (X_fn s))) ^ 2 := by
      have h1 : (M_R (τ_fn s)) ^ 2 *
          (∑ a : Fin 3, ∑ b : Fin 3,
            Real.rpow (τ_fn s) (C.α_exp a (X_fn s) + C.α_exp b (X_fn s)) *
              C.A_sp (τ_fn s) (X_fn s) a b * ξ a * ξ b) ≤
          (M_R (τ_fn s)) ^ 2 *
            ((Real.rpow (τ_fn s) (2 * C.q_exp (X_fn s)) * (C.N_lapse (τ_fn s) (X_fn s)) ^ 2) *
              (deriv τ_fn s) ^ 2) :=
        mul_le_mul_of_nonneg_left hsp_lt.le (sq_nonneg _)
      have h2 := hest.trans h1
      have hrhs : (M_R (τ_fn s) * (-deriv τ_fn s) *
          (Real.rpow (τ_fn s) (C.q_exp (X_fn s)) * C.N_lapse (τ_fn s) (X_fn s))) ^ 2 =
          (M_R (τ_fn s)) ^ 2 *
            ((Real.rpow (τ_fn s) (2 * C.q_exp (X_fn s)) * (C.N_lapse (τ_fn s) (X_fn s)) ^ 2) *
              (deriv τ_fn s) ^ 2) := by
        rw [mul_pow, mul_pow, hlap_sq]; ring
      rwa [← hrhs] at h2
    have hsq_cancel : ‖ξ‖ ^ 2 ≤ (M_R (τ_fn s) * (-deriv τ_fn s)) ^ 2 := by
      rw [mul_pow ‖ξ‖, mul_pow (M_R (τ_fn s) * (-deriv τ_fn s))] at hsq_bd
      exact le_of_mul_le_mul_right hsq_bd (sq_pos_of_pos hlap_pos)
    have hrhs_nn : 0 ≤ M_R (τ_fn s) * (-deriv τ_fn s) :=
      mul_nonneg hMR_nn_s (by linarith)
    have hnorm_le : ‖ξ‖ ≤ M_R (τ_fn s) * (-deriv τ_fn s) := by
      rw [← Real.sqrt_sq (norm_nonneg ξ), ← Real.sqrt_sq hrhs_nn]
      exact Real.sqrt_le_sqrt hsq_cancel
    exact (abs_apply_le_norm3 ξ i).trans hnorm_le
  have hcoord_lim : ∀ i : Fin 3,
      ∃ L_i : ℝ, Tendsto (fun r => (Y r) i.succ) (nhdsWithin 1 (Set.Iio 1)) (nhds L_i) :=
    fun i => tendsto_coord_of_integrable_speed_envelope C.hT₀_pos hMR_cont hMR_int hMR_nn
      hτ_diff (fun s hs => (hX_coord_diff i s hs).1)
      (fun s hs => (hY_smooth_step s hs).2.1) (fun s hs => (hY_smooth_step s hs).2.2.1)
      (hall_coord_speed i)
  let x_star : Vec3 := WithLp.toLp 2 (fun i : Fin 3 => (hcoord_lim i).choose)
  have hX_tend : Tendsto X_fn (nhdsWithin 1 (Set.Iio 1)) (nhds x_star) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun i => (hcoord_lim i).choose_spec)
  -- Step 3: τ_fn s → 0 as s → 1⁻
  have hτ_anti_on : StrictAntiOn τ_fn (Set.Ico (1 / 2 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico (1 / 2) 1) ?_ ?_
    · intro s hs; exact (hτ_diff s hs).continuousAt.continuousWithinAt
    · intro s hs; exact (hY_smooth_step s (interior_subset hs)).2.2.1
  let S_τ : Set ℝ := τ_fn '' Set.Ico (1 / 2 : ℝ) 1
  have hS_τ_ne : S_τ.Nonempty := ⟨τ_fn (1 / 2), 1 / 2, ⟨le_rfl, by norm_num⟩, rfl⟩
  have hS_τ_bdd : BddBelow S_τ := by
    refine ⟨0, ?_⟩; rintro _ ⟨s, hs, rfl⟩; exact (hY_smooth_step s hs).2.1.1.le
  let τ_lim : ℝ := sInf S_τ
  have hτ_lim_nn : 0 ≤ τ_lim :=
    le_csInf hS_τ_ne (by rintro _ ⟨s, hs, rfl⟩; exact (hY_smooth_step s hs).2.1.1.le)
  have hτ_tend : Tendsto τ_fn (nhdsWithin 1 (Set.Iio 1)) (nhds τ_lim) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨v, ⟨s₁, hs₁_mem, rfl⟩, hs₁_lt⟩ := (csInf_lt_iff hS_τ_bdd hS_τ_ne).mp
      (lt_add_of_pos_right τ_lim hε)
    refine ⟨1 - s₁, sub_pos.mpr hs₁_mem.2, fun s₂ hs₂_lt hs₂_dist => ?_⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs₂_lt)] at hs₂_dist
    have hs₁_le_s₂ : s₁ ≤ s₂ := by linarith
    have hs₂_mem : s₂ ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨hs₁_mem.1.trans hs₁_le_s₂, hs₂_lt⟩
    have h_ge : τ_lim ≤ τ_fn s₂ := csInf_le hS_τ_bdd ⟨s₂, hs₂_mem, rfl⟩
    have h_le : τ_fn s₂ ≤ τ_fn s₁ := hτ_anti_on.antitoneOn hs₁_mem hs₂_mem hs₁_le_s₂
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h_ge)]
    linarith
  have hτ_lim_eq : τ_lim = 0 := by
    by_contra hne0
    have hτ_lim_pos : 0 < τ_lim := lt_of_le_of_ne hτ_lim_nn (Ne.symm hne0)
    have hτ_lim_lt : τ_lim < C.T₀ := by
      have h1 : τ_lim ≤ τ_fn (1 / 2) := csInf_le hS_τ_bdd ⟨1 / 2, ⟨le_rfl, by norm_num⟩, rfl⟩
      exact lt_of_le_of_lt h1 (hY_smooth_step (1 / 2) ⟨le_rfl, by norm_num⟩).2.1.2
    let y_lim : Vec4 := joinTimeSpatial4 τ_lim x_star
    have hy_lim_tgt : y_lim ∈ C.chart.target := by
      rw [C.htarget, hglob.hU_univ]; exact ⟨⟨hτ_lim_pos, hτ_lim_lt⟩, Set.mem_univ _⟩
    have hY_lim : Tendsto Y (nhdsWithin 1 (Set.Iio 1)) (nhds y_lim) := by
      have heq : Y = fun s => joinTimeSpatial4 (τ_fn s) (X_fn s) := by
        ext s : 1; exact (joinTimeSpatial4_spatialProj4 (Y s)).symm
      rw [heq]
      exact continuous_joinTimeSpatial4.continuousAt.tendsto.comp
        (hτ_tend.prodMk_nhds hX_tend)
    have hq_lim : Tendsto q (nhdsWithin 1 (Set.Iio 1)) (nhds (C.chart.symm y_lim)) := by
      have heq_ev : q =ᶠ[nhdsWithin 1 (Set.Iio 1)] fun s => C.chart.symm (Y s) := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 1))] with s hs1 hs0
        exact (C.chart.left_inv (hq_spec s ⟨hs0.le, hs1⟩).1).symm
      exact (((C.chart.continuousOn_symm.continuousAt
        (C.chart.open_target.mem_nhds hy_lim_tgt)).tendsto.comp hY_lim).congr' heq_ev.symm)
    have hιq_lim : Tendsto (ι ∘ q) (nhdsWithin 1 (Set.Iio 1))
        (nhds (ι (C.chart.symm y_lim))) :=
      h_ext.smooth_emb.continuous.continuousAt.tendsto.comp hq_lim
    have hγ_lim : Tendsto (ι ∘ q) (nhdsWithin 1 (Set.Iio 1)) (nhds p_ext) := by
      have heq_ev : (ι ∘ q) =ᶠ[nhdsWithin 1 (Set.Iio 1)] γ := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 1))] with s hs1 hs0
        exact (hq_spec s ⟨hs0.le, hs1⟩).2.1
      rw [← hγ1]
      exact (hγ_smooth.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        heq_ev.symm
    have hne_bot : (nhdsWithin (1 : ℝ) (Set.Iio 1)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Iio]; exact le_rfl)
    have hp_eq : p_ext = ι (C.chart.symm y_lim) :=
      tendsto_nhds_unique' hne_bot hγ_lim hιq_lim
    exact hp_not_range ⟨C.chart.symm y_lim, hp_eq.symm⟩
  rw [hτ_lim_eq] at hτ_tend
  have hY_tend0 : Tendsto Y (nhdsWithin 1 (Set.Iio 1)) (nhds (joinTimeSpatial4 0 x_star)) := by
    have heq : Y = fun s => joinTimeSpatial4 (τ_fn s) (X_fn s) := by
      ext s : 1; exact (joinTimeSpatial4_spatialProj4 (Y s)).symm
    rw [heq]
    exact continuous_joinTimeSpatial4.continuousAt.tendsto.comp (hτ_tend.prodMk_nhds hX_tend)
  -- Therefore p_ext ∈ kasnerCrushingFutureBoundary4 g T C g_ext ι, contradicting Part 1!
  have hp_k : p_ext ∈ kasnerCrushingFutureBoundary4 g T C g_ext ι := by
    refine ⟨hp_not_range, γ, x_star, 1 / 2, hγ_smooth, hγ1, ?_, hhalf_01, hγ_time, hγ_fut,
      q, fun s hs => ⟨(hq_spec s ⟨by linarith [hs.1], hs.2⟩).1,
        (hq_spec s ⟨by linarith [hs.1], hs.2⟩).2.1⟩, hY_tend0⟩
    rw [hglob.hU_univ]; exact Set.mem_univ _
  have hempty := kasnerCrushingFutureBoundary4_eq_empty g T C g_ext ι h_ext
  rw [hempty] at hp_k
  exact Set.notMem_empty p_ext hp_k

/-- **Part 2 of the Headline Theorem (`not_isFutureC0Extendible4_of_globalAsymptoticallyKasner`):**
Every smooth 4D time-oriented Lorentzian manifold `(M, g, T)` carrying a global non-compact
asymptotically Kasner-like structure `IsGlobalAsymptoticallyKasnerSpacetime4 C` on `(0, T₀) × ℝ³`
is globally future `C⁰`-inextendible (`¬ IsFutureC0Extendible4 g T`). -/
theorem not_isFutureC0Extendible4_of_globalAsymptoticallyKasner
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation g)
    (C : AsymptoticallyKasnerCollar4 g T)
    (hglob : IsGlobalAsymptoticallyKasnerSpacetime4 C) :
    ¬ IsFutureC0Extendible4 g T := by
  rintro ⟨M_ext, ts_ext, hT2_ext, cs_ext, hMan_ext, hConn_ext, g_ext, ι, h_ext, hfb_ne⟩
  exact @not_nonempty_futureBoundary4_of_globalAsymptoticallyKasner M _ _ _ _ g T C hglob
    M_ext ts_ext hT2_ext cs_ext hMan_ext hConn_ext g_ext ι h_ext hfb_ne

/-! ### 4. Direct Specialization to Local and Global `FournodavlosLukCollar4` -/

/-- On the vacuum Kasner circle `p₀ + p₁ + p₂ = 1`, `p₀² + p₁² + p₂² = 1` with `p₀ < p₁ < p₂ < 1`,
every exponent satisfies `-1 / 3 ≤ p_i < 1` and the smallest exponent satisfies `p₀ < 0`. -/
lemma kasner_circle_ordered_bounds {p : Fin 3 → ℝ}
    (hsum : ∑ i : Fin 3, p i = 1) (hsq : ∑ i : Fin 3, (p i) ^ 2 = 1)
    (hord : p 0 < p 1 ∧ p 1 < p 2 ∧ p 2 < 1) :
    p 0 < 0 ∧ ∀ i : Fin 3, -1 / 3 ≤ p i ∧ p i < 1 := by
  simp only [Fin.sum_univ_three] at hsum hsq
  have hp0_neg : p 0 < 0 := by
    have hpair : 2 * (p 0 * p 1 + p 0 * p 2 + p 1 * p 2) = 0 := by
      nlinarith [hsum, hsq]
    by_contra hge0; push Not at hge0
    have hp1_pos : 0 < p 1 := lt_of_le_of_lt hge0 hord.1
    have hp2_pos : 0 < p 2 := hp1_pos.trans hord.2.1
    nlinarith [mul_nonneg hge0 hp1_pos.le, mul_nonneg hge0 hp2_pos.le, mul_pos hp1_pos hp2_pos, hpair]
  refine ⟨hp0_neg, fun i => ?_⟩
  fin_cases i
  · change -1 / 3 ≤ p 0 ∧ p 0 < 1
    refine ⟨?_, hord.1.trans (hord.2.1.trans hord.2.2)⟩
    have hcs : (p 1 - p 2) ^ 2 ≥ 0 := sq_nonneg _
    have hquad : (3 * p 0 + 1) * (1 - p 0) ≥ 0 := by nlinarith [hsum, hsq, hcs]
    have h1_pos : 0 < 1 - p 0 := by linarith [hp0_neg]
    nlinarith
  · change -1 / 3 ≤ p 1 ∧ p 1 < 1
    refine ⟨?_, hord.2.1.trans hord.2.2⟩
    have hcs : (p 0 - p 2) ^ 2 ≥ 0 := sq_nonneg _
    have hquad : (3 * p 1 + 1) * (1 - p 1) ≥ 0 := by nlinarith [hsum, hsq, hcs]
    have h1_pos : 0 < 1 - p 1 := by linarith [hord.2.1, hord.2.2]
    nlinarith
  · change -1 / 3 ≤ p 2 ∧ p 2 < 1
    refine ⟨?_, hord.2.2⟩
    have hcs : (p 0 - p 1) ^ 2 ≥ 0 := sq_nonneg _
    have hquad : (3 * p 2 + 1) * (1 - p 2) ≥ 0 := by nlinarith [hsum, hsq, hcs]
    have h1_pos : 0 < 1 - p 2 := by linarith [hord.2.2]
    nlinarith

/-- Mean-value log-Lipschitz bound for `u ↦ t ^ u` when `0 < t ≤ 1` and `u, v ≥ 0`:
`|t ^ u - t ^ v| ≤ |Real.log t| * |u - v|`. -/
lemma abs_rpow_sub_le_abs_log_mul {t u v : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.rpow t u - Real.rpow t v| ≤ |Real.log t| * |u - v| := by
  rcases eq_or_lt_of_le ht1 with rfl | ht_lt1
  · simp [Real.log_one]
  · have hlog_neg : Real.log t < 0 := Real.log_neg ht0 ht_lt1
    have hw : ∀ x y : ℝ, 0 ≤ x → x ≤ y →
        |Real.rpow t x - Real.rpow t y| ≤ (-Real.log t) * (y - x) := by
      intro x y hx hxy
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · simp
      · let f : ℝ → ℝ := fun s => Real.exp (s * Real.log t)
        have hf_eq : ∀ s : ℝ, Real.rpow t s = f s := fun s => by
          simp only [real_rpow_eq_pow, Real.rpow_def_of_pos ht0, f, mul_comm]
        rw [hf_eq x, hf_eq y]
        have hf_hd : ∀ s : ℝ, HasDerivAt f (Real.log t * f s) s := fun s => by
          have h1 : HasDerivAt f (f s * ((1 : ℝ) * Real.log t)) s :=
            ((hasDerivAt_id s).mul_const (Real.log t)).exp
          have hm : f s * ((1 : ℝ) * Real.log t) = Real.log t * f s := by ring
          rwa [hm] at h1
        have hf_cont : ContinuousOn f (Set.Icc x y) := fun s _ =>
          (hf_hd s).continuousAt.continuousWithinAt
        have hf_diff : DifferentiableOn ℝ f (Set.Ioo x y) := fun s _ =>
          (hf_hd s).differentiableAt.differentiableWithinAt
        obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope f hlt hf_cont hf_diff
        rw [(hf_hd c).deriv] at hc_eq
        have hfc_pos : 0 < f c := Real.exp_pos _
        have hfc_le1 : f c ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos (hx.trans hc_mem.1.le) hlog_neg.le)
        have hdiff_eq : f y - f x = (Real.log t * f c) * (y - x) :=
          ((eq_div_iff (sub_pos.mpr hlt).ne').mp hc_eq).symm
        have hneg_diff : f x - f y = (-Real.log t) * f c * (y - x) := by linarith
        have hnn_diff : 0 ≤ f x - f y := by
          rw [hneg_diff]
          exact mul_nonneg (mul_nonneg (by linarith) hfc_pos.le) (sub_nonneg.mpr hlt.le)
        rw [abs_of_nonneg hnn_diff, hneg_diff]
        have h1 : (-Real.log t) * f c ≤ (-Real.log t) * 1 :=
          mul_le_mul_of_nonneg_left hfc_le1 (by linarith)
        nlinarith [sub_pos.mpr hlt]
    rw [abs_of_neg hlog_neg]
    rcases le_total u v with huv | hvu
    · rw [abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
      exact hw u v hu huv
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact hw v u hv hvu

/-- Canonical conversion of any synchronous non-diagonal `F : FournodavlosLukCollar4 g` with
future-crushing orientation `g(T, -∂_t) < 0` into an `AsymptoticallyKasnerCollar4 g T`. -/
def fournodavlosLukToAsymptoticallyKasnerCollar4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} (T : TimeOrientation g)
    (F : FournodavlosLukCollar4 g)
    (htime_orient : ∀ y ∈ F.chart.target,
      let q := F.chart.symm y
      g.form q (T.field q) (-AtlasChart.field F.chart (basisVec4 0) q) < 0) :
    AsymptoticallyKasnerCollar4 g T where
  chart := F.chart
  chart_mem := F.chart_mem
  T₀ := F.T₀
  hT₀_pos := F.hT₀_pos
  U_sp := F.U_sp
  hU_open := F.hU_open
  htarget := F.htarget
  q_exp := fun _ => 0
  α_exp := F.p_kasner
  N_lapse := fun _ _ => 1
  A_sp := fun t x i j =>
    F.a_coeff t x i j *
      Real.rpow t (2 * F.p_kasner (max i j) x - F.p_kasner i x - F.p_kasner j x)
  N₀ := fun _ => 1
  A₀ := fun x i j => if i = j then F.c₀ x i i else 0
  hN_pos := fun _ _ _ _ => zero_lt_one
  hmetric := by
    intro y hy
    obtain ⟨h00, h0i, hij⟩ := F.hmetric y hy
    have hy_t : y 0 ∈ Set.Ioo 0 F.T₀ := by rw [F.htarget] at hy; exact hy.1
    refine ⟨?_, h0i, fun i j => ?_⟩
    · simp only [mul_zero, real_rpow_eq_pow, Real.rpow_zero, one_pow, mul_one]; exact h00
    · rw [hij i j]
      simp only [real_rpow_eq_pow]
      have hrp : (y 0) ^ (F.p_kasner i (spatialProj4 y) + F.p_kasner j (spatialProj4 y)) *
          (y 0) ^ (2 * F.p_kasner (max i j) (spatialProj4 y) -
            F.p_kasner i (spatialProj4 y) - F.p_kasner j (spatialProj4 y)) =
          (y 0) ^ (2 * F.p_kasner (max i j) (spatialProj4 y)) := by
        rw [← Real.rpow_add hy_t.1]; congr 1; ring
      calc F.a_coeff (y 0) (spatialProj4 y) i j *
            (y 0) ^ (2 * F.p_kasner (max i j) (spatialProj4 y))
          = F.a_coeff (y 0) (spatialProj4 y) i j *
              ((y 0) ^ (F.p_kasner i (spatialProj4 y) + F.p_kasner j (spatialProj4 y)) *
                (y 0) ^ (2 * F.p_kasner (max i j) (spatialProj4 y) -
                  F.p_kasner i (spatialProj4 y) - F.p_kasner j (spatialProj4 y))) := by
            rw [hrp]
        _ = (y 0) ^ (F.p_kasner i (spatialProj4 y) + F.p_kasner j (spatialProj4 y)) *
              (F.a_coeff (y 0) (spatialProj4 y) i j *
                (y 0) ^ (2 * F.p_kasner (max i j) (spatialProj4 y) -
                  F.p_kasner i (spatialProj4 y) - F.p_kasner j (spatialProj4 y))) := by
            ring
  htime_orient := htime_orient
  hexp_locLip := by
    intro x_star hx_star
    obtain ⟨r, hr_pos, K, hball_U, hK⟩ := F.hp_locLip x_star hx_star
    exact ⟨r, hr_pos, K, hball_U, fun _ _ _ _ => by simp, hK⟩
  hcoeff_locLogLip := by
    intro x_star hx_star
    obtain ⟨r₁, hr₁_pos, K, hball₁, hK⟩ := F.hp_locLip x_star hx_star
    obtain ⟨r₂, hr₂_pos, T_loc, hT_loc, L_a, hLa_nn, hball₂, ha_lip⟩ :=
      F.ha_locLogLip x_star hx_star
    -- Bound |a_coeff t x i j| near (0, x_star) using ha_lim
    have hex_a_bd : ∃ (r₃ T₃ B_a : ℝ), 0 < r₃ ∧ 0 < T₃ ∧ 0 ≤ B_a ∧
        ∀ t ∈ Set.Ioo 0 T₃, ∀ x ∈ Metric.ball x_star r₃, ∀ i j : Fin 3,
          |F.a_coeff t x i j| ≤ B_a := by
      let B_a : ℝ := (∑ i : Fin 3, ∑ j : Fin 3, |F.c₀ x_star i j|) + 1
      have hev_all : ∀ i j : Fin 3,
          ∀ᶠ p : ℝ × Vec3 in nhdsWithin (0, x_star) (Set.Ioo 0 F.T₀ ×ˢ F.U_sp),
            |F.a_coeff p.1 p.2 i j| ≤ B_a := by
        intro i j
        have hlim := F.ha_lim x_star hx_star i j
        have hev := hlim.eventually (Metric.ball_mem_nhds (F.c₀ x_star i j) zero_lt_one)
        filter_upwards [hev] with p hp
        rw [Real.dist_eq] at hp
        have hle_sum : |F.c₀ x_star i j| ≤ ∑ a : Fin 3, ∑ b : Fin 3, |F.c₀ x_star a b| := by
          have h1 : |F.c₀ x_star i j| ≤ ∑ b : Fin 3, |F.c₀ x_star i b| :=
            Finset.single_le_sum (f := fun b : Fin 3 => |F.c₀ x_star i b|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
          exact h1.trans (Finset.single_le_sum
            (f := fun a : Fin 3 => ∑ b : Fin 3, |F.c₀ x_star a b|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
        have htri : |F.a_coeff p.1 p.2 i j| ≤
            |F.a_coeff p.1 p.2 i j - F.c₀ x_star i j| + |F.c₀ x_star i j| := by
          have heq : F.a_coeff p.1 p.2 i j =
              (F.a_coeff p.1 p.2 i j - F.c₀ x_star i j) + F.c₀ x_star i j := by ring
          (conv_lhs => rw [heq]); exact abs_add_le _ _
        dsimp [B_a]; linarith
      have hev_fin : ∀ᶠ p : ℝ × Vec3 in nhdsWithin (0, x_star) (Set.Ioo 0 F.T₀ ×ˢ F.U_sp),
          ∀ i j : Fin 3, |F.a_coeff p.1 p.2 i j| ≤ B_a := by
        simp only [ Filter.eventually_all ]; exact hev_all
      rw [eventually_nhdsWithin_iff] at hev_fin
      obtain ⟨δ₃, hδ₃_pos, hδ₃_prop⟩ := Metric.eventually_nhds_iff.mp hev_fin
      let r₃ : ℝ := min r₁ (δ₃ / 2)
      let T₃ : ℝ := min F.T₀ (δ₃ / 2)
      refine ⟨r₃, T₃, B_a, lt_min hr₁_pos (half_pos hδ₃_pos),
        lt_min F.hT₀_pos (half_pos hδ₃_pos), by dsimp [B_a]; positivity, ?_⟩
      intro t ht x hx i j
      have hd_p : dist (t, x) (0, x_star) < δ₃ := by
        rw [Prod.dist_eq, max_lt_iff]
        have ht_lt : t < δ₃ / 2 := ht.2.trans_le (min_le_right _ _)
        have hx_lt : dist x x_star < δ₃ / 2 :=
          (Metric.mem_ball.mp hx).trans_le (min_le_right _ _)
        exact ⟨by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith, by linarith⟩
      exact hδ₃_prop hd_p ⟨⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩,
        hball₁ (Metric.ball_subset_ball (min_le_left _ _) hx)⟩ i j
    obtain ⟨r₃, T₃, B_a, hr₃_pos, hT₃_pos, hBa_nn, hBa_bd⟩ := hex_a_bd
    let r : ℝ := min r₁ (min r₂ r₃)
    have hr_pos : 0 < r := lt_min hr₁_pos (lt_min hr₂_pos hr₃_pos)
    let T' : ℝ := min T_loc (min T₃ 1)
    have hT'_pos : 0 < T' := lt_min hT_loc.1 (lt_min hT₃_pos zero_lt_one)
    have hT'_le : T' ≤ F.T₀ := ((min_le_left _ _).trans hT_loc.2)
    let L_tot : ℝ := L_a + B_a * (4 * (K : ℝ))
    refine ⟨r, hr_pos, T', ⟨hT'_pos, hT'_le⟩, L_tot, by dsimp [L_tot]; positivity,
      (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁, ?_⟩
    intro t ht x hx y hy
    refine ⟨by simp; positivity, fun i j => ?_⟩
    let Δ : Vec3 → ℝ := fun z =>
      2 * F.p_kasner (max i j) z - F.p_kasner i z - F.p_kasner j z
    have hΔ_nn : ∀ z ∈ F.U_sp, 0 ≤ Δ z := by
      intro z hz; dsimp [Δ]
      have hord := F.hp_ordered z hz
      have hmono : Monotone (fun k : Fin 3 => F.p_kasner k z) := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> linarith [hord.1, hord.2.1]
      have h1 : F.p_kasner i z ≤ F.p_kasner (max i j) z := hmono (le_max_left i j)
      have h2 : F.p_kasner j z ≤ F.p_kasner (max i j) z := hmono (le_max_right i j)
      linarith
    have hx_b1 : x ∈ Metric.ball x_star r₁ := Metric.ball_subset_ball (min_le_left _ _) hx
    have hy_b1 : y ∈ Metric.ball x_star r₁ := Metric.ball_subset_ball (min_le_left _ _) hy
    have hx_b2 : x ∈ Metric.ball x_star r₂ :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx
    have hy_b2 : y ∈ Metric.ball x_star r₂ :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy
    have hy_b3 : y ∈ Metric.ball x_star r₃ :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hy
    have hlip_k : ∀ k : Fin 3, |F.p_kasner k x - F.p_kasner k y| ≤ (K : ℝ) * ‖x - y‖ := by
      intro k
      have hd := (hK k).dist_le_mul x hx_b1 y hy_b1
      simpa [Real.dist_eq, dist_eq_norm] using hd
    have hΔ_lip : |Δ x - Δ y| ≤ (4 * (K : ℝ)) * ‖x - y‖ := by
      have hsplit : Δ x - Δ y =
          2 * (F.p_kasner (max i j) x - F.p_kasner (max i j) y) -
            (F.p_kasner i x - F.p_kasner i y) - (F.p_kasner j x - F.p_kasner j y) := by
        dsimp [Δ]; ring
      rw [hsplit]
      have h1 := hlip_k (max i j)
      have h2 := hlip_k i
      have h3 := hlip_k j
      rw [abs_le] at h1 h2 h3 ⊢
      exact ⟨by linarith, by linarith⟩
    have ht_le1 : t ≤ 1 := ht.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hrpow_diff : |Real.rpow t (Δ x) - Real.rpow t (Δ y)| ≤
        (4 * (K : ℝ)) * (1 + |Real.log t|) * ‖x - y‖ := by
      have hmvt := abs_rpow_sub_le_abs_log_mul ht.1 ht_le1
        (hΔ_nn x (hball₁ hx_b1)) (hΔ_nn y (hball₁ hy_b1))
      calc |Real.rpow t (Δ x) - Real.rpow t (Δ y)|
          ≤ |Real.log t| * |Δ x - Δ y| := hmvt
        _ ≤ (1 + |Real.log t|) * ((4 * (K : ℝ)) * ‖x - y‖) :=
            mul_le_mul (by linarith [abs_nonneg (Real.log t)]) hΔ_lip
              (abs_nonneg _) (by positivity)
        _ = (4 * (K : ℝ)) * (1 + |Real.log t|) * ‖x - y‖ := by ring
    have hrpow_x_le1 : |Real.rpow t (Δ x)| ≤ 1 := by
      simp only [real_rpow_eq_pow]
      rw [abs_of_pos (Real.rpow_pos_of_pos ht.1 _)]
      exact Real.rpow_le_one ht.1.le ht_le1 (hΔ_nn x (hball₁ hx_b1))
    have ha_diff : |F.a_coeff t x i j - F.a_coeff t y i j| ≤
        L_a * (1 + |Real.log t|) * ‖x - y‖ :=
      ha_lip t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ x hx_b2 y hy_b2 i j
    have ha_y_bd : |F.a_coeff t y i j| ≤ B_a :=
      hBa_bd t ⟨ht.1, ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩ y hy_b3 i j
    have hprod_split : F.a_coeff t x i j * Real.rpow t (Δ x) -
        F.a_coeff t y i j * Real.rpow t (Δ y) =
        (F.a_coeff t x i j - F.a_coeff t y i j) * Real.rpow t (Δ x) +
          F.a_coeff t y i j * (Real.rpow t (Δ x) - Real.rpow t (Δ y)) := by ring
    change |F.a_coeff t x i j * Real.rpow t (Δ x) - F.a_coeff t y i j * Real.rpow t (Δ y)| ≤ _
    rw [hprod_split]
    calc |(F.a_coeff t x i j - F.a_coeff t y i j) * Real.rpow t (Δ x) +
            F.a_coeff t y i j * (Real.rpow t (Δ x) - Real.rpow t (Δ y))|
        ≤ |(F.a_coeff t x i j - F.a_coeff t y i j) * Real.rpow t (Δ x)| +
            |F.a_coeff t y i j * (Real.rpow t (Δ x) - Real.rpow t (Δ y))| := abs_add_le _ _
      _ = |F.a_coeff t x i j - F.a_coeff t y i j| * |Real.rpow t (Δ x)| +
            |F.a_coeff t y i j| * |Real.rpow t (Δ x) - Real.rpow t (Δ y)| := by
          rw [abs_mul, abs_mul]
      _ ≤ (L_a * (1 + |Real.log t|) * ‖x - y‖) * 1 +
            B_a * ((4 * (K : ℝ)) * (1 + |Real.log t|) * ‖x - y‖) :=
          add_le_add
            (mul_le_mul ha_diff hrpow_x_le1 (abs_nonneg _) (by positivity))
            (mul_le_mul ha_y_bd hrpow_diff (abs_nonneg _) hBa_nn)
      _ = L_tot * (1 + |Real.log t|) * ‖x - y‖ := by dsimp [L_tot]; ring
  hexpanding_first := fun x hx =>
    (kasner_circle_ordered_bounds (F.hkasner_sum x hx) (F.hkasner_sq x hx) (F.hp_ordered x hx)).1
  hsubballistic := fun x hx i => by
    rw [sub_zero]
    exact ((kasner_circle_ordered_bounds (F.hkasner_sum x hx) (F.hkasner_sq x hx)
      (F.hp_ordered x hx)).2 i).2
  hN₀_pos := fun _ _ => zero_lt_one
  hN_lim := fun _ _ => tendsto_const_nhds
  hA_lim := by
    intro x_star hx_star i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, max_self]
      have h0 : ∀ x : Vec3, 2 * F.p_kasner i x - F.p_kasner i x - F.p_kasner i x = 0 :=
        fun _ => by ring
      have heq_ev : (fun p : ℝ × Vec3 =>
          F.a_coeff p.1 p.2 i i *
            Real.rpow p.1 (2 * F.p_kasner i p.2 - F.p_kasner i p.2 - F.p_kasner i p.2)) =ᶠ[
          nhdsWithin (0, x_star) (Set.Ioo 0 F.T₀ ×ˢ F.U_sp)]
          fun p : ℝ × Vec3 => F.a_coeff p.1 p.2 i i := by
        filter_upwards [self_mem_nhdsWithin] with p _
        simp [h0]
      exact (F.ha_lim x_star hx_star i i).congr' heq_ev.symm
    · simp only [hij, ↓reduceIte]
      let Δ : Vec3 → ℝ := fun z =>
        2 * F.p_kasner (max i j) z - F.p_kasner i z - F.p_kasner j z
      have hΔ_pos : 0 < Δ x_star := by
        dsimp [Δ]
        have hord := F.hp_ordered x_star hx_star
        fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith [hord.1, hord.2.1]
      -- Continuity of Δ at x_star from hp_locLip
      obtain ⟨r₁, hr₁_pos, K, hball₁, hK⟩ := F.hp_locLip x_star hx_star
      have hΔ_cont : ContinuousAt Δ x_star := by
        have hk_cont : ∀ k : Fin 3, ContinuousAt (F.p_kasner k) x_star := fun k =>
          ((hK k).continuousOn.continuousAt
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁_pos)))
        exact (((continuousAt_const.mul (hk_cont (max i j))).sub (hk_cont i)).sub (hk_cont j))
      have hrpow_zero : Tendsto (fun p : ℝ × Vec3 => Real.rpow p.1 (Δ p.2))
          (nhdsWithin (0, x_star) (Set.Ioo 0 F.T₀ ×ˢ F.U_sp)) (nhds 0) := by
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        have hev_Δ : ∀ᶠ z in nhds x_star, Δ x_star / 2 < Δ z :=
          hΔ_cont.eventually (isOpen_Ioi.mem_nhds (show Δ x_star / 2 < Δ x_star by linarith))
        obtain ⟨δ_z, hδ_z_pos, hδ_z_prop⟩ := Metric.eventually_nhds_iff.mp hev_Δ
        have hr_tend : Tendsto (fun t : ℝ => t ^ (Δ x_star / 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have hcont0 := (Real.continuousAt_rpow_const 0 (Δ x_star / 2)
            (Or.inr (half_pos hΔ_pos).le)).tendsto
          rw [Real.zero_rpow (half_pos hΔ_pos).ne'] at hcont0
          exact hcont0.mono_left nhdsWithin_le_nhds
        have hev_t := (Metric.tendsto_nhdsWithin_nhds.mp hr_tend) ε hε
        obtain ⟨δ_t, hδ_t_pos, hδ_t_prop⟩ := hev_t
        let δ : ℝ := min δ_z (min δ_t 1)
        refine ⟨δ, lt_min hδ_z_pos (lt_min hδ_t_pos zero_lt_one), ?_⟩
        rintro ⟨t, z⟩ ⟨ht_in, _⟩ hdist
        rw [Prod.dist_eq, max_lt_iff] at hdist
        have ht_pos : 0 < t := ht_in.1
        have ht_le1 : t ≤ 1 := by
          have hd : dist t 0 < 1 := hdist.1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
          rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at hd; exact hd.le
        have hΔ_gt : Δ x_star / 2 < Δ z :=
          hδ_z_prop (hdist.2.trans_le (min_le_left _ _))
        have hr_le : Real.rpow t (Δ z) ≤ t ^ (Δ x_star / 2) :=
          rpow_le_rpow_of_le_one_of_ge ht_pos ht_le1 hΔ_gt.le
        have ht_lt_ε : dist (t ^ (Δ x_star / 2)) 0 < ε :=
          hδ_t_prop ht_pos (hdist.1.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        dsimp only at ht_lt_ε ⊢
        simp only [real_rpow_eq_pow] at hr_le ht_lt_ε ⊢
        rw [Real.dist_eq, sub_zero, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)] at ht_lt_ε ⊢
        exact lt_of_le_of_lt hr_le ht_lt_ε
      have hmul := (F.ha_lim x_star hx_star i j).mul hrpow_zero
      simpa using hmul
  hA₀_symm := fun _ _ i j => by
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij; simp [hij, hji]
  hA₀_posDef := by
    intro x_star hx_star
    let c_pos : ℝ := min (F.c₀ x_star 0 0) (min (F.c₀ x_star 1 1) (F.c₀ x_star 2 2))
    have hc_pos : 0 < c_pos :=
      lt_min (F.hc₀_diag_pos x_star hx_star 0)
        (lt_min (F.hc₀_diag_pos x_star hx_star 1) (F.hc₀_diag_pos x_star hx_star 2))
    refine ⟨c_pos, hc_pos, fun ξ => ?_⟩
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three]
    have h0 : c_pos ≤ F.c₀ x_star 0 0 := min_le_left _ _
    have h1 : c_pos ≤ F.c₀ x_star 1 1 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : c_pos ≤ F.c₀ x_star 2 2 := (min_le_right _ _).trans (min_le_right _ _)
    simp only [Real.norm_eq_abs, sq_abs]
    norm_num
    nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1), sq_nonneg (ξ 2), h0, h1, h2]
  hboundary_collar := F.hboundary_collar

/-- Global Fournodavlos–Luk `(0, T₀) × ℝ³` structure implies global asymptotically Kasner-like
structure via the integrable speed envelope `M_env(t) = (t^(δ_gap - 1) + t^(1 / 3)) / √c_coerc`. -/
lemma isGlobalAsymptoticallyKasner_of_globalFournodavlosLuk
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} (T : TimeOrientation g)
    (F : FournodavlosLukCollar4 g)
    (htime_orient : ∀ y ∈ F.chart.target,
      let q := F.chart.symm y
      g.form q (T.field q) (-AtlasChart.field F.chart (basisVec4 0) q) < 0)
    (hglob : IsGlobalFournodavlosLukSpacetime4 F) :
    IsGlobalAsymptoticallyKasnerSpacetime4
      (fournodavlosLukToAsymptoticallyKasnerCollar4 T F htime_orient) := by
  let C := fournodavlosLukToAsymptoticallyKasnerCollar4 T F htime_orient
  obtain ⟨δ_gap, hδ_pos, c_coerc, hc_pos, hp2_gap, hcoerc⟩ := hglob.huniform_coercive
  let M_env : ℝ → ℝ := fun t =>
    (Real.rpow t (δ_gap - 1) + Real.rpow t (1 / 3 : ℝ)) / √c_coerc
  have hrt_pos : 0 < √c_coerc := Real.sqrt_pos.mpr hc_pos
  have hM_cont : ContinuousOn M_env (Set.Ioo 0 F.T₀) := by
    intro t ht
    have h1 := Real.continuousAt_rpow_const t (δ_gap - 1) (Or.inl ht.1.ne')
    have h2 := Real.continuousAt_rpow_const t (1 / 3 : ℝ) (Or.inl ht.1.ne')
    exact ((h1.add h2).div_const _).continuousWithinAt
  have hM_int : IntegrableOn M_env (Set.Ioo 0 F.T₀) volume := by
    have hi1 : IntegrableOn (fun t : ℝ => t ^ (δ_gap - 1)) (Set.Ioo 0 F.T₀) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := F.T₀)
        (by linarith : -1 < δ_gap - 1)).1.mono_set Set.Ioo_subset_Ioc_self
    have hi2 : IntegrableOn (fun t : ℝ => t ^ (1 / 3 : ℝ)) (Set.Ioo 0 F.T₀) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := F.T₀)
        (by norm_num : (-1 : ℝ) < 1 / 3)).1.mono_set Set.Ioo_subset_Ioc_self
    exact (hi1.add hi2).div_const √c_coerc
  have hM_nn : ∀ t ∈ Set.Ioo 0 F.T₀, 0 ≤ M_env t := fun t ht =>
    div_nonneg (add_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg ht.1.le _)) hrt_pos.le
  have hM_est_all : ∀ t ∈ Set.Ioo 0 F.T₀, ∀ x ξ : Vec3,
      (‖ξ‖ * (Real.rpow t (C.q_exp x) * C.N_lapse t x)) ^ 2 ≤
        (M_env t) ^ 2 *
          (∑ i : Fin 3, ∑ j : Fin 3,
            Real.rpow t (C.α_exp i x + C.α_exp j x) * C.A_sp t x i j * ξ i * ξ j) := by
    intro t ht x ξ
    have hx_U : x ∈ F.U_sp := by rw [hglob.hU_univ]; exact Set.mem_univ _
    have hp_bds := (kasner_circle_ordered_bounds (F.hkasner_sum x hx_U)
      (F.hkasner_sq x hx_U) (F.hp_ordered x hx_U)).2
    have hord := F.hp_ordered x hx_U
    have hp_all_gap : ∀ i : Fin 3, F.p_kasner i x ≤ 1 - δ_gap := by
      intro i; fin_cases i
      · change F.p_kasner 0 x ≤ 1 - δ_gap; linarith [hord.1, hord.2.1, hp2_gap x]
      · change F.p_kasner 1 x ≤ 1 - δ_gap; linarith [hord.2.1, hp2_gap x]
      · change F.p_kasner 2 x ≤ 1 - δ_gap; exact hp2_gap x
    have hlap1 : Real.rpow t (C.q_exp x) * C.N_lapse t x = 1 := by
      dsimp [C, fournodavlosLukToAsymptoticallyKasnerCollar4]; simp
    rw [hlap1, mul_one]
    have hsum_eq : ∑ i : Fin 3, ∑ j : Fin 3,
        Real.rpow t (C.α_exp i x + C.α_exp j x) * C.A_sp t x i j * ξ i * ξ j =
        ∑ i : Fin 3, ∑ j : Fin 3,
          F.a_coeff t x i j * Real.rpow t (2 * F.p_kasner (max i j) x) * ξ i * ξ j := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp [C, fournodavlosLukToAsymptoticallyKasnerCollar4]
      have hrp : Real.rpow t (F.p_kasner i x + F.p_kasner j x) *
          Real.rpow t (2 * F.p_kasner (max i j) x - F.p_kasner i x - F.p_kasner j x) =
          Real.rpow t (2 * F.p_kasner (max i j) x) := by
        simp only [real_rpow_eq_pow]
        rw [← Real.rpow_add ht.1]; congr 1; ring
      calc Real.rpow t (F.p_kasner i x + F.p_kasner j x) *
            (F.a_coeff t x i j *
              Real.rpow t (2 * F.p_kasner (max i j) x - F.p_kasner i x - F.p_kasner j x)) *
            ξ i * ξ j
          = F.a_coeff t x i j *
              (Real.rpow t (F.p_kasner i x + F.p_kasner j x) *
                Real.rpow t (2 * F.p_kasner (max i j) x - F.p_kasner i x - F.p_kasner j x)) *
              ξ i * ξ j := by ring
        _ = F.a_coeff t x i j * Real.rpow t (2 * F.p_kasner (max i j) x) * ξ i * ξ j := by rw [hrp]
    rw [hsum_eq]
    -- Lower bound t^(2 * p_i(x)) * (M_env t)^2 * c_coerc ≥ 1 for every i : Fin 3
    have hterm_ge : ∀ i : Fin 3,
        1 ≤ (Real.rpow t (δ_gap - 1) + Real.rpow t (1 / 3 : ℝ)) ^ 2 *
          Real.rpow t (2 * F.p_kasner i x) := by
      intro i
      by_cases ht1 : t ≤ 1
      · have h1 : Real.rpow t (1 - δ_gap) ≤ Real.rpow t (F.p_kasner i x) :=
          rpow_le_rpow_of_le_one_of_ge ht.1 ht1 (hp_all_gap i)
        have h2 : Real.rpow t (δ_gap - 1) ≤
            Real.rpow t (δ_gap - 1) + Real.rpow t (1 / 3 : ℝ) :=
          le_add_of_nonneg_right (Real.rpow_nonneg ht.1.le _)
        have hprod : 1 ≤ (Real.rpow t (δ_gap - 1) + Real.rpow t (1 / 3 : ℝ)) *
            Real.rpow t (F.p_kasner i x) := by
          have hinv : Real.rpow t (δ_gap - 1) * Real.rpow t (1 - δ_gap) = 1 := by
            simp only [real_rpow_eq_pow]; rw [← Real.rpow_add ht.1]
            have : (δ_gap - 1) + (1 - δ_gap) = 0 := by ring
            rw [this, Real.rpow_zero]
          calc (1 : ℝ) = Real.rpow t (δ_gap - 1) * Real.rpow t (1 - δ_gap) := hinv.symm
            _ ≤ (Real.rpow t (δ_gap - 1) + Real.rpow t (1 / 3 : ℝ)) *
                  Real.rpow t (F.p_kasner i x) :=
                mul_le_mul h2 h1 (Real.rpow_nonneg ht.1.le _)
                  (add_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg ht.1.le _))
        have hsq := pow_le_pow_left₀ zero_le_one hprod 2
        have hrp2 : (Real.rpow t (F.p_kasner i x)) ^ 2 = Real.rpow t (2 * F.p_kasner i x) := by
          simp only [real_rpow_eq_pow]
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht.1.le]; congr 1; push_cast; ring
        rw [one_pow, mul_pow, hrp2] at hsq; exact hsq
      · push Not at ht1
        have h1 : Real.rpow t (-1 / 3 : ℝ) ≤ Real.rpow t (F.p_kasner i x) :=
          Real.rpow_le_rpow_of_exponent_le ht1.le (hp_bds i).1
        have h2 : Real.rpow t (1 / 3 : ℝ) ≤
            Real.rpow t (δ_gap - 1) + Real.rpow t (1 / 3 : ℝ) :=
          le_add_of_nonneg_left (Real.rpow_nonneg ht.1.le _)
        have hprod : 1 ≤ (Real.rpow t (δ_gap - 1) + Real.rpow t (1 / 3 : ℝ)) *
            Real.rpow t (F.p_kasner i x) := by
          have hinv : Real.rpow t (1 / 3 : ℝ) * Real.rpow t (-1 / 3 : ℝ) = 1 := by
            simp only [real_rpow_eq_pow]; rw [← Real.rpow_add ht.1]
            have : (1 / 3 : ℝ) + (-1 / 3 : ℝ) = 0 := by ring
            rw [this, Real.rpow_zero]
          calc (1 : ℝ) = Real.rpow t (1 / 3 : ℝ) * Real.rpow t (-1 / 3 : ℝ) := hinv.symm
            _ ≤ (Real.rpow t (δ_gap - 1) + Real.rpow t (1 / 3 : ℝ)) *
                  Real.rpow t (F.p_kasner i x) :=
                mul_le_mul h2 h1 (Real.rpow_nonneg ht.1.le _)
                  (add_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg ht.1.le _))
        have hsq := pow_le_pow_left₀ zero_le_one hprod 2
        have hrp2 : (Real.rpow t (F.p_kasner i x)) ^ 2 = Real.rpow t (2 * F.p_kasner i x) := by
          simp only [real_rpow_eq_pow]
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht.1.le]; congr 1; push_cast; ring
        rw [one_pow, mul_pow, hrp2] at hsq; exact hsq
    calc ‖ξ‖ ^ 2
        = ∑ i : Fin 3, (ξ i) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ i : Fin 3,
          ((Real.rpow t (δ_gap - 1) + Real.rpow t (1 / 3 : ℝ)) ^ 2 *
            Real.rpow t (2 * F.p_kasner i x)) * (ξ i) ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            simpa using mul_le_mul_of_nonneg_right (hterm_ge i) (sq_nonneg (ξ i))
      _ = ((M_env t) ^ 2 * c_coerc) *
            ∑ i : Fin 3, Real.rpow t (2 * F.p_kasner i x) * (ξ i) ^ 2 := by
          dsimp [M_env]; rw [div_pow, Real.sq_sqrt hc_pos.le, div_mul_cancel₀ _ hc_pos.ne']
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = (M_env t) ^ 2 *
            (c_coerc * ∑ i : Fin 3, Real.rpow t (2 * F.p_kasner i x) * (ξ i) ^ 2) := by ring
      _ ≤ (M_env t) ^ 2 *
            (∑ i : Fin 3, ∑ j : Fin 3,
              F.a_coeff t x i j * Real.rpow t (2 * F.p_kasner (max i j) x) * ξ i * ξ j) :=
          mul_le_mul_of_nonneg_left (hcoerc t ht x ξ) (sq_nonneg _)
  refine ⟨hglob.hsource_univ, hglob.hU_univ, 0, M_env, hM_cont, hM_int, hM_nn, ?_, ?_⟩
  · intro t ht x ξ
    have h1 : (ξ 0 * (Real.rpow t (C.q_exp x) * C.N_lapse t x)) ^ 2 ≤
        (‖ξ‖ * (Real.rpow t (C.q_exp x) * C.N_lapse t x)) ^ 2 := by
      have hlap_nn : 0 ≤ Real.rpow t (C.q_exp x) * C.N_lapse t x := by
        dsimp [C, fournodavlosLukToAsymptoticallyKasnerCollar4]; positivity
      have habs : |ξ 0 * (Real.rpow t (C.q_exp x) * C.N_lapse t x)| ≤
          ‖ξ‖ * (Real.rpow t (C.q_exp x) * C.N_lapse t x) := by
        rw [abs_mul, abs_of_nonneg hlap_nn]
        exact mul_le_mul_of_nonneg_right (abs_apply_le_norm3 ξ 0) hlap_nn
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    exact h1.trans (hM_est_all t ht x ξ)
  · intro _ _; exact ⟨M_env, hM_cont, hM_int, hM_nn, fun t ht x ξ _ => hM_est_all t ht x ξ⟩

/-- Reversed time orientation `-T` on `(M, g)`. -/
def reverseTimeOrientation4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} (T : TimeOrientation g) : TimeOrientation g where
  field := fun x => -T.field x
  continuous := continuous_iff_continuousAt.mpr fun x₀ => by
    rw [FiberBundle.continuousAt_section Vec4 x₀]
    have hT := (FiberBundle.continuousAt_section Vec4 x₀).mp T.continuous.continuousAt
    let e := trivializationAt Vec4 (TangentSpace I₄) x₀
    have hev : (fun x : M => (e ⟨x, -T.field x⟩).2) =ᶠ[𝓝 x₀]
        fun x : M => -(e ⟨x, T.field x⟩).2 := by
      filter_upwards [e.open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt Vec4 (TangentSpace I₄) x₀)] with x hx
      rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hx,
        ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hx, map_neg]
    exact hT.neg.congr hev.symm
  timelike := fun x => by
    rw [map_neg, g.symmetric, map_neg, neg_neg]
    exact T.timelike x

lemma nonempty_futureBoundary4_reverse_of_pastBoundary4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T_past : TimeOrientation g)
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext)
    (hpb : (pastBoundary4 g T_past g_ext ι).Nonempty) :
    (futureBoundary4 g (reverseTimeOrientation4 T_past) g_ext ι).Nonempty := by
  rcases hpb with ⟨p_ext, hp_not_range, γ, hγ_smooth, hγ1, hγ_time, hγ_past⟩
  refine ⟨p_ext, hp_not_range, γ, hγ_smooth, hγ1, hγ_time, fun s hs => ?_⟩
  rcases hγ_past s hs with ⟨x, hx_eq, hx_gt⟩
  refine ⟨x, hx_eq, ?_⟩
  dsimp [reverseTimeOrientation4]
  rw [map_neg, g_ext.symmetric, map_neg]
  linarith [g_ext.symmetric (ι x) (curveVelocity (I := I₄) γ s)
    (mfderiv I₄ I₄ ι x (T_past.field x)), hx_gt]

/-- **Part 3 of the Headline Theorem (`fournodavlosLuk_c0_inextendibility`):**
Local and global future/past `C⁰`-inextendibility for `FournodavlosLukCollar4`. -/
theorem fournodavlosLuk_c0_inextendibility
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (F : FournodavlosLukCollar4 g) :
    (∀ (T : TimeOrientation g),
      (∀ y ∈ F.chart.target,
        let q := F.chart.symm y
        g.form q (T.field q) (-AtlasChart.field F.chart (basisVec4 0) q) < 0) →
      (∀ (M_ext : Type) [TopologicalSpace M_ext] [T2Space M_ext]
         [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
         (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext),
         IsProperC0Extension4 g g_ext ι →
         fournodavlosLukFutureBoundary4 g T F g_ext ι = ∅) ∧
      (IsGlobalFournodavlosLukSpacetime4 F →
        ¬ IsFutureC0Extendible4 g T)) ∧
    (∀ (T_past : TimeOrientation g),
      (∀ y ∈ F.chart.target,
        let q := F.chart.symm y
        g.form q (T_past.field q) (AtlasChart.field F.chart (basisVec4 0) q) < 0) →
      IsGlobalFournodavlosLukSpacetime4 F →
      ¬ IsPastC0Extendible4 g T_past) := by
  refine ⟨fun T hT_fut => ⟨?_, ?_⟩, fun T_past hT_past hglob => ?_⟩
  · intro M_ext _ _ _ _ _ g_ext ι h_ext
    let C := fournodavlosLukToAsymptoticallyKasnerCollar4 T F hT_fut
    have heq_set : fournodavlosLukFutureBoundary4 g T F g_ext ι =
        kasnerCrushingFutureBoundary4 g T C g_ext ι := rfl
    rw [heq_set]
    exact kasnerCrushingFutureBoundary4_eq_empty g T C g_ext ι h_ext
  · intro hglob
    let C := fournodavlosLukToAsymptoticallyKasnerCollar4 T F hT_fut
    exact not_isFutureC0Extendible4_of_globalAsymptoticallyKasner g T C
      (isGlobalAsymptoticallyKasner_of_globalFournodavlosLuk T F hT_fut hglob)
  · rintro ⟨M_ext, ts_ext, hT2_ext, cs_ext, hMan_ext, hConn_ext, g_ext, ι, h_ext, hpb_ne⟩
    let T_rev := reverseTimeOrientation4 T_past
    have hTrev_fut : ∀ y ∈ F.chart.target,
        let q := F.chart.symm y
        g.form q (T_rev.field q) (-AtlasChart.field F.chart (basisVec4 0) q) < 0 := by
      intro y hy
      dsimp [T_rev, reverseTimeOrientation4]
      rw [map_neg, g.symmetric, map_neg, neg_neg, g.symmetric]
      exact hT_past y hy
    let C_rev := fournodavlosLukToAsymptoticallyKasnerCollar4 T_rev F hTrev_fut
    have hno_fut := not_isFutureC0Extendible4_of_globalAsymptoticallyKasner g T_rev C_rev
      (isGlobalAsymptoticallyKasner_of_globalFournodavlosLuk T_rev F hTrev_fut hglob)
    refine hno_fut ⟨M_ext, ts_ext, hT2_ext, cs_ext, hMan_ext, hConn_ext, g_ext, ι, h_ext, ?_⟩
    exact @nonempty_futureBoundary4_reverse_of_pastBoundary4 M _ _ _ g T_past
      M_ext ts_ext cs_ext hMan_ext g_ext ι hpb_ne

end TruthMines.Results.AsymptoticallyKasnerInextendibility
