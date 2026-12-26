module

public import TruthMines.Results.TidalPrimitiveInextendibility.Generator
public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.HorizonExitNull
import Mathlib.Tactic.Linarith

/-! # Propagation from one longitudinal slice to every exit tube -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.AsymptoticallyKasnerInextendibility
open TruthMines.Results.BlackHoleCauchyHorizonInextendibility

namespace TruthMines.Results.TidalPrimitiveInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₂" => 𝓘(ℝ, Vec2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
  {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
  {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
  [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
  [MeasurableSpace S2] [BorelSpace S2]
  {h_S2 : PseudoRiemannianMetric I₂ S2}
open TruthMines.StrongCosmicCensorship (mkNullVec4 mkNullVec4_apply)

private lemma square_divergence {f g : ℝ → ℝ} {a C : ℝ}
    (hf : ∫⁻ v in Ico a 0, ENNReal.ofReal (f v ^ (2 : ℝ)) = ⊤)
    (hn : ∀ v, 0 ≤ f v)
    (h : ∀ v ∈ Ico a 0, f v ≤ C * (1 + g v)) :
    ∫⁻ v in Ico a 0, ENNReal.ofReal (g v ^ (2 : ℝ)) = ⊤ := by
  simp only [Real.rpow_two] at hf ⊢
  by_contra hfin
  apply (lt_irrefl (⊤ : ℝ≥0∞))
  calc
    ⊤ = ∫⁻ v in Ico a 0, ENNReal.ofReal (f v ^ 2) := hf.symm
    _ ≤ ∫⁻ v in Ico a 0, ENNReal.ofReal (C ^ 2 * 2) *
        (1 + ENNReal.ofReal (g v ^ 2)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ico] with v hv
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      refine (pow_le_pow_left₀ (hn v) (h v hv) 2).trans ?_
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (g v - 1)]) (sq_nonneg _)
    _ < ⊤ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
        lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.one_lt_top (measure_lt_top _ _), lt_top_iff_ne_top.mpr hfin⟩)

private def magnitude (H : SphericalOpticalCollar4 g T h_S2) (i : Fin H.k_charts)
    (y : ℝ × ℝ) (u v : ℝ) : ℝ :=
  ∑ A : Fin 2, ∑ D : Fin 2, |χ_chart H i (mkNullVec4 u v y) A D|

private lemma propagate (H : SphericalOpticalCollar4 g T h_S2) (i : Fin H.k_charts)
    {y : ℝ × ℝ} {u₀ u a : ℝ} (hy : prodToVec2 y ∈ (H.e_chart i).target)
    (hu₀ : u₀ ∈ Ioo H.u_min H.u_f) (hu : u ∈ Ioo H.u_min H.u_f)
    (ha : a ∈ Ioo (-H.δ₀) 0)
    (hdiv : ∫⁻ v in Ico a 0, ENNReal.ofReal (magnitude H i y u₀ v ^ (2 : ℝ)) = ⊤) :
    ∫⁻ v in Ico a 0, ENNReal.ofReal (magnitude H i y u v ^ (2 : ℝ)) = ⊤ := by
  obtain ⟨c, _, L, _, hc, hL, _, _, _, _, _, _, hstrip⟩ :=
    collar_strip_pderiv_bounds4 H i ha.1 ha.2 (lt_min hu₀.1 hu.1) min_le_max
      (max_lt hu₀.2 hu.2) isCompact_singleton (singleton_nonempty (prodToVec2 y))
      (singleton_subset_iff.mpr hy)
  let δ := |u₀ - u|
  apply square_divergence (C := 3 * Real.exp (15 * L * δ)) hdiv (fun v => by
    unfold magnitude; positivity)
  intro v hv
  have hpt (t : ℝ) (ht : t ∈ Icc (min u₀ u) (max u₀ u)) :=
    hstrip (mkNullVec4 t v y) (by rwa [(mkNullVec4_apply t v y).1])
      (by rwa [(mkNullVec4_apply t v y).2.1]) (by rw [angProj4_mkNullVec4]; exact rfl)
  exact longitudinal_comparison H i (hc.trans_le hL)
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    (show |u₀ - u| ≤ 3 * δ by unfold δ; linarith [abs_nonneg (u₀ - u)])
    (fun t ht => (hpt t ht).1) (fun t ht A D => ((hpt t ht).2.2.2.2.2.2.2.2 A D).2.2)

/-- The horizon label is frozen only after the curvature calculation along
the incoming null geodesic. Then the longitudinal estimate applies at fixed angle. -/
private theorem all_slices (H : SphericalOpticalCollar4 g T h_S2)
    (h : HasTidalBlowup H) :
    ∀ i : Fin H.k_charts, ∀ u ∈ Ioo H.u_min H.u_f,
      ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), prodToVec2 y ∈ (H.e_chart i).target →
        ∀ a ∈ Ioo (-H.δ₀) 0,
          ∫⁻ v in Ico a 0, ENNReal.ofReal (magnitude H i y u v ^ (2 : ℝ)) = ⊤ := by
  obtain ⟨u₀, hu₀, hd⟩ := h
  intro i u hu
  have hbase := ae_plane_chi_chart_Lp_blowup H i hu₀ (p := 2) one_lt_two (by
    filter_upwards [hd] with ξ hξ
    obtain ⟨j, a, r, C, θ, hξj, ha, hr, hC, hK, hg, hp⟩ := hξ
    have hψ := (primitive_iff_shear H j (θ := θ) hu₀ ha (isCompact_closedBall _ _) hK
      (fun v hv => ⟨(hg v hv).1, (hg v hv).2.1⟩)).mp hp
    exact fixed_label_of_divergent_generator H j (ϑ_init := θ) hu₀ hξj one_lt_two le_rfl
      ha hr hC hK hg hψ)
  filter_upwards [hbase] with y hy hyt a ha
  exact propagate H i hyt hu₀ hu ha (hy hyt a ha)

theorem tidal_exit_null [T2Space M] (H : SphericalOpticalCollar4 g T h_S2)
    (h : HasTidalBlowup H)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (he : IsProperC0W1pLocExtension4 2 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι) :
    volume (opticalHorizonExitSet4 B H) = 0 := by
  apply volume_opticalHorizonExitSet4_eq_zero_of_divergence (by norm_num) he B H
  rw [min_self, ENNReal.toReal_ofNat]
  exact all_slices H h

end TruthMines.Results.TidalPrimitiveInextendibility
