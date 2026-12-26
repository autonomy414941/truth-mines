module

public import TruthMines.Results.MultiSectorBlackHoleInextendibility.Statement
import TruthMines.Results.MultiSectorBlackHoleInextendibility.ExteriorBoundaryTrap
import TruthMines.Results.MultiSectorBlackHoleInextendibility.SubBallisticContractingObstruction
import TruthMines.Results.MultiSectorBlackHoleInextendibility.PositiveAreaCornerObstruction
import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.HorizonExitNull
import TruthMines.Results.AsymptoticallyKasnerInextendibility.SliceLengthObstruction

/-!
# Conditional Multi-Sector Black-Hole Interior `C⁰ ∩ W^{1,s}_loc` (`1 < s ≤ ∞`) Inextendibility

Completes Part 3b of `Claim.multisector_black_hole_w1s_inextendibility`
(`futureBoundary4_eq_empty_of_multiSectorBlackHoleInterior`):
Given a globally hyperbolic 4D Lorentzian spacetime `(M, g, T)` and an open future set `B_int ⊆ M`
(`IsOpenFutureSet4 T B_int`) such that:
1. `(M, g, T)` is future timelike geodesically complete outside `B_int`
   (`IsExteriorTimelikeCompleteOutside4 g T B_int`), and
2. `B_int` carries a conditional countable multi-sector interior exhaustion
   `M_bh : MultiSectorBlackHoleInterior4 g T h_S2 B_int` by Kasner crushing collars,
   sub-ballistic contracting collars, two-sided `L¹`-singular positive-area double-null corners,
   and total-`ℓ = 2` spherical spin-`2` Cauchy-horizon collars (explicitly excluding zero-area
   transition corners where `γ_screen → 0`),

every proper `C⁰ ∩ W^{1,s}_loc` Lorentzian extension `(M_ext, g_ext, ι)` with `1 < s ≤ ∞`
(including Christodoulou's `s = 2`) has empty future timelike boundary:
`futureBoundary4 g T g_ext ι = ∅`.

## Proof Architecture
1. Suppose `p_ext ∈ futureBoundary4 g T g_ext ι`. By
   `exists_trappedUnderGraphBoundaryChart4_of_exteriorTimelikeComplete` (`ExteriorBoundaryTrap.lean`),
   there exists an adapted Lipschitz under-graph future boundary chart
   `B : UnderGraphBoundaryChart4 g T g_ext ι` whose entire open under-graph region maps into
   `ι '' B_int`.
2. On the compact box `[-B.ε₀, B.ε₀] × closedBall(0, B.r)`, the continuous positive function
   `-cMetricInChart4 g_ext B.c (joinTimeSpatial4 t x) 0 0` attains uniform bounds
   `0 < c_speed ≤ C_speed`.
3. For every `x ∈ Metric.ball 0 B.r`, the pulled-back vertical exit ray
   `γ_ray(t) = cp.symm (joinTimeSpatial4 t x)` on `(-B.ε₀, B.f x)` lies in `B_int`, satisfies
   `c_speed ≤ -g(γ_ray', γ_ray') ≤ C_speed` and `g(T, γ_ray') < 0`, and has no limit in `M` as
   `t ↑ B.f x`.
4. Applying `M_bh.hexhaust` to each `x ∈ Metric.ball 0 B.r`:
   - Any Kasner-sector exit produces a point of `kasnerCrushingFutureBoundary4 g T C g_ext ι`,
     which is empty already at `C⁰` (`kasnerCrushingFutureBoundary4_eq_empty`).
   - Every remaining `x ∈ Metric.ball 0 B.r` belongs to the countable union of
     `subBallisticContractingExitSet4 B C` (measure `0` for `1 ≤ s`),
     `positiveAreaCornerExitSet4 B P` (measure `0` for `1 ≤ s`), and
     `sphericalHorizonExitSet4 B H` (measure `0` for `1 < s`),
     contradicting `0 < volume (Metric.ball (0 : Vec3) B.r)`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal BigOperators

namespace TruthMines.Results.MultiSectorBlackHoleInextendibility

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ChartFrame
open TruthMines.Results.AsymptoticallyKasnerInextendibility
open TruthMines.Results.BlackHoleCauchyHorizonInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₂" => 𝓘(ℝ, Vec2)

section MultiSectorHelpers

private lemma continuous_joinTimeSpatial4_pair :
    Continuous (fun p : ℝ × Vec3 => joinTimeSpatial4 p.1 p.2) := by
  have heq : (fun p : ℝ × Vec3 => joinTimeSpatial4 p.1 p.2) =
      fun p : ℝ × Vec3 =>
        p.1 • basisVec4 0 + ∑ i : Fin 3, (p.2 i) • basisVec4 i.succ := by
    ext p μ
    fin_cases μ <;> simp [Fin.sum_univ_three, joinTimeSpatial4, basisVec4_apply] <;> rfl
  rw [heq]
  refine (continuous_fst.smul continuous_const).add ?_
  exact continuous_finsetSum Finset.univ fun i _ =>
    ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous.comp continuous_snd).smul continuous_const

/-- Rational smooth reparameterization ruling out Kasner-sector vertical-ray exits on an
`UnderGraphBoundaryChart4` via `kasnerCrushingFutureBoundary4_eq_empty`. -/
private lemma false_of_kasner_vertical_ray_exit4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (C : AsymptoticallyKasnerCollar4 g T)
    {x x_lim : Vec3} (hx : x ∈ Metric.ball (0 : Vec3) B.r) (hx_lim : x_lim ∈ C.U_sp)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Ioo (-B.ε₀) (B.f x))
    {γ_ray : ℝ → M}
    (hγ_C : ∀ t ∈ Set.Ico t₁ (B.f x), γ_ray t ∈ C.chart.source)
    (hγ_ι : ∀ t ∈ Set.Ioo (-B.ε₀) (B.f x), ι (γ_ray t) = B.c.symm (joinTimeSpatial4 t x))
    (hγ_tend : Tendsto (fun t => C.chart (γ_ray t))
      (nhdsWithin (B.f x) (Set.Iio (B.f x))) (nhds (joinTimeSpatial4 0 x_lim))) :
    False := by
  have hx_cl : x ∈ Metric.closedBall (0 : Vec3) B.r := Metric.ball_subset_closedBall hx
  have hf_bds := B.hf_bounds x hx_cl
  have hε₀ := B.hε₀_pos
  let η : ℝ := min ((B.f x - t₁) / 2) (B.ε₀ / 4)
  have hη_pos : 0 < η :=
    lt_min (half_pos (sub_pos.mpr ht₁.2)) (by linarith only [hε₀])
  have hη_le1 : η ≤ (B.f x - t₁) / 2 := min_le_left _ _
  have hη_le2 : η ≤ B.ε₀ / 4 := min_le_right _ _
  let φ_rat : ℝ → ℝ := fun s => (s - 1) / (2 + (s - 1) ^ 2)
  let θ : ℝ → ℝ := fun s => B.f x + η * φ_rat s
  let θ' : ℝ → ℝ := fun s => η * ((2 - (s - 1) ^ 2) / (2 + (s - 1) ^ 2) ^ 2)
  have hden_pos : ∀ s : ℝ, 0 < 2 + (s - 1) ^ 2 := fun s => by positivity
  have hφ_abs : ∀ s : ℝ, |φ_rat s| ≤ 1 := by
    intro s
    dsimp [φ_rat]
    rw [abs_div, abs_of_pos (hden_pos s), div_le_one (hden_pos s), abs_le]
    exact ⟨by nlinarith [sq_nonneg (s - 1 + 1)], by nlinarith [sq_nonneg (s - 1 - 1)]⟩
  have hθ_box : ∀ s : ℝ, θ s ∈ Set.Icc (-B.ε₀) B.ε₀ := by
    intro s
    have habs := abs_le.mp (hφ_abs s)
    have hm1 : -η ≤ η * φ_rat s := by nlinarith [habs.1, hη_pos]
    have hm2 : η * φ_rat s ≤ η := by nlinarith [habs.2, hη_pos]
    dsimp [θ]
    exact ⟨by linarith [hf_bds.1, hη_le2, hm1, hε₀],
      by linarith [hf_bds.2, hη_le2, hm2, hε₀]⟩
  have hθ_one : θ 1 = B.f x := by simp [θ, φ_rat]
  have hθ_lt_f : ∀ {s : ℝ}, s < 1 → θ s < B.f x := by
    intro s hs
    have hφ_neg : φ_rat s < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hs) (hden_pos s)
    dsimp [θ]
    nlinarith [hη_pos, hφ_neg]
  have hθ_gt_t1 : ∀ s ∈ Set.Ico (0 : ℝ) 1, t₁ < θ s := by
    intro s hs
    have hφ_gt : -1 < φ_rat s := by
      dsimp [φ_rat]
      rw [lt_div_iff₀ (hden_pos s)]
      nlinarith [sq_nonneg (s - 1 + 1)]
    dsimp [θ]
    nlinarith [hη_pos, hη_le1, ht₁.2, hφ_gt]
  have hθ_cd : ContDiff ℝ (⊤ : ℕ∞) θ := by
    have hu_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => s - 1) := contDiff_id.sub contDiff_const
    have hden_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => 2 + (s - 1) ^ 2) :=
      contDiff_const.add (hu_cd.pow 2)
    exact contDiff_const.add
      (contDiff_const.mul (hu_cd.div hden_cd fun s => (hden_pos s).ne'))
  have hθ_hd : ∀ s : ℝ, HasDerivAt θ (θ' s) s := by
    intro s
    have hu_hd : HasDerivAt (fun r : ℝ => r - 1) 1 s :=
      ((hasDerivAt_id s).sub_const 1)
    have hden_hd : HasDerivAt (fun r : ℝ => 2 + (r - 1) ^ 2) (2 * (s - 1)) s :=
      ((hasDerivAt_const s (2 : ℝ)).add (hu_hd.pow 2)).congr_deriv (by ring)
    have hφ_hd : HasDerivAt φ_rat ((2 - (s - 1) ^ 2) / (2 + (s - 1) ^ 2) ^ 2) s :=
      (hu_hd.div hden_hd (hden_pos s).ne').congr_deriv (by ring)
    exact ((hasDerivAt_const s (B.f x)).add (hφ_hd.const_mul η)).congr_deriv
      (by dsimp [θ']; ring)
  have hθ'_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < θ' s := by
    intro s hs
    have hnum_pos : 0 < 2 - (s - 1) ^ 2 := by nlinarith [hs.1, hs.2]
    have hden2_pos : 0 < (2 + (s - 1) ^ 2) ^ 2 := sq_pos_of_pos (hden_pos s)
    dsimp [θ']
    exact mul_pos hη_pos (div_pos hnum_pos hden2_pos)
  let w_ext : ℝ → Vec4 := fun s => joinTimeSpatial4 (θ s) x
  have hw_tgt : ∀ s : ℝ, w_ext s ∈ B.c.target :=
    fun s => B.hbox_target (θ s) (hθ_box s) x hx_cl
  have hw_eq : w_ext = fun s : ℝ => joinTimeSpatial4 0 x + (θ s) • basisVec4 0 := by
    ext s μ
    refine Fin.cases ?_ (fun i => ?_) μ <;> simp [w_ext, joinTimeSpatial4, basisVec4_apply]
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞) w_ext := by
    rw [hw_eq]
    exact contDiff_const.add (hθ_cd.smul contDiff_const)
  let γ_ext : ℝ → M_ext := fun s => B.c.symm (w_ext s)
  have hγ_ext_cm : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ γ_ext := by
    intro s
    exact (contMDiffAt_symm_of_mem_maximalAtlas B.hc_atlas (hw_tgt s)).comp s
      hw_cd.contMDiff.contMDiffAt
  have hγ_ext_vel : ∀ s : ℝ,
      curveVelocity (I := I₄) γ_ext s =
        (θ' s) • AtlasChart.field B.c (basisVec4 0) (γ_ext s) := by
    intro s
    have hsrc : γ_ext s ∈ B.c.source := B.c.map_target (hw_tgt s)
    have hBc_md : MDifferentiableAt I₄ I₄ B.c (γ_ext s) :=
      (contMDiffAt_of_mem_maximalAtlas B.hc_atlas hsrc).mdifferentiableAt (by simp)
    have hpush_vel : mfderiv I₄ I₄ B.c (γ_ext s) (curveVelocity (I := I₄) γ_ext s) =
        (θ' s) • basisVec4 0 := by
      unfold curveVelocity
      let one_s : TangentSpace 𝓘(ℝ, ℝ) s := (1 : ℝ)
      have hcomp := mfderiv_comp s hBc_md (hγ_ext_cm.contMDiffAt.mdifferentiableAt (by simp))
      have happ := congrArg (fun L => L one_s) hcomp
      change mfderiv 𝓘(ℝ, ℝ) I₄ (B.c ∘ γ_ext) s one_s =
        mfderiv I₄ I₄ B.c (γ_ext s) (mfderiv 𝓘(ℝ, ℝ) I₄ γ_ext s (1 : ℝ)) at happ
      rw [← happ]
      have hcomp_eq : (B.c ∘ γ_ext) = w_ext := funext fun r => B.c.right_inv (hw_tgt r)
      rw [hcomp_eq, mfderiv_eq_fderiv]
      have hw_hd : HasDerivAt w_ext ((θ' s) • basisVec4 0) s := by
        rw [hw_eq]
        simpa using ((hθ_hd s).smul_const (basisVec4 0)).const_add (joinTimeSpatial4 0 x)
      change fderiv ℝ w_ext s (1 : ℝ) = (θ' s) • basisVec4 0
      rw [hw_hd.hasFDerivAt.fderiv]
      simp
    have hpush_fld : mfderiv I₄ I₄ B.c (γ_ext s)
        ((θ' s) • AtlasChart.field B.c (basisVec4 0) (γ_ext s)) = (θ' s) • basisVec4 0 := by
      rw [map_smul, AtlasChart.push_field B.c B.hc_atlas (basisVec4 0) hsrc]
    exact (AtlasChart.deriv_invertible B.c B.hc_atlas hsrc).injective
      (hpush_vel.trans hpush_fld.symm)
  have hmem_kasner : γ_ext 1 ∈ kasnerCrushingFutureBoundary4 g T C g_ext ι := by
    refine ⟨?_, γ_ext, x_lim, 0, hγ_ext_cm, rfl, hx_lim, ⟨le_rfl, zero_lt_one⟩, ?_, ?_, ?_⟩
    · dsimp [γ_ext, w_ext]
      rw [hθ_one]
      exact B.hgraph_exit x hx
    · intro s hs
      rw [hγ_ext_vel s]
      simp only [map_smul, smul_apply, smul_eq_mul]
      have h00 : g_ext.form (γ_ext s) (AtlasChart.field B.c (basisVec4 0) (γ_ext s))
          (AtlasChart.field B.c (basisVec4 0) (γ_ext s)) =
          cMetricInChart4 g_ext B.c (w_ext s) 0 0 := rfl
      rw [h00]
      have hneg : cMetricInChart4 g_ext B.c (w_ext s) 0 0 < 0 :=
        B.hdt_timelike (θ s) (hθ_box s) x hx_cl
      have hp := hθ'_pos s hs
      exact mul_neg_of_pos_of_neg hp (mul_neg_of_pos_of_neg hp hneg)
    · intro s hs
      have hθ_ioo : θ s ∈ Set.Ioo (-B.ε₀) (B.f x) :=
        ⟨lt_trans ht₁.1 (hθ_gt_t1 s hs), hθ_lt_f hs.2⟩
      have hι_s : ι (γ_ray (θ s)) = γ_ext s := hγ_ι (θ s) hθ_ioo
      refine ⟨γ_ray (θ s), hι_s, ?_⟩
      rw [hγ_ext_vel s, map_smul, smul_eq_mul, ← hι_s]
      have hι_src : ι (γ_ray (θ s)) ∈ B.c.source := by
        rw [hι_s]; exact B.c.map_target (hw_tgt s)
      have hc_ι : B.c (ι (γ_ray (θ s))) = w_ext s := by
        rw [hι_s]; exact B.c.right_inv (hw_tgt s)
      have hfut := B.hdt_future (γ_ray (θ s)) hι_src
        (by rw [hc_ι]; dsimp [w_ext]; rw [spatialProj4_joinTimeSpatial4]; exact hx)
        (by rw [hc_ι]; exact hθ_ioo.1)
        (by rw [hc_ι]; dsimp [w_ext]; rw [spatialProj4_joinTimeSpatial4]; exact hθ_ioo.2)
      exact mul_neg_of_pos_of_neg (hθ'_pos s ⟨hs.1, hs.2.le⟩) hfut
    · refine ⟨fun s => γ_ray (θ s), ?_, ?_⟩
      · intro s hs
        have hθ_ico : θ s ∈ Set.Ico t₁ (B.f x) := ⟨(hθ_gt_t1 s hs).le, hθ_lt_f hs.2⟩
        have hθ_ioo : θ s ∈ Set.Ioo (-B.ε₀) (B.f x) :=
          ⟨lt_of_lt_of_le ht₁.1 hθ_ico.1, hθ_ico.2⟩
        exact ⟨hγ_C (θ s) hθ_ico, hγ_ι (θ s) hθ_ioo⟩
      · have hθ_tend : Tendsto θ (nhdsWithin 1 (Set.Iio 1))
            (nhdsWithin (B.f x) (Set.Iio (B.f x))) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within θ ?_ ?_
          · rw [← hθ_one]
            exact (hθ_cd.continuous.tendsto 1).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with s hs
            exact hθ_lt_f hs
        exact hγ_tend.comp hθ_tend
  have hempty := kasnerCrushingFutureBoundary4_eq_empty g T C g_ext ι hc0
  rw [hempty] at hmem_kasner
  exact hmem_kasner

end MultiSectorHelpers

/-- **Part 3b — Conditional Multi-Sector Black-Hole Interior `C⁰ ∩ W^{1,s}_loc` (`1 < s ≤ ∞`)
Inextendibility**:
For every globally hyperbolic 4D spacetime `(M, g, T)` and open future set `B_int ⊆ M` satisfying
exterior future timelike geodesic completeness `IsExteriorTimelikeCompleteOutside4 g T B_int` and
carrying a conditional countable multi-sector interior exhaustion
`M_bh : MultiSectorBlackHoleInterior4 g T h_S2 B_int`, every proper `C⁰ ∩ W^{1,s}_loc` extension
`(M_ext, g_ext, ι)` with `1 < s ≤ ∞` has `futureBoundary4 g T g_ext ι = ∅`. -/
public theorem futureBoundary4_eq_empty_of_multiSectorBlackHoleInterior
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (h_gh : IsGloballyHyperbolicSpacetime4 g T)
    {B_int : Set M}
    (hB_future : IsOpenFutureSet4 T B_int)
    (h_ext_comp : IsExteriorTimelikeCompleteOutside4 g T B_int)
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (M_bh : MultiSectorBlackHoleInterior4 g T h_S2 B_int)
    {s : ℝ≥0∞} (hs : (1 : ℝ≥0∞) < s)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0W1pLocExtension4 s g g_ext ι) :
    futureBoundary4 g T g_ext ι = ∅ := by
  have hc0 : IsProperC0Extension4 g g_ext ι := h_ext.toProperC0
  rw [Set.eq_empty_iff_forall_notMem]
  intro p_ext hp_ext
  -- 1. Trap an adapted under-graph boundary chart `B` inside `ι '' B_int`
  obtain ⟨B, htrap⟩ :=
    exists_trappedUnderGraphBoundaryChart4_of_exteriorTimelikeComplete
      h_gh hB_future h_ext_comp hc0 ⟨p_ext, hp_ext⟩
  -- 2. Uniform vertical-ray speed bounds `0 < c_speed ≤ C_speed` on `[-B.ε₀, B.ε₀] × closedBall 0 B.r`
  let K_box : Set (ℝ × Vec3) :=
    Set.Icc (-B.ε₀) B.ε₀ ×ˢ Metric.closedBall (0 : Vec3) B.r
  have hK_comp : IsCompact K_box :=
    isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) B.r)
  have hK_ne : K_box.Nonempty :=
    ⟨(0, 0), ⟨neg_nonpos.mpr B.hε₀_pos.le, B.hε₀_pos.le⟩,
      Metric.mem_closedBall_self B.hr_pos.le⟩
  let spd : ℝ × Vec3 → ℝ := fun p =>
    -cMetricInChart4 g_ext B.c (joinTimeSpatial4 p.1 p.2) 0 0
  have hspd_cont : ContinuousOn spd K_box := by
    have hc_g : ContinuousOn (fun p : ℝ × Vec3 =>
        cMetricInChart4 g_ext B.c (joinTimeSpatial4 p.1 p.2) 0 0) K_box :=
      (cMetricInChart4_continuousOn g_ext B.c B.hc_atlas 0 0).comp
        continuous_joinTimeSpatial4_pair.continuousOn
        (fun p hp => B.hbox_target p.1 hp.1 p.2 hp.2)
    exact hc_g.neg
  obtain ⟨p_min, hp_min_K, hp_min⟩ := hK_comp.exists_isMinOn hK_ne hspd_cont
  obtain ⟨p_max, hp_max_K, hp_max⟩ := hK_comp.exists_isMaxOn hK_ne hspd_cont
  let c_speed : ℝ := spd p_min
  let C_speed : ℝ := spd p_max
  have hc_speed_pos : 0 < c_speed :=
    neg_pos.mpr (B.hdt_timelike p_min.1 hp_min_K.1 p_min.2 hp_min_K.2)
  have hc_le_C : c_speed ≤ C_speed := isMinOn_iff.mp hp_min p_max hp_max_K
  -- 3. Classify every `x ∈ Metric.ball 0 B.r` into the three measure-zero countable sector unions
  let U_contract : Set Vec3 :=
    ⋃ k : ℕ, match M_bh.contract_sector k with
      | some C => subBallisticContractingExitSet4 B C
      | none => ∅
  let U_corner : Set Vec3 :=
    ⋃ k : ℕ, match M_bh.corner_sector k with
      | some P => positiveAreaCornerExitSet4 B P
      | none => ∅
  let U_ch : Set Vec3 :=
    ⋃ k : ℕ, match M_bh.ch_sector k with
      | some H => sphericalHorizonExitSet4 B H
      | none => ∅
  have hball_sub : Metric.ball (0 : Vec3) B.r ⊆ U_contract ∪ U_corner ∪ U_ch := by
    intro x hx
    have hx_cl : x ∈ Metric.closedBall (0 : Vec3) B.r := Metric.ball_subset_closedBall hx
    have hf_bds := B.hf_bounds x hx_cl
    have hε₀ := B.hε₀_pos
    have hta_lt_tf : -B.ε₀ < B.f x := by linarith only [hf_bds.1, hε₀]
    let t₀ : ℝ := -(3 / 4 : ℝ) * B.ε₀
    have ht₀_lo : -B.ε₀ < t₀ := by dsimp [t₀]; linarith only [hε₀]
    have ht₀_hi : t₀ < B.f x := by dsimp [t₀]; linarith only [hf_bds.1, hε₀]
    obtain ⟨x_base, _⟩ := B.hunder_range x hx t₀ ⟨ht₀_lo, ht₀_hi⟩
    let cp := pullbackChart4 hc0 B.c B.hc_atlas x_base
    have hcp_atl := pullbackChart4_mem_maximalAtlas hc0 B.c B.hc_atlas x_base
    let γ_ray : ℝ → M := fun t => cp.symm (joinTimeSpatial4 t x)
    have hwt_cpu : ∀ t ∈ Set.Ioo (-B.ε₀) (B.f x), joinTimeSpatial4 t x ∈ cp.target := by
      intro t ht
      refine ⟨B.hbox_target t ⟨ht.1.le, by linarith only [ht.2, hf_bds.2, hε₀]⟩ x hx_cl, ?_⟩
      exact B.hunder_range x hx t ht
    have hγ_ι : ∀ t ∈ Set.Ioo (-B.ε₀) (B.f x),
        ι (γ_ray t) = B.c.symm (joinTimeSpatial4 t x) :=
      fun t ht => pullbackChart4_symm_ι hc0 B.c B.hc_atlas x_base (hwt_cpu t ht)
    have hγ_Bint : ∀ t ∈ Set.Ioo (-B.ε₀) (B.f x), γ_ray t ∈ B_int := by
      intro t ht
      obtain ⟨q, hq_B, hq_eq⟩ := htrap x hx t ht
      have hqe : q = γ_ray t := hc0.injective (hq_eq.trans (hγ_ι t ht).symm)
      rwa [← hqe]
    have hlin_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => joinTimeSpatial4 s x) := by
      have heq : (fun s : ℝ => joinTimeSpatial4 s x) =
          fun s : ℝ => joinTimeSpatial4 0 x + s • basisVec4 0 := by
        ext s μ; refine Fin.cases ?_ (fun i => ?_) μ <;> simp [joinTimeSpatial4, basisVec4_apply]
      rw [heq]
      exact contDiff_const.add (contDiff_id.smul contDiff_const)
    have hγ_cm_at : ∀ t ∈ Set.Ioo (-B.ε₀) (B.f x), ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ γ_ray t :=
      fun t ht => (contMDiffAt_symm_of_mem_maximalAtlas hcp_atl (hwt_cpu t ht)).comp t
        hlin_cd.contMDiff.contMDiffAt
    have hγ_cm_on : ContMDiffOn 𝓘(ℝ, ℝ) I₄ ∞ γ_ray (Set.Ioo (-B.ε₀) (B.f x)) :=
      fun t ht => (hγ_cm_at t ht).contMDiffWithinAt
    have hγ_vel : ∀ t ∈ Set.Ioo (-B.ε₀) (B.f x),
        curveVelocity (I := I₄) γ_ray t = AtlasChart.field cp (basisVec4 0) (γ_ray t) := by
      intro t ht
      have hq_src : γ_ray t ∈ cp.source := cp.map_target (hwt_cpu t ht)
      have hcp_md : MDifferentiableAt I₄ I₄ cp (γ_ray t) :=
        (contMDiffAt_of_mem_maximalAtlas hcp_atl hq_src).mdifferentiableAt (by simp)
      have hpush_vel : mfderiv I₄ I₄ cp (γ_ray t) (curveVelocity (I := I₄) γ_ray t) =
          basisVec4 0 := by
        unfold curveVelocity
        let one_t : TangentSpace 𝓘(ℝ, ℝ) t := (1 : ℝ)
        have hcomp := mfderiv_comp t hcp_md ((hγ_cm_at t ht).mdifferentiableAt (by simp))
        have happ := congrArg (fun L => L one_t) hcomp
        change mfderiv 𝓘(ℝ, ℝ) I₄ (cp ∘ γ_ray) t one_t =
          mfderiv I₄ I₄ cp (γ_ray t) (mfderiv 𝓘(ℝ, ℝ) I₄ γ_ray t (1 : ℝ)) at happ
        rw [← happ]
        have hev : (cp ∘ γ_ray) =ᶠ[𝓝 t]
            fun s : ℝ => joinTimeSpatial4 t x + (s - t) • basisVec4 0 := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
          dsimp [γ_ray]
          rw [cp.right_inv (hwt_cpu s hs)]
          ext μ; refine Fin.cases ?_ (fun i => ?_) μ <;> simp [joinTimeSpatial4, basisVec4_apply]
        rw [hev.mfderiv_eq, mfderiv_eq_fderiv]
        have hfd : HasFDerivAt (fun s : ℝ => joinTimeSpatial4 t x + (s - t) • basisVec4 0)
            (ContinuousLinearMap.toSpanSingleton ℝ (basisVec4 0)) t := by
          simpa using
            (((hasDerivAt_id t).sub_const t).smul_const (basisVec4 0)).hasFDerivAt.const_add
              (joinTimeSpatial4 t x)
        change fderiv ℝ (fun s : ℝ => joinTimeSpatial4 t x + (s - t) • basisVec4 0) t (1 : ℝ) =
          basisVec4 0
        rw [hfd.fderiv]; simp
      have hpush_fld : mfderiv I₄ I₄ cp (γ_ray t)
          (AtlasChart.field cp (basisVec4 0) (γ_ray t)) = basisVec4 0 :=
        AtlasChart.push_field cp hcp_atl (basisVec4 0) hq_src
      exact (AtlasChart.deriv_invertible cp hcp_atl hq_src).injective
        (hpush_vel.trans hpush_fld.symm)
    have hγ_props : ∀ t ∈ Set.Ioo (-B.ε₀) (B.f x),
        γ_ray t ∈ B_int ∧
        c_speed ≤ -g.form (γ_ray t) (curveVelocity (I := I₄) γ_ray t)
          (curveVelocity (I := I₄) γ_ray t) ∧
        -g.form (γ_ray t) (curveVelocity (I := I₄) γ_ray t)
          (curveVelocity (I := I₄) γ_ray t) ≤ C_speed ∧
        g.form (γ_ray t) (T.field (γ_ray t)) (curveVelocity (I := I₄) γ_ray t) < 0 := by
      intro t ht
      have hq_src : γ_ray t ∈ cp.source := cp.map_target (hwt_cpu t ht)
      have hι_q : ι (γ_ray t) = B.c.symm (joinTimeSpatial4 t x) := hγ_ι t ht
      have hwt_tgt : joinTimeSpatial4 t x ∈ B.c.target := (hwt_cpu t ht).1
      have hι_src : ι (γ_ray t) ∈ B.c.source := by
        rw [hι_q]; exact B.c.map_target hwt_tgt
      have hc_ι : B.c (ι (γ_ray t)) = joinTimeSpatial4 t x := by
        rw [hι_q]; exact B.c.right_inv hwt_tgt
      have hpush : mfderiv I₄ I₄ ι (γ_ray t) (curveVelocity (I := I₄) γ_ray t) =
          AtlasChart.field B.c (basisVec4 0) (ι (γ_ray t)) := by
        rw [hγ_vel t ht]
        exact mfderiv_ι_field_pullbackChart4 hc0 B.c B.hc_atlas x_base hq_src (basisVec4 0)
      have hspd_eq : -g.form (γ_ray t) (curveVelocity (I := I₄) γ_ray t)
          (curveVelocity (I := I₄) γ_ray t) = spd (t, x) := by
        rw [← hc0.isometry, hpush]
        conv_lhs => rw [hι_q]
        rw [cMetricInChart4_form_field4 g_ext B.c hwt_tgt (basisVec4 0) (basisVec4 0)]
        simp [spd, basisVec4_apply]
      have htx_K : (t, x) ∈ K_box :=
        ⟨⟨ht.1.le, by linarith only [ht.2, hf_bds.2, hε₀]⟩, hx_cl⟩
      refine ⟨hγ_Bint t ht, ?_, ?_, ?_⟩
      · rw [hspd_eq]; exact isMinOn_iff.mp hp_min (t, x) htx_K
      · rw [hspd_eq]; exact isMaxOn_iff.mp hp_max (t, x) htx_K
      · rw [← hc0.isometry, hpush]
        refine B.hdt_future (γ_ray t) hι_src ?_ ?_ ?_
        · rw [hc_ι, spatialProj4_joinTimeSpatial4]; exact hx
        · rw [hc_ι, joinTimeSpatial4_zero]; exact ht.1
        · rw [hc_ι, joinTimeSpatial4_zero, spatialProj4_joinTimeSpatial4]; exact ht.2
    have hγ_no_lim : ∀ q : M,
        ¬ Tendsto γ_ray (nhdsWithin (B.f x) (Set.Iio (B.f x))) (nhds q) := by
      intro q hq_tend
      have hι_tend1 : Tendsto (ι ∘ γ_ray)
          (nhdsWithin (B.f x) (Set.Iio (B.f x))) (nhds (ι q)) :=
        hc0.smooth_emb.continuous.continuousAt.tendsto.comp hq_tend
      let w_f : Vec4 := joinTimeSpatial4 (B.f x) x
      have hwf_tgt : w_f ∈ B.c.target :=
        B.hbox_target (B.f x) ⟨by linarith only [hf_bds.1, hε₀], by linarith only [hf_bds.2, hε₀]⟩ x hx_cl
      have hw_tend : Tendsto (fun t => joinTimeSpatial4 t x)
          (nhdsWithin (B.f x) (Set.Iio (B.f x))) (nhds w_f) :=
        (hlin_cd.continuous.tendsto (B.f x)).mono_left nhdsWithin_le_nhds
      have hBc_cont : ContinuousAt B.c.symm w_f :=
        B.c.continuousOn_symm.continuousAt (B.c.open_target.mem_nhds hwf_tgt)
      have hev_ι : (fun t => B.c.symm (joinTimeSpatial4 t x)) =ᶠ[
          nhdsWithin (B.f x) (Set.Iio (B.f x))] (ι ∘ γ_ray) := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hta_lt_tf),
          self_mem_nhdsWithin] with t ht_lo ht_hi
        exact (hγ_ι t ⟨ht_lo, ht_hi⟩).symm
      have hι_tend2 : Tendsto (ι ∘ γ_ray)
          (nhdsWithin (B.f x) (Set.Iio (B.f x))) (nhds (B.c.symm w_f)) :=
        (hBc_cont.tendsto.comp hw_tend).congr' hev_ι
      have : Filter.NeBot (nhdsWithin (B.f x) (Set.Iio (B.f x))) :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Iio]; exact le_rfl)
      have heq_ext : B.c.symm w_f = ι q := tendsto_nhds_unique hι_tend2 hι_tend1
      exact B.hgraph_exit x hx ⟨q, heq_ext.symm⟩
    -- Apply multi-sector interior exhaustion to `γ_ray`
    rcases M_bh.hexhaust (-B.ε₀) (B.f x) c_speed C_speed γ_ray
        hta_lt_tf hc_speed_pos hc_le_C hγ_cm_on hγ_props hγ_no_lim with
      h_kas | h_con | h_cor | h_ch
    · rcases h_kas with ⟨_, C, x_lim, t₁, _, hx_lim, ht₁, hγ_C, hγ_tend⟩
      exact False.elim
        (false_of_kasner_vertical_ray_exit4 hc0 B C hx hx_lim ht₁ hγ_C hγ_ι hγ_tend)
    · rcases h_con with ⟨k, C, x_lim, t₁, hsec, hx_lim, ht₁, hγ_C, hτ_tend, hx_tend⟩
      refine Or.inl (Or.inl ?_)
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      simp only [hsec]
      refine ⟨hx, t₁, x_lim, γ_ray, ht₁.1, ht₁.2, hx_lim, ?_, hτ_tend, hx_tend⟩
      intro t ht
      exact ⟨hγ_C t ht, hγ_ι t ⟨lt_of_lt_of_le ht₁.1 ht.1, ht.2⟩⟩
    · rcases h_cor with ⟨k, P, ϑ_lim, t₁, hsec, ht₁, hγ_P, hv_tend, hu_tend, hϑ_tend⟩
      refine Or.inl (Or.inr ?_)
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      simp only [hsec]
      refine ⟨hx, t₁, ϑ_lim, γ_ray, ht₁.1, ht₁.2, ?_, hv_tend, hu_tend, hϑ_tend⟩
      intro t ht
      exact ⟨hγ_P t ht, hγ_ι t ⟨lt_of_lt_of_le ht₁.1 ht.1, ht.2⟩⟩
    · rcases h_ch with ⟨k, H, u_lim, ϑ_lim, t₁, hsec, hu_lim, ht₁, hγ_H, hv_tend, hu_tend, hϑ_tend⟩
      refine Or.inr ?_
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      simp only [hsec]
      refine ⟨hx, t₁, u_lim, ϑ_lim, γ_ray, ht₁.1, ht₁.2, hu_lim, ?_, hv_tend, hu_tend, hϑ_tend⟩
      intro t ht
      exact ⟨hγ_H t ht, hγ_ι t ⟨lt_of_lt_of_le ht₁.1 ht.1, ht.2⟩⟩
  -- 4. Countable union of measure-zero exit sets contradicts `0 < volume (ball 0 B.r)`
  have hU_con_zero : volume U_contract = 0 := by
    refine measure_iUnion_null fun k => ?_
    cases hsec : M_bh.contract_sector k with
    | none => simp
    | some C => exact volume_subBallisticContractingExitSet4_eq_zero hs.le h_ext B C
  have hU_cor_zero : volume U_corner = 0 := by
    refine measure_iUnion_null fun k => ?_
    cases hsec : M_bh.corner_sector k with
    | none => simp
    | some P => exact volume_positiveAreaCornerExitSet4_eq_zero hs.le h_ext B P
  have hU_ch_zero : volume U_ch = 0 := by
    refine measure_iUnion_null fun k => ?_
    cases hsec : M_bh.ch_sector k with
    | none => simp
    | some H => exact volume_sphericalHorizonExitSet4_eq_zero hs h_ext B H
  have hU_tot_zero : volume (U_contract ∪ U_corner ∪ U_ch) = 0 :=
    measure_union_null (measure_union_null hU_con_zero hU_cor_zero) hU_ch_zero
  have hvol_pos : (0 : ℝ≥0∞) < volume (Metric.ball (0 : Vec3) B.r) :=
    Metric.measure_ball_pos volume (0 : Vec3) B.hr_pos
  have hvol_le : volume (Metric.ball (0 : Vec3) B.r) ≤ 0 := by
    rw [← hU_tot_zero]
    exact measure_mono hball_sub
  exact lt_irrefl _ (hvol_pos.trans_le hvol_le)

end TruthMines.Results.MultiSectorBlackHoleInextendibility
