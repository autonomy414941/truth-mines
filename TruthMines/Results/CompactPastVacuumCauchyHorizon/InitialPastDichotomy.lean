module

public import TruthMines.Results.CompactPastVacuumCauchyHorizon.Statement
public import TruthMines.Results.CompactPastVacuumCauchyHorizon.MGHDBridge
public import TruthMines.Results.CompactPastVacuumCauchyHorizon.ExteriorTimelikeTrap
public import TruthMines.Results.CompactPastVacuumCauchyHorizon.BaireDataTopology
public import TruthMines.Core.Geometry.Lorentzian.MGHD.CausalCompactness
public import TruthMines.Core.Geometry.Lorentzian.MGHD.CausalConvexity
public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.CompactEndpointGraph
public import TruthMines.Core.Geometry.Lorentzian.SpacelikeCausalChart
public import TruthMines.StrongCosmicCensorship.BoundaryChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Baire.Lemmas

/-!
# Initial-Past Footprints, Closed-Limit Observation, and First-Exit Dichotomy

For a 4D globally hyperbolic Einstein vacuum development `(M, g, T, m)` of smooth 3D vacuum
initial data `D = (S, ḡ, K)` (`IsGloballyHyperbolicVacuumDevelopment4 D g T m`), we establish:

1. **Initial Causal Past & Future Footprints (`initialPast3`, `initialFuture3`)**:
   - Strict acausality of the marked initial Cauchy hypersurface `m.map : S → M`
     (`causal_from_marking_eq_or_chronologicalFuture`, `acausal_marking`, `initialPast3_marking`);
   - Compactness of `initialPast3 T m q` and `initialFuture3 T m q` in `S` for every `q : M`
     (`isCompact_initialPast3`, `isCompact_initialFuture3`);
   - **Closed-Limit Observation (`initialPast3_limit_subset`, `initialFuture3_limit_subset`)**:
     for every closed set `L ⊆ S` and every set `W ⊆ J⁺_T(range m.map)` whose members satisfy
     `initialPast3 T m w ⊆ L`, every cluster point `q ∈ closure W` satisfies
     `initialPast3 T m q ⊆ L`.
2. **Canonical Asymptotically Flat Compact Exhaustion (`afCompactExhaustion3`)**:
   - Monotone compact exhaustion `afCompactExhaustion3 E : ℕ → Set S` of `(S, E)` whose complement
     at stage `n` forces Euclidean end radius `‖E.endChart a s‖ > E.R₀ + 2 + n`.
3. **Future-Slice Under-Graph Exit Boxes (`FutureSliceExitBox4`)**:
   - Every proper `C⁰` (and hence `C⁰ ∩ W^{1,2}_loc`) future extension of `(M, g, T, m)` with
     `(futureBoundary4 g T g_ext ι).Nonempty` admits an adapted Lipschitz
     `UnderGraphBoundaryChart4` whose entire open under-graph lies in `ι '' I⁺_T(range m.map)`
     (`exists_futureSliceExitBox4_of_properC0`), with smooth strictly future-timelike vertical
     pullbacks (`verticalPoint_chronological`) and interior recentering (`recenter`).
4. **The Initial-Past Dichotomy Theorem (`initialPast_dichotomy_of_properC0Extension4` &
   `initialPast_dichotomy_af_of_isFutureC0W12LocExtendible4`)**:
   - Every future `C⁰` / `C⁰ ∩ W^{1,2}_loc` extension either admits a **compact-initial-past exit
     sub-box** (`CompactInitialPastBox4`) bounded in a single stage `K n` of any given compact
     sequence, or admits a **dense-`G_δ` family of vertical exit rays** whose initial causal pasts
     escape every `K n` (in particular, reaching arbitrarily large radius in the asymptotically
     flat ends of `(S, E)`).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3

open Set Filter Topology Bundle
open scoped Manifold ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.CompactPastVacuumCauchyHorizon

local notation "I₃" => 𝓘(ℝ, Vec3)
local notation "I₄" => 𝓘(ℝ, Vec4)

/-! ### 1. Initial Causal Past & Future Footprints, Acausality, and Closed-Limit Observation -/

/-- Initial causal past footprint `{s ∈ S : m(s) ∈ J⁻_T(q)}` on the initial 3-manifold `S`
of an event `q : M`. -/
def initialPast3 {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} (T : TimeOrientation g) (m : SpacelikeMarking g Vec3 S)
    (q : M) : Set S :=
  {s : S | T.Causal (m.map s) q}

/-- Initial causal future footprint `{s ∈ S : m(s) ∈ J⁺_T(q)}` on `S` of an event `q : M`. -/
def initialFuture3 {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} (T : TimeOrientation g) (m : SpacelikeMarking g Vec3 S)
    (q : M) : Set S :=
  {s : S | T.Causal q (m.map s)}

/-- Total initial causal past footprint `⋃ q ∈ A, initialPast3 T m q` of a spacetime region
`A ⊆ M`. -/
def initialPastFootprint3 {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} (T : TimeOrientation g) (m : SpacelikeMarking g Vec3 S)
    (A : Set M) : Set S :=
  ⋃ q ∈ A, initialPast3 T m q

lemma initialPast3_reverseTime
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} (T : TimeOrientation g) (m : SpacelikeMarking g Vec3 S)
    (q : M) :
    initialPast3 (MGHD.reverseTime T) m q = initialFuture3 T m q := by
  ext s
  exact MGHD.reverseTime_causal T

lemma initialPast3_preimage_eq
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} (T : TimeOrientation g) (m : SpacelikeMarking g Vec3 S)
    (q : M) :
    initialPast3 T m q = m.map ⁻¹' (T.causalPast {q} ∩ Set.range m.map) := by
  ext s
  constructor
  · intro hs
    exact ⟨⟨q, rfl, hs⟩, mem_range_self s⟩
  · rintro ⟨⟨_, rfl, hs⟩, _⟩
    exact hs

lemma initialPast3_mono
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g} {m : SpacelikeMarking g Vec3 S}
    {p q : M} (hpq : T.Causal p q) :
    initialPast3 T m p ⊆ initialPast3 T m q :=
  fun _ hs => hs.trans hpq

lemma initialFuture3_mono
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g} {m : SpacelikeMarking g Vec3 S}
    {p q : M} (hpq : T.Causal p q) :
    initialFuture3 T m q ⊆ initialFuture3 T m p :=
  fun _ hs => hpq.trans hs

lemma initialPast3_nonempty_of_mem_causalFuture
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g} {m : SpacelikeMarking g Vec3 S}
    {q : M} (hq : q ∈ T.causalFuture (Set.range m.map)) :
    (initialPast3 T m q).Nonempty := by
  rcases hq with ⟨_, ⟨s, rfl⟩, hsq⟩
  exact ⟨s, hsq⟩

/-- Any single smooth future-causal curve piece starting on the marked spacelike hypersurface
`m.map s` enters `I⁺_T(range m.map)` at its endpoint. -/
private lemma causalPiece_from_marking_mem_chronologicalFuture
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g} {m : SpacelikeMarking g Vec3 S}
    (hfut_norm : ∀ s : S, g.form (m.map s) (T.field (m.map s)) (m.normal s) < 0)
    (s : S) {q : M} (c : SmoothCurvePiece I₄ (m.map s) q) (hc : c.IsFutureCausal T) :
    q ∈ T.chronologicalFuture (Set.range m.map) := by
  have hdim : Module.finrank ℝ (ℝ × Vec3) = Module.finrank ℝ Vec4 := by
    simp [Module.finrank_prod]
  let u := chartAt Vec3 s
  have hu : u ∈ IsManifold.maximalAtlas I₃ ∞ S := IsManifold.chart_mem_maximalAtlas s
  have hs_u : s ∈ u.source := mem_chart_source Vec3 s
  obtain ⟨e, D_set, hd_s, hnorm⟩ := m.exists_normalCoordinatesOn hdim u hu hs_u
  obtain ⟨O_set, hO_open, hms_O, _, hmark, hnorm_O⟩ := hnorm.marked_patch hs_u hd_s
  obtain ⟨_, ey, hsl, _⟩ := hnorm.slice (u s) hd_s
  have hsl_eq : e.symm (0, u s) = m.map s :=
    hsl.trans (congrArg m.map (u.left_inv hs_u))
  have hms_esrc : m.map s ∈ e.source := hsl_eq ▸ e.map_target ey
  have he_ms : e (m.map s) = (0, u s) := by rw [← hsl_eq, e.right_inv ey]
  have hde : e.MDifferentiable I₄ 𝓘(ℝ, ℝ × Vec3) :=
    ⟨hnorm.smooth.mdifferentiableOn (by simp), hnorm.inverse.mdifferentiableOn (by simp)⟩
  have hc_st : c.curve c.start = m.map s := c.start_eq
  let w0 : Vec4 := curveVelocity (I := I₄) c.curve c.start
  have hw0_fc : g.FutureCausalAt (T.field (m.map s)) w0 ∧ w0 ≠ 0 := by
    have h1 : g.FutureCausalAt (T.field (c.curve c.start)) w0 ∧ w0 ≠ 0 :=
      hc c.start ⟨le_rfl, c.ordered.le⟩
    rwa [hc_st] at h1
  let v0 : ℝ × Vec3 := mfderiv I₄ 𝓘(ℝ, ℝ × Vec3) e (m.map s) w0
  have hv0_nz : v0 ≠ 0 := fun hz =>
    hw0_fc.2 ((hde.mfderiv_injective hms_esrc) (hz.trans (map_zero _).symm))
  have hcancel : mfderiv 𝓘(ℝ, ℝ × Vec3) I₄ e.symm (0, u s) v0 = w0 := by
    have h1 : mfderiv 𝓘(ℝ, ℝ × Vec3) I₄ e.symm (e (m.map s)) v0 = w0 :=
      (hde.mfderiv hms_esrc).left_inv w0
    rwa [he_ms] at h1
  have hv0_pos : 0 < v0.1 := by
    refine hnorm.future_time T hfut_norm hd_s v0 hv0_nz ?_
    rw [hcancel]
    exact (congrArg (fun p : M => g.FutureCausalAt (T.field p) w0) hsl_eq.symm).mp
      hw0_fc.1
  -- Vertical coordinate curve `(τ, x) ↦ e.symm (τ, x)` is strictly future-timelike near `(0, u s)`
  let vertVec : (z : ℝ × Vec3) → TangentSpace I₄ (e.symm z) := fun z =>
    mfderiv 𝓘(ℝ, ℝ × Vec3) I₄ e.symm z ((1 : ℝ), (0 : Vec3))
  have hvert_cont : ContinuousAt (fun z : ℝ × Vec3 =>
      (g.form (e.symm z) (vertVec z) (vertVec z),
       g.form (e.symm z) (T.field (e.symm z)) (vertVec z))) (0, u s) := by
    let b : e.target → M := fun z => e.symm z.1
    have cb : Continuous b := e.continuousOn_symm.domRestrict
    have cv : Continuous (fun z : e.target => TotalSpace.mk' Vec4 (b z) (vertVec z.1)) :=
      continuous_iff_continuousAt.2 fun z => by
        have hsymm_z : ContMDiffAt 𝓘(ℝ, ℝ × Vec3) I₄ ∞ e.symm z.1 :=
          hnorm.inverse.contMDiffAt (e.open_target.mem_nhds z.2)
        have htm_z : ContMDiffAt (𝓘(ℝ, ℝ × Vec3)).tangent (I₄).tangent ∞
            (tangentMap 𝓘(ℝ, ℝ × Vec3) I₄ e.symm)
            (TotalSpace.mk' (ℝ × Vec3) (E := TangentSpace 𝓘(ℝ, ℝ × Vec3))
              z.1 ((1 : ℝ), (0 : Vec3))) :=
          hsymm_z.contMDiffAt_tangentMap (by simp)
        have hsec_z : ContMDiffAt 𝓘(ℝ, ℝ × Vec3) (𝓘(ℝ, ℝ × Vec3)).tangent ∞
            (fun z' : ℝ × Vec3 => TotalSpace.mk' (ℝ × Vec3) (E := TangentSpace 𝓘(ℝ, ℝ × Vec3))
              z' ((1 : ℝ), (0 : Vec3))) z.1 :=
          (Bundle.contMDiffAt_section z.1).mpr (by
            simpa using (contMDiffAt_const (c := ((1 : ℝ), (0 : Vec3)))))
        have htan_z : ContinuousAt
            (fun z' : ℝ × Vec3 => TotalSpace.mk' Vec4 (e.symm z') (vertVec z')) z.1 :=
          (htm_z.comp z.1 hsec_z).continuousAt
        exact htan_z.comp continuousAt_subtype_val
    have hp1 : Continuous (fun z : e.target => g.form (b z) (vertVec z.1) (vertVec z.1)) :=
      g.toPseudoRiemannianMetric.continuous_pair cb cv cv
    have hp2 : Continuous (fun z : e.target => g.form (b z) (T.field (b z)) (vertVec z.1)) :=
      g.toPseudoRiemannianMetric.continuous_pair cb (T.continuous.comp cb) cv
    have hcontOn : ContinuousOn (fun z : ℝ × Vec3 =>
        (g.form (e.symm z) (vertVec z) (vertVec z),
         g.form (e.symm z) (T.field (e.symm z)) (vertVec z))) e.target :=
      continuousOn_iff_continuous_domRestrict.2 (hp1.prodMk hp2)
    exact hcontOn.continuousAt (e.open_target.mem_nhds ey)
  have hvert_at0 : (vertVec (0, u s) : Vec4) = (m.normal s : Vec4) := by
    have h1 := (hnorm_O s hms_O).2
    rwa [he_ms] at h1
  have hpair0 : g.form (e.symm (0, u s)) (vertVec (0, u s)) (vertVec (0, u s)) < 0 ∧
      g.form (e.symm (0, u s)) (T.field (e.symm (0, u s))) (vertVec (0, u s)) < 0 := by
    have h1 : g.form (e.symm (0, u s)) (vertVec (0, u s)) (vertVec (0, u s)) =
        g.form (m.map s) (m.normal s) (m.normal s) := by
      rw [hvert_at0, hsl_eq]
    have h2 : g.form (e.symm (0, u s)) (T.field (e.symm (0, u s))) (vertVec (0, u s)) =
        g.form (m.map s) (T.field (m.map s)) (m.normal s) := by
      rw [hvert_at0, hsl_eq]
    exact ⟨h1.trans_lt ((m.unit s).trans_lt (by norm_num)), h2.trans_lt (hfut_norm s)⟩
  let W_good : Set (ℝ × Vec3) :=
    e.target ∩ (e.symm ⁻¹' O_set) ∩
      {z : ℝ × Vec3 | g.form (e.symm z) (vertVec z) (vertVec z) < 0 ∧
        g.form (e.symm z) (T.field (e.symm z)) (vertVec z) < 0}
  have hW_nhds : W_good ∈ 𝓝 ((0 : ℝ), u s) := by
    have h1 : e.target ∩ (e.symm ⁻¹' O_set) ∈ 𝓝 ((0 : ℝ), u s) :=
      Filter.inter_mem (e.open_target.mem_nhds ey)
        ((e.continuousOn_symm.continuousAt (e.open_target.mem_nhds ey)).preimage_mem_nhds
          (hO_open.mem_nhds (hsl_eq.symm ▸ hms_O)))
    have h2 : {z : ℝ × Vec3 | g.form (e.symm z) (vertVec z) (vertVec z) < 0 ∧
        g.form (e.symm z) (T.field (e.symm z)) (vertVec z) < 0} ∈ 𝓝 ((0 : ℝ), u s) :=
      hvert_cont.preimage_mem_nhds ((isOpen_Iio.prod isOpen_Iio).mem_nhds hpair0)
    exact Filter.inter_mem h1 h2
  obtain ⟨r_b, hr_b_pos, hball_W⟩ := Metric.mem_nhds_iff.mp hW_nhds
  -- Evaluate `t ↦ (e (c.curve t)).1` near `c.start`
  have hc_cont_st : ContinuousWithinAt c.curve (Icc c.start c.finish) c.start :=
    (c.smooth c.start ⟨le_rfl, c.ordered.le⟩).continuousAt.continuousWithinAt
  have he_sm_st : ContMDiffAt I₄ 𝓘(ℝ, ℝ × Vec3) ∞ e (c.curve c.start) :=
    hc_st.symm ▸ hnorm.smooth.contMDiffAt (e.open_source.mem_nhds hms_esrc)
  have hc_sm_st : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ c.curve c.start :=
    c.smooth c.start ⟨le_rfl, c.ordered.le⟩
  have hderiv_f : HasDerivAt (fun t : ℝ => (e (c.curve t)).1) v0.1 c.start := by
    have hcomp_mf := mfderiv_comp_apply c.start
      (he_sm_st.mdifferentiableAt (by simp)) (hc_sm_st.mdifferentiableAt (by simp)) (1 : ℝ)
    have hcomp_sm : ContDiffAt ℝ ∞ (fun t : ℝ => e (c.curve t)) c.start :=
      (he_sm_st.comp c.start hc_sm_st).contDiffAt
    have hfd_fderiv : HasFDerivAt (fun t : ℝ => e (c.curve t))
        (fderiv ℝ (fun t : ℝ => e (c.curve t)) c.start) c.start :=
      (hcomp_sm.differentiableAt (by simp)).hasFDerivAt
    have hfderiv_one : fderiv ℝ (fun t : ℝ => e (c.curve t)) c.start 1 = v0 := by
      have hmf_eq : fderiv ℝ (fun t : ℝ => e (c.curve t)) c.start 1 =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) (e ∘ c.curve) c.start (1 : ℝ) := by
        rw [mfderiv_eq_fderiv]; rfl
      rw [hmf_eq, hcomp_mf]
      change (mfderiv I₄ 𝓘(ℝ, ℝ × Vec3) e (c.curve c.start) : Vec4 →L[ℝ] ℝ × Vec3) w0 =
        (mfderiv I₄ 𝓘(ℝ, ℝ × Vec3) e (m.map s) : Vec4 →L[ℝ] ℝ × Vec3) w0
      rw [hc_st]
    have hfd : HasDerivAt (fun t : ℝ => e (c.curve t)) v0 c.start := by
      rw [← hfderiv_one]
      exact hfd_fderiv.hasDerivAt
    exact (ContinuousLinearMap.fst ℝ ℝ Vec3).hasFDerivAt.comp_hasDerivAt c.start hfd
  have hf_zero : (e (c.curve c.start)).1 = 0 := by rw [hc_st, he_ms]
  have hpos_ev : ∀ᶠ t in 𝓝[>] c.start, 0 < (e (c.curve t)).1 := by
    have hslope := hderiv_f.tendsto_slope_zero_right
    have hev := hslope.eventually (lt_mem_nhds hv0_pos)
    rw [eventually_nhdsWithin_iff] at hev ⊢
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.mp hev
    refine Metric.eventually_nhds_iff.mpr ⟨δ₁, hδ₁, fun t ht hgt => ?_⟩
    have hd_pos : 0 < t - c.start := sub_pos.mpr hgt
    have hd_lt : dist (t - c.start) 0 < δ₁ := by
      simpa [Real.dist_eq, abs_of_pos hd_pos] using ht
    have hsl_pos : 0 < (t - c.start)⁻¹ • ((e (c.curve (c.start + (t - c.start)))).1 -
        (e (c.curve c.start)).1) := h1 hd_lt hd_pos
    rw [hf_zero, sub_zero, add_sub_cancel, smul_eq_mul] at hsl_pos
    have hmul := mul_pos hd_pos hsl_pos
    rwa [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul] at hmul
  have hin_ball : ∀ᶠ t in 𝓝[Icc c.start c.finish] c.start,
      c.curve t ∈ e.source ∧ e (c.curve t) ∈ Metric.ball ((0 : ℝ), u s) r_b := by
    have h1 : ∀ᶠ t in 𝓝[Icc c.start c.finish] c.start, c.curve t ∈ e.source :=
      hc_cont_st.eventually (e.open_source.mem_nhds (hc_st.symm ▸ hms_esrc))
    have h2 : ∀ᶠ t in 𝓝[Icc c.start c.finish] c.start,
        e (c.curve t) ∈ Metric.ball ((0 : ℝ), u s) r_b := by
      have hec : ContinuousWithinAt (fun t => e (c.curve t)) (Icc c.start c.finish) c.start :=
        he_sm_st.continuousAt.comp_continuousWithinAt hc_cont_st
      exact hec.eventually (Metric.isOpen_ball.mem_nhds (by simp [hc_st, he_ms, hr_b_pos]))
    exact h1.and h2
  -- Pick `t₁ ∈ (c.start, c.finish]` satisfying both conditions
  rw [eventually_nhdsWithin_iff] at hpos_ev hin_ball
  obtain ⟨δ_a, hδ_a, ha⟩ := Metric.eventually_nhds_iff.mp hpos_ev
  obtain ⟨δ_b, hδ_b, hb⟩ := Metric.eventually_nhds_iff.mp hin_ball
  let t₁ : ℝ := min c.finish (c.start + min (δ_a / 2) (δ_b / 2))
  have ht₁_gt : c.start < t₁ :=
    lt_min c.ordered (lt_add_of_pos_right _ (lt_min (half_pos hδ_a) (half_pos hδ_b)))
  have ht₁_le : t₁ ≤ c.finish := min_le_left _ _
  have ht₁_da : dist t₁ c.start < δ_a := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
    have h1 : t₁ ≤ c.start + min (δ_a / 2) (δ_b / 2) := min_le_right _ _
    have h2 : min (δ_a / 2) (δ_b / 2) ≤ δ_a / 2 := min_le_left _ _
    linarith
  have ht₁_db : dist t₁ c.start < δ_b := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
    have h1 : t₁ ≤ c.start + min (δ_a / 2) (δ_b / 2) := min_le_right _ _
    have h2 : min (δ_a / 2) (δ_b / 2) ≤ δ_b / 2 := min_le_right _ _
    linarith
  have hτ₁_pos : 0 < (e (c.curve t₁)).1 := ha ht₁_da ht₁_gt
  obtain ⟨hct₁_src, hect₁_ball⟩ := hb ht₁_db ⟨ht₁_gt.le, ht₁_le⟩
  let τ₁ : ℝ := (e (c.curve t₁)).1
  let x₁ : Vec3 := (e (c.curve t₁)).2
  have hseg_W : ∀ τ ∈ Icc (0 : ℝ) τ₁, (τ, x₁) ∈ W_good := by
    intro τ hτ
    apply hball_W
    rw [Metric.mem_ball, Prod.dist_eq] at hect₁_ball ⊢
    obtain ⟨hb1, hb2⟩ := max_lt_iff.mp hect₁_ball
    refine max_lt ?_ hb2
    change dist τ₁ 0 < r_b at hb1
    rw [Real.dist_eq, sub_zero, abs_of_pos hτ₁_pos] at hb1
    change dist τ 0 < r_b
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
    exact hτ.2.trans_lt hb1
  have hp₀_range : e.symm (0, x₁) ∈ Set.range m.map := by
    have hW0 := hseg_W 0 ⟨le_rfl, hτ₁_pos.le⟩
    have hO0 : e.symm (0, x₁) ∈ O_set := hW0.1.2
    have h0_eq : (e (e.symm (0, x₁))).1 = 0 := by rw [e.right_inv hW0.1.1]
    exact (hmark _ hO0).2 h0_eq
  have hp₁_eq : e.symm (τ₁, x₁) = c.curve t₁ := by
    have hpair_eq : (τ₁, x₁) = e (c.curve t₁) := Prod.ext rfl rfl
    rw [hpair_eq, e.left_inv hct₁_src]
  let vCurve : ℝ → M := fun τ => e.symm (τ, x₁)
  have hline_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) ∞ (fun r : ℝ => (r, x₁)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have hv_vel : ∀ τ : ℝ, (τ, x₁) ∈ e.target →
      curveVelocity (I := I₄) vCurve τ = vertVec (τ, x₁) := by
    intro τ hτ_tgt
    have hsm1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) ∞ (fun r : ℝ => (r, x₁)) τ :=
      hline_sm.contMDiffAt
    have hsm2 : ContMDiffAt 𝓘(ℝ, ℝ × Vec3) I₄ ∞ e.symm (τ, x₁) :=
      hnorm.inverse.contMDiffAt (e.open_target.mem_nhds hτ_tgt)
    have hcomp := mfderiv_comp_apply τ (hsm2.mdifferentiableAt (by simp))
      (hsm1.mdifferentiableAt (by simp)) (1 : ℝ)
    have hlin : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) (fun r : ℝ => (r, x₁)) τ (1 : ℝ) =
        ((1 : ℝ), (0 : Vec3)) := by
      rw [mfderiv_eq_fderiv, (hasFDerivAt_prodMk_left τ x₁).fderiv]
      rfl
    unfold curveVelocity
    change mfderiv 𝓘(ℝ, ℝ) I₄ (e.symm ∘ fun r : ℝ => (r, x₁)) τ (1 : ℝ) = _
    rw [hcomp, hlin]
  let piece_v : SmoothCurvePiece I₄ (e.symm (0, x₁)) (c.curve t₁) :=
    { start := 0
      finish := τ₁
      ordered := hτ₁_pos
      curve := vCurve
      start_eq := rfl
      finish_eq := hp₁_eq
      smooth := fun τ hτ =>
        (hnorm.inverse.contMDiffAt (e.open_target.mem_nhds (hseg_W τ hτ).1.1)).comp τ
          hline_sm.contMDiffAt }
  have hchr₀₁ : T.Chronological (e.symm (0, x₁)) (c.curve t₁) := by
    refine Relation.TransGen.single ⟨piece_v, fun τ hτ => (piece_v.smooth τ hτ).contMDiffWithinAt,
      fun τ hτ => ?_⟩
    have hWτ := hseg_W τ hτ
    change T.FutureTimelikeAt (vCurve τ) (curveVelocity (I := I₄) vCurve τ)
    rw [hv_vel τ hWτ.1.1]
    exact hWτ.2
  have hchr_q : T.Chronological (e.symm (0, x₁)) q :=
    hchr₀₁.trans_causal (c.causal_between hc ⟨ht₁_gt.le, ht₁_le⟩).2
  exact ⟨e.symm (0, x₁), hp₀_range, hchr_q⟩

/-- Any causal curve starting at `m.map s` either stays at `m.map s` or enters
`I⁺_T(range m.map)`. -/
theorem causal_from_marking_eq_or_chronologicalFuture
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g} {m : SpacelikeMarking g Vec3 S}
    (hfut_norm : ∀ s : S, g.form (m.map s) (T.field (m.map s)) (m.normal s) < 0)
    (s : S) {q : M} (hsq : T.Causal (m.map s) q) :
    q = m.map s ∨ q ∈ T.chronologicalFuture (Set.range m.map) := by
  have haux : ∀ {u v : M}, T.Causal u v → u = m.map s →
      v = m.map s ∨ v ∈ T.chronologicalFuture (Set.range m.map) := by
    intro u v huv
    induction huv using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro hu
      exact Or.inl hu
    | head hstep hrest _ =>
      intro hu
      subst hu
      rcases hstep with ⟨c, hc⟩
      obtain ⟨a, ha, hachr⟩ :=
        causalPiece_from_marking_mem_chronologicalFuture hfut_norm s c hc
      exact Or.inr ⟨a, ha, hachr.trans_causal hrest⟩
  exact haux hsq rfl

/-- **Strict acausality of a marked achronal spacelike hypersurface**:
if `Set.range m.map` is achronal and `m.normal` is future-directed, then no two distinct points
of `S` are causally related along `m.map`. -/
theorem acausal_marking
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g} {m : SpacelikeMarking g Vec3 S}
    (hfut_norm : ∀ s : S, g.form (m.map s) (T.field (m.map s)) (m.normal s) < 0)
    (hachr : CauchySplitting.Achronal T (Set.range m.map))
    {s₁ s₂ : S} (h12 : T.Causal (m.map s₁) (m.map s₂)) :
    s₁ = s₂ := by
  rcases causal_from_marking_eq_or_chronologicalFuture hfut_norm s₁ h12 with heq | hchr
  · exact m.embedded.isEmbedding.injective heq.symm
  · exfalso
    exact disjoint_left.mp (MGHD.disjoint_self_chronologicalFuture hachr)
      (mem_range_self s₂) hchr

lemma initialPast3_marking
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g} {m : SpacelikeMarking g Vec3 S}
    (hfut_norm : ∀ s : S, g.form (m.map s) (T.field (m.map s)) (m.normal s) < 0)
    (hachr : CauchySplitting.Achronal T (Set.range m.map))
    (s : S) :
    initialPast3 T m (m.map s) = {s} := by
  ext s'
  change T.Causal (m.map s') (m.map s) ↔ s' = s
  exact ⟨fun h => acausal_marking hfut_norm hachr h,
    fun h => h ▸ Relation.ReflTransGen.refl⟩

lemma initialFuture3_marking
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g} {m : SpacelikeMarking g Vec3 S}
    (hfut_norm : ∀ s : S, g.form (m.map s) (T.field (m.map s)) (m.normal s) < 0)
    (hachr : CauchySplitting.Achronal T (Set.range m.map))
    (s : S) :
    initialFuture3 T m (m.map s) = {s} := by
  ext s'
  change T.Causal (m.map s) (m.map s') ↔ s' = s
  exact ⟨fun h => (acausal_marking hfut_norm hachr h).symm,
    fun h => h ▸ Relation.ReflTransGen.refl⟩

/-- **Compactness of initial causal pasts (`isCompact_initialPast3`)**:
in any globally hyperbolic 4D spacetime with achronal Cauchy marking `m`, `initialPast3 T m q`
is compact in `S` for every `q : M`. -/
theorem isCompact_initialPast3
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g} {m : SpacelikeMarking g Vec3 S}
    (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q))
    (hachr : CauchySplitting.Achronal T (Set.range m.map))
    (hcauchy : T.IsCauchyOn (Set.range m.map) Set.univ)
    (q : M) :
    IsCompact (initialPast3 T m q) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Vec4 M
  let : SigmaCompactSpace M := inferInstance
  have hcpt_M : IsCompact (T.causalPast {q} ∩ Set.range m.map) :=
    MGHD.isCompact_causalPast_inter_cauchy T strong compact hachr hcauchy q
  rw [initialPast3_preimage_eq, m.embedded.isEmbedding.isCompact_iff]
  have himg : m.map '' (m.map ⁻¹' (T.causalPast {q} ∩ Set.range m.map)) =
      T.causalPast {q} ∩ Set.range m.map :=
    image_preimage_eq_of_subset inter_subset_right
  rwa [himg]

/-- Dual compactness of `initialFuture3 T m q` in `S` for every `q : M`. -/
theorem isCompact_initialFuture3
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g} {m : SpacelikeMarking g Vec3 S}
    (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q))
    (hachr : CauchySplitting.Achronal T (Set.range m.map))
    (hcauchy : T.IsCauchyOn (Set.range m.map) Set.univ)
    (q : M) :
    IsCompact (initialFuture3 T m q) := by
  rw [← initialPast3_reverseTime]
  exact isCompact_initialPast3 (MGHD.reverseTime_stronglyCausal T strong)
    (fun p r => by rw [MGHD.reverseTime_causalDiamond]; exact compact r p)
    (MGHD.reverseTime_achronal T hachr) (MGHD.reverseTime_isCauchyOn T hcauchy) q

/-- Any chronological pair `(p, w)` from `p ∈ I⁻_T(A)` to `w ∈ J⁺_T(A)` across an achronal
Cauchy hypersurface `A` intersects `A` at an intermediate event `z ∈ A` with `p ≤ z ≤ w`. -/
private lemma exists_cauchy_crossing_of_chronological
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (strong : T.StronglyCausal)
    {A : Set M} (hachr : CauchySplitting.Achronal T A) (hcauchy : T.IsCauchyOn A Set.univ)
    {p w : M} (hp : p ∈ T.chronologicalPast A) (hw : w ∈ T.causalFuture A)
    (hpw : T.Chronological p w) :
    ∃ z ∈ A, T.Causal p z ∧ T.Causal z w := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Vec4 M
  let : SigmaCompactSpace M := inferInstance
  have hF_closed : IsClosed (T.causalFuture A) :=
    MGHD.isClosed_causalFuture_of_cauchy strong hachr hcauchy
  have hP_closed : IsClosed (T.causalPast A) :=
    MGHD.isClosed_causalPast_of_cauchy strong hachr hcauchy
  have hpiece_cross : ∀ {u v : M} (c : SmoothCurvePiece I₄ u v),
      c.IsFutureCausal T → u ∉ T.causalFuture A → v ∈ T.causalFuture A →
      ∃ z ∈ A, T.Causal u z ∧ T.Causal z v := by
    intro u v c hc hu_notF hv_F
    by_cases hv_P : v ∈ T.causalPast A
    · have hv_A : v ∈ A := by
        rw [← MGHD.causalFuture_inter_causalPast_eq strong hachr hcauchy]
        exact ⟨hv_F, hv_P⟩
      exact ⟨v, hv_A, Relation.ReflTransGen.single ⟨c, hc⟩, Relation.ReflTransGen.refl⟩
    · by_contra! hno
      have hc_cont : ContinuousOn c.curve (Icc c.start c.finish) := fun t ht =>
        (c.smooth t ht).continuousAt.continuousWithinAt
      let SP : Set ℝ := Icc c.start c.finish ∩ c.curve ⁻¹' T.causalPast A
      let SF : Set ℝ := Icc c.start c.finish ∩ c.curve ⁻¹' T.causalFuture A
      have hSP_cl : IsClosed SP :=
        hc_cont.preimage_isClosed_of_isClosed isClosed_Icc hP_closed
      have hSF_cl : IsClosed SF :=
        hc_cont.preimage_isClosed_of_isClosed isClosed_Icc hF_closed
      let U₁ : Set ℝ := SFᶜ
      let U₂ : Set ℝ := SPᶜ
      have hU₁_open : IsOpen U₁ := hSF_cl.isOpen_compl
      have hU₂_open : IsOpen U₂ := hSP_cl.isOpen_compl
      have hcov_open : Icc c.start c.finish ⊆ U₁ ∪ U₂ := by
        intro t ht
        by_cases htF : c.curve t ∈ T.causalFuture A
        · right
          intro htSP
          have htA : c.curve t ∈ A := by
            rw [← MGHD.causalFuture_inter_causalPast_eq strong hachr hcauchy]
            exact ⟨htF, htSP.2⟩
          obtain ⟨huz, hzv⟩ := c.causal_between hc ht
          exact hno (c.curve t) htA huz hzv
        · left
          exact fun htSF => htF htSF.2
      have hne₁ : (Icc c.start c.finish ∩ U₁).Nonempty := by
        refine ⟨c.start, ⟨le_rfl, c.ordered.le⟩, fun htSF => hu_notF ?_⟩
        have hst : c.curve c.start = u := c.start_eq
        simpa [hst] using htSF.2
      have hne₂ : (Icc c.start c.finish ∩ U₂).Nonempty := by
        refine ⟨c.finish, ⟨c.ordered.le, le_rfl⟩, fun htSP => hv_P ?_⟩
        have hfin : c.curve c.finish = v := c.finish_eq
        simpa [hfin] using htSP.2
      obtain ⟨r, hr_Icc, hr₁, hr₂⟩ :=
        isPreconnected_Icc U₁ U₂ hU₁_open hU₂_open hcov_open hne₁ hne₂
      have hnotF : c.curve r ∉ T.causalFuture A := fun hF => hr₁ ⟨hr_Icc, hF⟩
      have hnotP : c.curve r ∉ T.causalPast A := fun hP => hr₂ ⟨hr_Icc, hP⟩
      rcases MGHD.mem_or_chronological_of_cauchy strong hcauchy (c.curve r) with hA | hF | hP
      · exact hnotF ⟨c.curve r, hA, Relation.ReflTransGen.refl⟩
      · exact hnotF (let ⟨a, ha, h1⟩ := hF; ⟨a, ha, h1.causal⟩)
      · exact hnotP (let ⟨b, hb, h1⟩ := hP; ⟨b, hb, h1.causal⟩)
  have hp_notF : p ∉ T.causalFuture A :=
    disjoint_right.mp (MGHD.disjoint_causalFuture_chronologicalPast T strong hachr hcauchy) hp
  have hchain : ∀ {u v : M}, T.Causal u v → u ∉ T.causalFuture A → v ∈ T.causalFuture A →
      ∃ z ∈ A, T.Causal u z ∧ T.Causal z v := by
    intro u v huv
    induction huv using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro hu hv
      exact (hu hv).elim
    | head hstep hrest ih =>
      intro hu hv
      rcases hstep with ⟨c, hc⟩
      rename_i m_mid
      by_cases hm_F : m_mid ∈ T.causalFuture A
      · obtain ⟨z, hzA, huz, hzm⟩ := hpiece_cross c hc hu hm_F
        exact ⟨z, hzA, huz, hzm.trans hrest⟩
      · obtain ⟨z, hzA, hmz, hzv⟩ := ih hm_F hv
        exact ⟨z, hzA, (Relation.ReflTransGen.single ⟨c, hc⟩).trans hmz, hzv⟩
  exact hchain hpw.causal hp_notF hw

/-- **Closed-Limit Observation (`initialPast3_limit_subset`)**:
if `L ⊆ S` is closed, `W ⊆ J⁺_T(range m.map)` has `initialPast3 T m w ⊆ L` for every `w ∈ W`,
and `q ∈ closure W`, then `initialPast3 T m q ⊆ L`. -/
theorem initialPast3_limit_subset
    {S : Type*} [TopologicalSpace S] [SecondCountableTopology S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g} {m : SpacelikeMarking g Vec3 S}
    (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q))
    (hachr : CauchySplitting.Achronal T (Set.range m.map))
    (hcauchy : T.IsCauchyOn (Set.range m.map) Set.univ)
    (hacausal : ∀ {s₁ s₂ : S}, T.Causal (m.map s₁) (m.map s₂) → s₁ = s₂)
    {L : Set S} (hL : IsClosed L)
    {W : Set M} (hW_fut : W ⊆ T.causalFuture (Set.range m.map))
    (hW_sub : ∀ w ∈ W, initialPast3 T m w ⊆ L)
    {q : M} (hq : q ∈ closure W) :
    initialPast3 T m q ⊆ L := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Vec4 M
  let : SigmaCompactSpace M := inferInstance
  intro s hs
  obtain ⟨F⟩ := CauchySplitting.exists_timelike_maximal_flow (T := T)
  let x₀ : M := m.map s
  have h0_dom : (0 : ℝ) ∈ F.orbitDomain x₀ := F.orbitDomain_zero x₀
  obtain ⟨δ₀, hδ₀_pos, hball_dom⟩ :=
    Metric.isOpen_iff.mp (F.orbitDomain_open x₀) 0 h0_dom
  let τ₀ : ℝ := -(δ₀ / 2)
  have hτ₀_neg : τ₀ < 0 := by dsimp [τ₀]; linarith
  have hIcc_dom : Icc τ₀ 0 ⊆ F.orbitDomain x₀ := by
    intro r hr
    apply hball_dom
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos hr.2]
    dsimp [τ₀] at hr
    linarith [hr.1]
  let p₀ : M := F.native.flow τ₀ x₀
  let τ_seq : ℕ → ℝ := fun n => τ₀ / ((n : ℝ) + 2)
  let p_seq : ℕ → M := fun n => F.native.flow (τ_seq n) x₀
  have hτ_bounds : ∀ n : ℕ, τ₀ < τ_seq n ∧ τ_seq n < 0 := by
    intro n
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
    dsimp [τ_seq]
    constructor
    · rw [lt_div_iff₀ hn_pos]
      nlinarith [hτ₀_neg, hn2]
    · exact div_neg_of_neg_of_pos hτ₀_neg hn_pos
  have hp_tend : Tendsto p_seq atTop (𝓝 x₀) := by
    have hτ_tend : Tendsto τ_seq atTop (𝓝 0) := by
      simpa [τ_seq] using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hflow_cont : ContinuousAt (fun r : ℝ => F.native.flow r x₀) 0 :=
      ((F.orbit_timelike x₀).1.contMDiffAt
        ((F.orbitDomain_open x₀).mem_nhds h0_dom)).continuousAt
    have hcomp := hflow_cont.tendsto.comp hτ_tend
    rwa [F.native.initial x₀] at hcomp
  have hex_sn : ∀ n : ℕ, ∃ sn : S,
      sn ∈ initialFuture3 T m p₀ ∧ sn ∈ L ∧ T.Causal (p_seq n) (m.map sn) := by
    intro n
    have hb := hτ_bounds n
    have hτn_dom : τ_seq n ∈ F.orbitDomain x₀ := hIcc_dom ⟨hb.1.le, hb.2.le⟩
    have hτ₀_dom : τ₀ ∈ F.orbitDomain x₀ := hIcc_dom ⟨le_rfl, hτ₀_neg.le⟩
    have hp₀_pn : T.Chronological p₀ (p_seq n) :=
      F.orbit_chronological hτ₀_dom hτn_dom hb.1
    have hpn_x₀ : T.Chronological (p_seq n) x₀ := by
      simpa [p_seq, x₀, F.native.initial] using F.orbit_chronological hτn_dom h0_dom hb.2
    have hpn_P : p_seq n ∈ T.chronologicalPast (Set.range m.map) :=
      ⟨x₀, mem_range_self s, hpn_x₀⟩
    have hpn_q : T.Chronological (p_seq n) q := hpn_x₀.trans_causal hs
    have hq_open : q ∈ T.chronologicalFuture {p_seq n} := ⟨p_seq n, rfl, hpn_q⟩
    obtain ⟨wn, hwn_fut, hwn_W⟩ :=
      mem_closure_iff.mp hq (T.chronologicalFuture {p_seq n})
        (T.isOpen_chronologicalFuture {p_seq n}) hq_open
    have hpn_wn : T.Chronological (p_seq n) wn := by
      rcases hwn_fut with ⟨_, rfl, h1⟩; exact h1
    obtain ⟨zn, ⟨sn, hsn_eq⟩, hpn_zn, hzn_wn⟩ :=
      exists_cauchy_crossing_of_chronological strong hachr hcauchy hpn_P (hW_fut hwn_W) hpn_wn
    rw [← hsn_eq] at hpn_zn hzn_wn
    refine ⟨sn, hp₀_pn.causal.trans hpn_zn, hW_sub wn hwn_W hzn_wn, hpn_zn⟩
  choose s_seq hs_fut0 hs_L hs_caus using hex_sn
  have hcpt0 : IsCompact (initialFuture3 T m p₀) :=
    isCompact_initialFuture3 strong compact hachr hcauchy p₀
  obtain ⟨s_lim, _, φ, hφ_mono, hs_tend⟩ := hcpt0.tendsto_subseq hs_fut0
  have hs_lim_L : s_lim ∈ L :=
    hL.mem_of_tendsto hs_tend (Eventually.of_forall fun n => hs_L (φ n))
  have hclosed_J : IsClosed {p : M × M | T.Causal p.1 p.2} :=
    GeodesicExponential.globallyHyperbolic_isClosed_causal strong compact
  have hpair_tend : Tendsto (fun n : ℕ => (p_seq (φ n), m.map (s_seq (φ n))))
      atTop (𝓝 (m.map s, m.map s_lim)) :=
    (hp_tend.comp hφ_mono.tendsto_atTop).prodMk_nhds
      ((m.embedded.contMDiff.continuous.tendsto s_lim).comp hs_tend)
  have hcaus_lim : T.Causal (m.map s) (m.map s_lim) :=
    hclosed_J.mem_of_tendsto hpair_tend (Eventually.of_forall fun n => hs_caus (φ n))
  rwa [hacausal hcaus_lim]

/-- Dual **Closed-Limit Observation (`initialFuture3_limit_subset`)** on `J⁻_T(range m.map)`. -/
theorem initialFuture3_limit_subset
    {S : Type*} [TopologicalSpace S] [SecondCountableTopology S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g} {m : SpacelikeMarking g Vec3 S}
    (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q))
    (hachr : CauchySplitting.Achronal T (Set.range m.map))
    (hcauchy : T.IsCauchyOn (Set.range m.map) Set.univ)
    (hacausal : ∀ {s₁ s₂ : S}, T.Causal (m.map s₁) (m.map s₂) → s₁ = s₂)
    {L : Set S} (hL : IsClosed L)
    {W : Set M} (hW_past : W ⊆ T.causalPast (Set.range m.map))
    (hW_sub : ∀ w ∈ W, initialFuture3 T m w ⊆ L)
    {q : M} (hq : q ∈ closure W) :
    initialFuture3 T m q ⊆ L := by
  rw [← initialPast3_reverseTime]
  refine initialPast3_limit_subset
    (MGHD.reverseTime_stronglyCausal T strong)
    (fun p r => by rw [MGHD.reverseTime_causalDiamond]; exact compact r p)
    (MGHD.reverseTime_achronal T hachr)
    (MGHD.reverseTime_isCauchyOn T hcauchy)
    (fun h => (hacausal ((MGHD.reverseTime_causal T).mp h)).symm)
    hL
    (by rwa [MGHD.reverseTime_causalFuture])
    (fun w hw => by rw [initialPast3_reverseTime]; exact hW_sub w hw)
    hq


/-! ### 2. Canonical Compact Exhaustion of an Asymptotically Flat 3-Manifold `(S, E)` -/

/-- Canonical compact stage `K_n ⊆ S` of an asymptotically flat 3-manifold `(S, E)`:
the compact core union the closed exterior annuli `{R₀ + 1 ≤ ‖x‖ ≤ R₀ + 2 + n}` across all
`E.numEnds` asymptotically flat ends. -/
def afCompactExhaustion3 {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S) (n : ℕ) : Set S :=
  E.core ∪ ⋃ a : Fin E.numEnds, (E.endChart a).symm '' endAnnulusSet3 E n

theorem isCompact_afCompactExhaustion3
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S) (n : ℕ) :
    IsCompact (afCompactExhaustion3 E n) := by
  refine E.isCompact_core.union (isCompact_iUnion fun a => ?_)
  have hann_sub : endAnnulusSet3 E n ⊆ (E.endChart a).target :=
    Set.Subset.trans (fun _ hx => hx.1) (endDomainSet3_subset_target E a)
  exact (isCompact_endAnnulusSet3 E n).image_of_continuousOn
    ((E.endChart a).continuousOn_symm.mono hann_sub)

theorem monotone_afCompactExhaustion3
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S) :
    Monotone (afCompactExhaustion3 E) := by
  intro m n hmn s hs
  rcases hs with hcore | hend
  · exact Or.inl hcore
  · right
    rcases mem_iUnion.mp hend with ⟨a, x, hx, rfl⟩
    refine mem_iUnion.mpr ⟨a, x, ⟨hx.1, ?_⟩, rfl⟩
    have hmn_r : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    linarith [hx.2, hmn_r]

theorem iUnion_afCompactExhaustion3_eq_univ
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S) :
    (⋃ n : ℕ, afCompactExhaustion3 E n) = Set.univ := by
  ext s
  simp only [mem_univ, iff_true, mem_iUnion]
  by_cases hs_core : s ∈ E.core
  · exact ⟨0, Or.inl hs_core⟩
  · have hs_compl : s ∈ E.coreᶜ := hs_core
    rcases mem_iUnion.mp (E.compl_core_subset hs_compl) with ⟨a, x, hx, rfl⟩
    change E.R₀ + 1 < ‖x‖ at hx
    let n : ℕ := Nat.ceil (‖x‖ - E.R₀)
    refine ⟨n, Or.inr (mem_iUnion.mpr ⟨a, x, ⟨hx.le, ?_⟩, rfl⟩)⟩
    have hceil : ‖x‖ - E.R₀ ≤ (n : ℝ) := Nat.le_ceil _
    linarith

/-- Any point `s ∉ afCompactExhaustion3 E n` lies in one of the exterior asymptotically flat
ends at Euclidean coordinate radius strictly larger than `E.R₀ + 2 + n`. -/
theorem endRadius_gt_of_notMem_afCompactExhaustion3
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S) {n : ℕ} {s : S}
    (hs : s ∉ afCompactExhaustion3 E n) :
    ∃ a : Fin E.numEnds, s ∈ (E.endChart a).source ∧
      E.R₀ + 2 + (n : ℝ) < ‖E.endChart a s‖ := by
  have hs_not_core : s ∉ E.core := fun hc => hs (Or.inl hc)
  rcases mem_iUnion.mp (E.compl_core_subset hs_not_core) with ⟨a, x, hx_gt, hs_eq⟩
  change E.R₀ + 1 < ‖x‖ at hx_gt
  have hx_tgt : x ∈ (E.endChart a).target := by
    rw [E.endChart_target a]; change E.R₀ < ‖x‖; linarith
  have hs_src : s ∈ (E.endChart a).source := hs_eq ▸ (E.endChart a).map_target hx_tgt
  have hchart_s : E.endChart a s = x := by
    rw [← hs_eq, (E.endChart a).right_inv hx_tgt]
  refine ⟨a, hs_src, ?_⟩
  rw [hchart_s]
  by_contra hle
  push Not at hle
  exact hs (Or.inr (mem_iUnion.mpr ⟨a, x, ⟨hx_gt.le, hle⟩, hs_eq⟩))


/-! ### 3. Future-Slice Under-Graph Exit Boxes and Future-Timelike Vertical Pullbacks -/

theorem isOpenFutureSet4_chronologicalFuture
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} (T : TimeOrientation g) (A : Set M) :
    IsOpenFutureSet4 T (T.chronologicalFuture A) :=
  ⟨T.isOpen_chronologicalFuture A,
    fun _ ⟨a, ha, hap⟩ _ hpq => ⟨a, ha, hap.trans_causal hpq⟩⟩

/-- No future-timelike maximal geodesic starting on or to the past of an achronal Cauchy
hypersurface `A` can avoid entering `I⁺_T(A)`. Consequently,
`IsExteriorTimelikeCompleteOutside4 g T (T.chronologicalFuture A)` holds unconditionally. -/
theorem isExteriorTimelikeCompleteOutside4_chronologicalFuture_cauchy
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (strong : T.StronglyCausal)
    {A : Set M} (hachr : CauchySplitting.Achronal T A)
    (hcauchy : T.IsCauchyOn A Set.univ) :
    IsExteriorTimelikeCompleteOutside4 g T (T.chronologicalFuture A) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Vec4 M
  let : SigmaCompactSpace M := inferInstance
  obtain ⟨D, hm, ht⟩ := AtlasConnection.existsCompatibleTorsionFree g.toPseudoRiemannianMetric
  have hreg := g.toPseudoRiemannianMetric.compatible_torsionFree_smooth D hm ht
  refine ⟨D, hreg, hm, ht, fun u hu_out hu_ft havoid => ?_⟩
  rcases MGHD.mem_or_chronological_of_cauchy strong hcauchy u.1 with huA | huF | huP
  · let J₀ := GeodesicFlow.geodesicTimeDomain D hreg u
    obtain ⟨δ, hδ_pos, hball⟩ :=
      Metric.isOpen_iff.mp (GeodesicFlow.geodesicTimeDomain_open D hreg u) 0
        (GeodesicFlow.geodesicTimeDomain_zero D hreg u)
    let t₁ : ℝ := δ / 2
    have ht₁_pos : 0 < t₁ := half_pos hδ_pos
    have hIcc : Icc (0 : ℝ) t₁ ⊆ J₀ := by
      intro s hs
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      dsimp [t₁] at hs
      linarith [hs.2]
    let γ := GeodesicFlow.maximalGeodesic D hreg u
    have hspec := GeodesicFlow.maximalGeodesic_spec D hreg u
    have hft_all := (GeodesicFlow.geodesic_future_timelike D hreg T hm u hu_ft).2
    let piece : SmoothCurvePiece I₄ u.1 (γ t₁) :=
      { start := 0
        finish := t₁
        ordered := ht₁_pos
        curve := γ
        start_eq := congrArg (·.1) (GeodesicFlow.maximalGeodesic_initial D hreg u)
        finish_eq := rfl
        smooth := fun s hs =>
          hspec.1.1.contMDiffAt
            ((GeodesicFlow.geodesicTimeDomain_open D hreg u).mem_nhds (hIcc hs)) }
    have hchr : T.Chronological u.1 (γ t₁) :=
      Relation.TransGen.single
        ⟨piece, fun s hs => (piece.smooth s hs).contMDiffWithinAt,
          fun s hs => hft_all s (hIcc hs)⟩
    exact False.elim (havoid t₁ ht₁_pos.le (hIcc ⟨ht₁_pos.le, le_rfl⟩) ⟨u.1, huA, hchr⟩)
  · exact False.elim (hu_out huF)
  · have hnz : u.2 ≠ 0 := fun hz => by simpa [hz] using hu_ft.1
    obtain ⟨t, ht_dom, ht_pos, ht_F⟩ :=
      MGHD.isFutureInextendible_geodesic_enters_future T D hreg hm strong hachr hcauchy
        u huP ⟨hu_ft.1.le, hu_ft.2.le⟩ hnz
    exact False.elim (havoid t ht_pos.le ht_dom ht_F)

/-- Adapted Lipschitz under-graph future exit box whose entire open under-graph region lies in
`ι '' I⁺_T(range m.map)` (strictly to the future of the marked initial Cauchy hypersurface). -/
structure FutureSliceExitBox4
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation g) (m : SpacelikeMarking g Vec3 S)
    {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext) where
  B : UnderGraphBoundaryChart4 g T g_ext ι
  hunder_future : ∀ y ∈ Metric.ball (0 : Vec3) B.r, ∀ t ∈ Set.Ioo (-B.ε₀) (B.f y),
    B.c.symm (joinTimeSpatial4 t y) ∈ ι '' T.chronologicalFuture (Set.range m.map)

/-- Every proper `C⁰` future extension `(M_ext, g_ext, ι)` of a globally hyperbolic spacetime
`(M, g, T)` with achronal Cauchy marking `m` and `(futureBoundary4 g T g_ext ι).Nonempty` admits
a `FutureSliceExitBox4`. -/
theorem exists_futureSliceExitBox4_of_properC0
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g} {m : SpacelikeMarking g Vec3 S}
    (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q))
    (hachr : CauchySplitting.Achronal T (Set.range m.map))
    (hcauchy : T.IsCauchyOn (Set.range m.map) Set.univ)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (hbdy : (futureBoundary4 g T g_ext ι).Nonempty) :
    Nonempty (FutureSliceExitBox4 g T m g_ext ι) := by
  have hgh : IsGloballyHyperbolicSpacetime4 g T := ⟨strong, compact⟩
  have hopenF := isOpenFutureSet4_chronologicalFuture T (Set.range m.map)
  have hextF :=
    isExteriorTimelikeCompleteOutside4_chronologicalFuture_cauchy strong hachr hcauchy
  obtain ⟨B_ug, htrap⟩ :=
    exists_trappedUnderGraphBoundaryChart4_of_exteriorTimelikeComplete hgh hopenF hextF hc0 hbdy
  exact ⟨⟨B_ug, htrap⟩⟩

def toSCMetric4_dich
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) :
    TruthMines.StrongCosmicCensorship.ContinuousLorentzianMetric4 M_ext where
  form := g_ext.form
  continuous_form := g_ext.continuous_form
  symmetric := g_ext.symmetric
  nondegenerate := g_ext.nondegenerate
  index_one := g_ext.index_one

lemma toSCProperC0_dich
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι) :
    TruthMines.StrongCosmicCensorship.IsProperC0Extension4 g (toSCMetric4_dich g_ext) ι where
  smooth_emb := hc0.smooth_emb
  injective := hc0.injective
  isOpenMap := hc0.isOpenMap
  proper_range := hc0.proper_range
  isometry := hc0.isometry

private lemma basisVec4_eq_bhu_dich (μ : Fin 4) :
    TruthMines.BlackHoleUniqueness.basisVec4 μ = basisVec4 μ := by
  ext ν
  fin_cases μ <;> fin_cases ν <;>
    simp [basisVec4, TruthMines.BlackHoleUniqueness.basisVec4]

/-- Maximal-atlas pullback chart `B.c ∘ ι` on `M` associated to `F : FutureSliceExitBox4`. -/
def FutureSliceExitBox4.pullbackChart
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g} {m : SpacelikeMarking g Vec3 S}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (F : FutureSliceExitBox4 g T m g_ext ι)
    (hc0 : IsProperC0Extension4 g g_ext ι) (s₀ : S) :
    OpenPartialHomeomorph M Vec4 :=
  TruthMines.StrongCosmicCensorship.pullbackChart4
    (toSCProperC0_dich hc0) F.B.c F.B.hc_atlas (m.map s₀)

lemma FutureSliceExitBox4.pullbackChart_mem_maximalAtlas
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g} {m : SpacelikeMarking g Vec3 S}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (F : FutureSliceExitBox4 g T m g_ext ι)
    (hc0 : IsProperC0Extension4 g g_ext ι) (s₀ : S) :
    F.pullbackChart hc0 s₀ ∈ IsManifold.maximalAtlas I₄ ∞ M :=
  TruthMines.StrongCosmicCensorship.pullbackChart4_mem_maximalAtlas
    (toSCProperC0_dich hc0) F.B.c F.B.hc_atlas (m.map s₀)

/-- Pullback event `ι⁻¹(B.c.symm (joinTimeSpatial4 t y)) ∈ M` along the vertical exit line over
spatial parameter `y` at coordinate height `t`. -/
def FutureSliceExitBox4.verticalPoint
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g} {m : SpacelikeMarking g Vec3 S}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (F : FutureSliceExitBox4 g T m g_ext ι)
    (hc0 : IsProperC0Extension4 g g_ext ι) (s₀ : S) (y : Vec3) (t : ℝ) : M :=
  (F.pullbackChart hc0 s₀).symm (joinTimeSpatial4 t y)

lemma FutureSliceExitBox4.joinTimeSpatial4_mem_pullbackTarget
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g} {m : SpacelikeMarking g Vec3 S}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (F : FutureSliceExitBox4 g T m g_ext ι)
    (hc0 : IsProperC0Extension4 g g_ext ι) (s₀ : S)
    {y : Vec3} (hy : y ∈ Metric.ball (0 : Vec3) F.B.r)
    {t : ℝ} (ht : t ∈ Set.Ioo (-F.B.ε₀) (F.B.f y)) :
    joinTimeSpatial4 t y ∈ (F.pullbackChart hc0 s₀).target := by
  have hy_cb : y ∈ Metric.closedBall (0 : Vec3) F.B.r := Metric.ball_subset_closedBall hy
  have hf_hi : F.B.f y ≤ F.B.ε₀ / 2 := (F.B.hf_bounds y hy_cb).2
  have ht_Icc : t ∈ Set.Icc (-F.B.ε₀) F.B.ε₀ :=
    ⟨ht.1.le, ht.2.le.trans (by linarith [F.B.hε₀_pos])⟩
  exact ⟨F.B.hbox_target t ht_Icc y hy_cb, F.B.hunder_range y hy t ht⟩

lemma FutureSliceExitBox4.ι_verticalPoint
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g} {m : SpacelikeMarking g Vec3 S}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (F : FutureSliceExitBox4 g T m g_ext ι)
    (hc0 : IsProperC0Extension4 g g_ext ι) (s₀ : S)
    {y : Vec3} (hy : y ∈ Metric.ball (0 : Vec3) F.B.r)
    {t : ℝ} (ht : t ∈ Set.Ioo (-F.B.ε₀) (F.B.f y)) :
    ι (F.verticalPoint hc0 s₀ y t) = F.B.c.symm (joinTimeSpatial4 t y) :=
  TruthMines.StrongCosmicCensorship.pullbackChart4_symm_ι
    (toSCProperC0_dich hc0) F.B.c F.B.hc_atlas (m.map s₀)
    (F.joinTimeSpatial4_mem_pullbackTarget hc0 s₀ hy ht)

lemma FutureSliceExitBox4.verticalPoint_mem_chronologicalFuture
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g} {m : SpacelikeMarking g Vec3 S}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (F : FutureSliceExitBox4 g T m g_ext ι)
    (hc0 : IsProperC0Extension4 g g_ext ι) (s₀ : S)
    {y : Vec3} (hy : y ∈ Metric.ball (0 : Vec3) F.B.r)
    {t : ℝ} (ht : t ∈ Set.Ioo (-F.B.ε₀) (F.B.f y)) :
    F.verticalPoint hc0 s₀ y t ∈ T.chronologicalFuture (Set.range m.map) := by
  rcases F.hunder_future y hy t ht with ⟨q, hq_fut, hq_eq⟩
  have heq : q = F.verticalPoint hc0 s₀ y t :=
    hc0.injective (hq_eq.trans (F.ι_verticalPoint hc0 s₀ hy ht).symm)
  rwa [← heq]

private lemma contDiff_joinTimeSpatial4_dich :
    ContDiff ℝ ∞ (fun p : ℝ × Vec3 => joinTimeSpatial4 p.1 p.2) := by
  have heq : (fun p : ℝ × Vec3 => joinTimeSpatial4 p.1 p.2) =
      fun p : ℝ × Vec3 =>
        p.1 • basisVec4 0 + ∑ i : Fin 3, (p.2 i) • basisVec4 i.succ := by
    funext p; ext a
    simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [joinTimeSpatial4, basisVec4_apply]
    · simp only [joinTimeSpatial4, Fin.cases_succ, basisVec4_apply,
        Fin.succ_ne_zero, ↓reduceIte, mul_zero, zero_add, Fin.succ_inj]
      fin_cases j <;> simp
  rw [heq]
  refine (contDiff_fst.smul contDiff_const).add
    (ContDiff.sum fun i _ => ?_)
  exact (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).comp contDiff_snd).smul contDiff_const

lemma FutureSliceExitBox4.continuousAt_verticalPoint_spatial
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g} {m : SpacelikeMarking g Vec3 S}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (F : FutureSliceExitBox4 g T m g_ext ι)
    (hc0 : IsProperC0Extension4 g g_ext ι) (s₀ : S)
    {y₀ : Vec3} (hy₀ : y₀ ∈ Metric.ball (0 : Vec3) F.B.r)
    {t : ℝ} (ht : t ∈ Set.Ioo (-F.B.ε₀) (F.B.f y₀)) :
    ContinuousAt (fun y : Vec3 => F.verticalPoint hc0 s₀ y t) y₀ := by
  let cp := F.pullbackChart hc0 s₀
  have hcp := F.pullbackChart_mem_maximalAtlas hc0 s₀
  have hw₀ : joinTimeSpatial4 t y₀ ∈ cp.target :=
    F.joinTimeSpatial4_mem_pullbackTarget hc0 s₀ hy₀ ht
  have hsymm : ContinuousAt cp.symm (joinTimeSpatial4 t y₀) :=
    (contMDiffAt_symm_of_mem_maximalAtlas hcp hw₀).continuousAt
  have hjoin : Continuous (fun y : Vec3 => joinTimeSpatial4 t y) :=
    contDiff_joinTimeSpatial4_dich.continuous.comp (continuous_const.prodMk continuous_id)
  exact hsymm.comp hjoin.continuousAt

/-- **Strict future-timelike monotonicity along every vertical exit line**:
whenever `y ∈ B(0, r)` and `-ε₀ < t₁ < t₂ < f(y)`, the pullback event at height `t₁`
chronologically precedes the pullback event at height `t₂`. -/
theorem FutureSliceExitBox4.verticalPoint_chronological
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g} {m : SpacelikeMarking g Vec3 S}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (F : FutureSliceExitBox4 g T m g_ext ι)
    (hc0 : IsProperC0Extension4 g g_ext ι) (s₀ : S)
    {y : Vec3} (hy : y ∈ Metric.ball (0 : Vec3) F.B.r)
    {t₁ t₂ : ℝ} (ht₁_lo : -F.B.ε₀ < t₁) (ht₁₂ : t₁ < t₂) (ht₂_hi : t₂ < F.B.f y) :
    T.Chronological (F.verticalPoint hc0 s₀ y t₁) (F.verticalPoint hc0 s₀ y t₂) := by
  let cp := F.pullbackChart hc0 s₀
  have hcp : cp ∈ IsManifold.maximalAtlas I₄ ∞ M :=
    F.pullbackChart_mem_maximalAtlas hc0 s₀
  have hseg_ioo : ∀ τ ∈ Icc t₁ t₂, τ ∈ Set.Ioo (-F.B.ε₀) (F.B.f y) :=
    fun τ hτ => ⟨lt_of_lt_of_le ht₁_lo hτ.1, lt_of_le_of_lt hτ.2 ht₂_hi⟩
  have hseg_tgt : ∀ τ ∈ Icc t₁ t₂, joinTimeSpatial4 τ y ∈ cp.target :=
    fun τ hτ => F.joinTimeSpatial4_mem_pullbackTarget hc0 s₀ hy (hseg_ioo τ hτ)
  let γ_v : ℝ → M := fun τ => cp.symm (joinTimeSpatial4 τ y)
  have hline_cd : ContDiff ℝ ∞ (fun τ : ℝ => joinTimeSpatial4 τ y) :=
    contDiff_joinTimeSpatial4_dich.comp (contDiff_id.prodMk contDiff_const)
  have hline_fd : ∀ τ : ℝ,
      HasDerivAt (fun r : ℝ => joinTimeSpatial4 r y) (basisVec4 0) τ := by
    intro τ
    have heq : (fun r : ℝ => joinTimeSpatial4 r y) =
        fun r : ℝ => r • basisVec4 0 + joinTimeSpatial4 0 y := by
      funext r; ext a
      refine Fin.cases ?_ (fun i => ?_) a <;>
        simp [joinTimeSpatial4, basisVec4_apply]
    rw [heq]
    simpa using ((hasDerivAt_id τ).smul_const (basisVec4 0)).add_const (joinTimeSpatial4 0 y)
  have hvel_eq : ∀ τ ∈ Icc t₁ t₂,
      curveVelocity (I := I₄) γ_v τ = AtlasChart.field cp (basisVec4 0) (γ_v τ) := by
    intro τ hτ
    have hw_tgt : joinTimeSpatial4 τ y ∈ cp.target := hseg_tgt τ hτ
    have hq_src : γ_v τ ∈ cp.source := cp.map_target hw_tgt
    have hsm_symm : ContMDiffAt I₄ I₄ ∞ cp.symm (joinTimeSpatial4 τ y) :=
      contMDiffAt_symm_of_mem_maximalAtlas hcp hw_tgt
    have hmd_γ : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ γ_v τ :=
      (hsm_symm.comp τ hline_cd.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
    have hev : (cp ∘ γ_v) =ᶠ[𝓝 τ] fun r : ℝ => joinTimeSpatial4 r y := by
      have hp_nhds : (fun r : ℝ => joinTimeSpatial4 r y) ⁻¹' cp.target ∈ 𝓝 τ :=
        hline_cd.continuous.continuousAt.preimage_mem_nhds (cp.open_target.mem_nhds hw_tgt)
      filter_upwards [hp_nhds] with r hr
      exact cp.right_inv hr
    have hderiv_eq : deriv (cp ∘ γ_v) τ = basisVec4 0 :=
      hev.deriv_eq.trans (hline_fd τ).deriv
    rw [← hderiv_eq]
    obtain ⟨Jcp, hJcp⟩ := AtlasConnection.mvfderiv_chart_isInvertible cp hcp hq_src
    apply Jcp.injective
    change Jcp.toContinuousLinearMap (curveVelocity (I := I₄) γ_v τ) =
      Jcp.toContinuousLinearMap (AtlasChart.field cp (deriv (cp ∘ γ_v) τ) (γ_v τ))
    rw [hJcp]
    unfold mvfderiv
    simp only [ContinuousLinearMap.comp_apply]
    congr 1
    rw [AtlasChart.push_field cp hcp (deriv (cp ∘ γ_v) τ) hq_src]
    have hcp_md : MDifferentiableAt I₄ I₄ cp (γ_v τ) :=
      (contMDiffAt_of_mem_maximalAtlas hcp hq_src).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp τ hcp_md hmd_γ
    have h1 : mfderiv I₄ I₄ cp (γ_v τ) (curveVelocity (I := I₄) γ_v τ) =
        mfderiv 𝓘(ℝ, ℝ) I₄ (cp ∘ γ_v) τ (1 : ℝ) := by
      unfold curveVelocity
      rw [hcomp]; rfl
    rw [h1, mfderiv_eq_fderiv]; rfl
  let piece : SmoothCurvePiece I₄ (F.verticalPoint hc0 s₀ y t₁) (F.verticalPoint hc0 s₀ y t₂) :=
    { start := t₁
      finish := t₂
      ordered := ht₁₂
      curve := γ_v
      start_eq := rfl
      finish_eq := rfl
      smooth := fun τ hτ =>
        (contMDiffAt_symm_of_mem_maximalAtlas hcp (hseg_tgt τ hτ)).comp τ
          hline_cd.contMDiff.contMDiffAt }
  refine Relation.TransGen.single ⟨piece, fun τ hτ => (piece.smooth τ hτ).contMDiffWithinAt,
    fun τ hτ => ?_⟩
  have hw_tgt : joinTimeSpatial4 τ y ∈ cp.target := hseg_tgt τ hτ
  have hq_src : γ_v τ ∈ cp.source := cp.map_target hw_tgt
  have hι_eq : ι (γ_v τ) = F.B.c.symm (joinTimeSpatial4 τ y) :=
    F.ι_verticalPoint hc0 s₀ hy (hseg_ioo τ hτ)
  have hBc_ι : F.B.c (ι (γ_v τ)) = joinTimeSpatial4 τ y := by
    rw [hι_eq, F.B.c.right_inv hw_tgt.1]
  change T.FutureTimelikeAt (γ_v τ) (curveVelocity (I := I₄) γ_v τ)
  rw [hvel_eq τ hτ]
  have hmf_field : mfderiv I₄ I₄ ι (γ_v τ) (AtlasChart.field cp (basisVec4 0) (γ_v τ)) =
      AtlasChart.field F.B.c (basisVec4 0) (ι (γ_v τ)) := by
    have h1 := TruthMines.StrongCosmicCensorship.mfderiv_ι_field_pullbackChart4
      (toSCProperC0_dich hc0) F.B.c F.B.hc_atlas (m.map s₀) hq_src (basisVec4 0)
    exact h1
  constructor
  · rw [← hc0.isometry (γ_v τ), hmf_field, hι_eq]
    have hy_cb : y ∈ Metric.closedBall (0 : Vec3) F.B.r := Metric.ball_subset_closedBall hy
    have hf_hi : F.B.f y ≤ F.B.ε₀ / 2 := (F.B.hf_bounds y hy_cb).2
    have hτ_ioo := hseg_ioo τ hτ
    have hτ_Icc : τ ∈ Set.Icc (-F.B.ε₀) F.B.ε₀ :=
      ⟨hτ_ioo.1.le, hτ_ioo.2.le.trans (by linarith [F.B.hε₀_pos])⟩
    exact F.B.hdt_timelike τ hτ_Icc y hy_cb
  · rw [← hc0.isometry (γ_v τ), hmf_field]
    have hι_csrc : ι (γ_v τ) ∈ F.B.c.source := hq_src
    have hsp_eq : spatialProj4 (F.B.c (ι (γ_v τ))) = y := by
      rw [hBc_ι, spatialProj4_joinTimeSpatial4]
    have ht0_eq : F.B.c (ι (γ_v τ)) 0 = τ := by
      rw [hBc_ι, joinTimeSpatial4_zero]
    have hτ_ioo := hseg_ioo τ hτ
    exact F.B.hdt_future (γ_v τ) hι_csrc (by rwa [hsp_eq])
      (by rw [ht0_eq]; exact hτ_ioo.1) (by rw [ht0_eq, hsp_eq]; exact hτ_ioo.2)

def translateChart4_dich (w₀ : Vec4) : OpenPartialHomeomorph Vec4 Vec4 where
  toFun z := z - w₀
  invFun y := y + w₀
  source := Set.univ
  target := Set.univ
  map_source' _ _ := trivial
  map_target' _ _ := trivial
  left_inv' z _ := by simp
  right_inv' y _ := by simp
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := (continuous_id.sub continuous_const).continuousOn
  continuousOn_invFun := (continuous_id.add continuous_const).continuousOn

lemma joinTimeSpatial4_add_dich (t₁ t₂ : ℝ) (x₁ x₂ : Vec3) :
    joinTimeSpatial4 t₁ x₁ + joinTimeSpatial4 t₂ x₂ = joinTimeSpatial4 (t₁ + t₂) (x₁ + x₂) := by
  ext a
  refine Fin.cases ?_ (fun i => ?_) a <;> simp [joinTimeSpatial4]

lemma joinTimeSpatial4_eta4_dich (w : Vec4) :
    joinTimeSpatial4 (w 0) (spatialProj4 w) = w := by
  ext a
  refine Fin.cases ?_ (fun i => ?_) a
  · rfl
  · fin_cases i <;> rfl

/-- Recenter a `FutureSliceExitBox4` at an interior spatial point `x_c ∈ B(0, F.B.r)` onto a
sub-ball of radius `≤ ρ_c`, preserving `FutureSliceExitBox4` and mapping every under-graph point
`(t', y')` of the recentered box into the under-graph of `F` over `Metric.ball x_c ρ_c`. -/
def FutureSliceExitBox4.recenter
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g} {m : SpacelikeMarking g Vec3 S}
    {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (F : FutureSliceExitBox4 g T m g_ext ι)
    (x_c : Vec3) {ρ_c : ℝ} (hρ_pos : 0 < ρ_c)
    (hsub_ball : Metric.closedBall x_c ρ_c ⊆ Metric.ball (0 : Vec3) F.B.r) :
    { F_sub : FutureSliceExitBox4 g T m g_ext ι //
        (∀ y' ∈ Metric.ball (0 : Vec3) F_sub.B.r,
          y' + x_c ∈ Metric.ball x_c ρ_c ∧
          ∀ t' ∈ Set.Ioo (-F_sub.B.ε₀) (F_sub.B.f y'),
            t' + F.B.f x_c ∈ Set.Ioo (-F.B.ε₀) (F.B.f (y' + x_c)) ∧
            F_sub.B.c.symm (joinTimeSpatial4 t' y') =
              F.B.c.symm (joinTimeSpatial4 (t' + F.B.f x_c) (y' + x_c))) } := by
  let w_center : Vec4 := joinTimeSpatial4 (F.B.f x_c) x_c
  let aff := translateChart4_dich w_center
  let c_new : OpenPartialHomeomorph M_ext Vec4 := F.B.c.trans aff
  have hc_new_atlas : c_new ∈ IsManifold.maximalAtlas I₄ ∞ M_ext := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · intro q hq
      have h1 : ContMDiffAt I₄ I₄ ∞ F.B.c q :=
        contMDiffAt_of_mem_maximalAtlas F.B.hc_atlas hq.1
      have h2 : ContDiff ℝ ∞ (fun z : Vec4 => z - w_center) :=
        contDiff_id.sub contDiff_const
      exact (h2.contMDiff.contMDiffAt.comp q h1).contMDiffWithinAt
    · intro y hy
      have h2 : ContDiff ℝ ∞ (fun z : Vec4 => z + w_center) :=
        contDiff_id.add contDiff_const
      have h1 : ContMDiffAt I₄ I₄ ∞ F.B.c.symm (aff.symm y) :=
        contMDiffAt_symm_of_mem_maximalAtlas F.B.hc_atlas hy.2
      exact (h1.comp y h2.contMDiff.contMDiffAt).contMDiffWithinAt
  have hfield_eq : ∀ {q : M_ext}, q ∈ F.B.c.source → ∀ u : Vec4,
      AtlasChart.field c_new u q = AtlasChart.field F.B.c u q := by
    intro q hq u
    have hq_new : q ∈ c_new.source := ⟨hq, trivial⟩
    have haff_fd : HasFDerivAt (aff : Vec4 → Vec4)
        (ContinuousLinearMap.id ℝ Vec4) (F.B.c q) := by
      simpa [aff, translateChart4_dich] using (hasFDerivAt_id (F.B.c q)).sub_const w_center
    have haff_mf : mfderiv I₄ I₄ aff (F.B.c q) = ContinuousLinearMap.id ℝ Vec4 :=
      haff_fd.hasMFDerivAt.mfderiv
    have hmf_apply : ∀ v : TangentSpace I₄ q,
        (mfderiv I₄ I₄ c_new q v : Vec4) = (mfderiv I₄ I₄ F.B.c q v : Vec4) := by
      intro v
      have hcomp := mfderiv_comp q haff_fd.hasMFDerivAt.mdifferentiableAt
        ((contMDiffAt_of_mem_maximalAtlas F.B.hc_atlas hq).mdifferentiableAt (by simp))
      have hv := DFunLike.congr_fun hcomp v
      change (mfderiv I₄ I₄ (aff ∘ F.B.c) q v : Vec4) =
        (mfderiv I₄ I₄ aff (F.B.c q)) (mfderiv I₄ I₄ F.B.c q v) at hv
      rw [haff_mf] at hv
      exact hv
    obtain ⟨Jc, hJc⟩ := AtlasConnection.mvfderiv_chart_isInvertible c_new hc_new_atlas hq_new
    apply Jc.injective
    change Jc.toContinuousLinearMap (AtlasChart.field c_new u q) =
      Jc.toContinuousLinearMap (AtlasChart.field F.B.c u q)
    rw [hJc]
    have hp1 : (mfderiv I₄ I₄ c_new q (AtlasChart.field c_new u q) : Vec4) = u :=
      AtlasChart.push_field c_new hc_new_atlas u hq_new
    have hp2 : (mfderiv I₄ I₄ F.B.c q (AtlasChart.field F.B.c u q) : Vec4) = u :=
      AtlasChart.push_field F.B.c F.B.hc_atlas u hq
    have heq_vec : (mfderiv I₄ I₄ c_new q (AtlasChart.field c_new u q) : Vec4) =
        (mfderiv I₄ I₄ c_new q (AtlasChart.field F.B.c u q) : Vec4) := by
      rw [hp1, hmf_apply (AtlasChart.field F.B.c u q), hp2]
    unfold mvfderiv
    simp only [ContinuousLinearMap.comp_apply]
    exact heq_vec
  have hxc_cb : x_c ∈ Metric.closedBall (0 : Vec3) F.B.r :=
    Metric.ball_subset_closedBall (hsub_ball (Metric.mem_closedBall_self hρ_pos.le))
  have hfxc_bounds := F.B.hf_bounds x_c hxc_cb
  let ε₁ : ℝ := F.B.ε₀ / 4
  have hε₁_pos : 0 < ε₁ := by dsimp [ε₁]; linarith [F.B.hε₀_pos]
  let L_den : ℝ := 2 * ((F.B.L_lip : ℝ) + 1)
  have hL_den_pos : 0 < L_den := by
    dsimp [L_den]
    have hnn : (0 : ℝ) ≤ (F.B.L_lip : ℝ) := NNReal.coe_nonneg F.B.L_lip
    linarith
  let r₁ : ℝ := min ρ_c (ε₁ / L_den)
  have hr₁_pos : 0 < r₁ := lt_min hρ_pos (div_pos hε₁_pos hL_den_pos)
  have hr₁_le_ρ : r₁ ≤ ρ_c := min_le_left _ _
  have hr₁_le_lip : r₁ ≤ ε₁ / L_den := min_le_right _ _
  let f_new : Vec3 → ℝ := fun y' => F.B.f (y' + x_c) - F.B.f x_c
  have hf_new_zero : f_new 0 = 0 := by simp [f_new]
  have hf_new_lip : LipschitzWith F.B.L_lip f_new := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ => ?_
    have h1 : dist (f_new y₁) (f_new y₂) = dist (F.B.f (y₁ + x_c)) (F.B.f (y₂ + x_c)) := by
      simp only [f_new, Real.dist_eq]; ring_nf
    have h2 : dist (y₁ + x_c) (y₂ + x_c) = dist y₁ y₂ := by
      simp only [dist_eq_norm, add_sub_add_right_eq_sub]
    rw [h1, ← h2]
    exact F.B.hf_lip.dist_le_mul (y₁ + x_c) (y₂ + x_c)
  have hf_new_abs : ∀ y' ∈ Metric.closedBall (0 : Vec3) r₁, |f_new y'| ≤ ε₁ / 2 := by
    intro y' hy'
    have hy_norm : ‖y'‖ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy'
    have hlip : dist (f_new y') (f_new 0) ≤ (F.B.L_lip : ℝ) * dist y' 0 :=
      hf_new_lip.dist_le_mul y' 0
    rw [hf_new_zero, Real.dist_eq, sub_zero, dist_zero_right] at hlip
    have hL_nn : (0 : ℝ) ≤ (F.B.L_lip : ℝ) := NNReal.coe_nonneg F.B.L_lip
    have h1 : (F.B.L_lip : ℝ) * ‖y'‖ ≤ ((F.B.L_lip : ℝ) + 1) * r₁ := by
      nlinarith [hy_norm, hL_nn, hr₁_pos]
    have h2 : ((F.B.L_lip : ℝ) + 1) * r₁ ≤ ε₁ / 2 := by
      have hm := mul_le_mul_of_nonneg_left hr₁_le_lip (by linarith : (0 : ℝ) ≤ (F.B.L_lip : ℝ) + 1)
      have heq : ((F.B.L_lip : ℝ) + 1) * (ε₁ / L_den) = ε₁ / 2 := by
        dsimp [L_den]
        field_simp [show ((F.B.L_lip : ℝ) + 1) ≠ 0 by linarith]
      linarith [hm, heq]
    exact hlip.trans (h1.trans h2)
  have hy_in_ball : ∀ y' ∈ Metric.closedBall (0 : Vec3) r₁,
      y' + x_c ∈ Metric.ball (0 : Vec3) F.B.r := by
    intro y' hy'
    apply hsub_ball
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right]
    have hy_norm : ‖y'‖ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy'
    exact hy_norm.trans hr₁_le_ρ
  have ht_shift_Icc : ∀ t' ∈ Set.Icc (-ε₁) ε₁,
      t' + F.B.f x_c ∈ Set.Icc (-F.B.ε₀) F.B.ε₀ := by
    intro t' ht'
    dsimp [ε₁] at ht'
    exact ⟨by linarith [ht'.1, hfxc_bounds.1, F.B.hε₀_pos],
      by linarith [ht'.2, hfxc_bounds.2, F.B.hε₀_pos]⟩
  have ht_shift_Ioo : ∀ {y' : Vec3} {t' : ℝ},
      t' ∈ Set.Ioo (-ε₁) (f_new y') →
      t' + F.B.f x_c ∈ Set.Ioo (-F.B.ε₀) (F.B.f (y' + x_c)) := by
    intro y' t' ht'
    dsimp [ε₁, f_new] at ht'
    exact ⟨by linarith [ht'.1, hfxc_bounds.1, F.B.hε₀_pos], by linarith [ht'.2]⟩
  have hsymm_eq : ∀ t' : ℝ, ∀ y' : Vec3,
      c_new.symm (joinTimeSpatial4 t' y') =
        F.B.c.symm (joinTimeSpatial4 (t' + F.B.f x_c) (y' + x_c)) := by
    intro t' y'
    change F.B.c.symm (joinTimeSpatial4 t' y' + w_center) = _
    rw [joinTimeSpatial4_add_dich]
  let B_new : UnderGraphBoundaryChart4 g T g_ext ι :=
    { c := c_new
      hc_atlas := hc_new_atlas
      ε₀ := ε₁
      r := r₁
      L_lip := F.B.L_lip
      f := f_new
      hε₀_pos := hε₁_pos
      hr_pos := hr₁_pos
      hf_lip := hf_new_lip
      hbox_target := fun t' ht' y' hy' => by
        refine ⟨trivial, ?_⟩
        change joinTimeSpatial4 t' y' + w_center ∈ F.B.c.target
        rw [joinTimeSpatial4_add_dich]
        exact F.B.hbox_target _ (ht_shift_Icc t' ht') _
          (Metric.ball_subset_closedBall (hy_in_ball y' hy'))
      hf_bounds := fun y' hy' => by
        have habs := abs_le.mp (hf_new_abs y' hy')
        exact ⟨by linarith [habs.1], habs.2⟩
      hunder_range := fun y' hy' t' ht' => by
        rw [hsymm_eq]
        exact F.B.hunder_range _ (hy_in_ball y' (Metric.ball_subset_closedBall hy')) _
          (ht_shift_Ioo ht')
      hgraph_exit := fun y' hy' => by
        rw [hsymm_eq]
        have hsum_f : f_new y' + F.B.f x_c = F.B.f (y' + x_c) := by dsimp [f_new]; ring
        rw [hsum_f]
        exact F.B.hgraph_exit _ (hy_in_ball y' (Metric.ball_subset_closedBall hy'))
      hdt_timelike := fun t' ht' y' hy' => by
        have hw_tgt : joinTimeSpatial4 (t' + F.B.f x_c) (y' + x_c) ∈ F.B.c.target :=
          F.B.hbox_target _ (ht_shift_Icc t' ht') _
            (Metric.ball_subset_closedBall (hy_in_ball y' hy'))
        have hq_src : F.B.c.symm (joinTimeSpatial4 (t' + F.B.f x_c) (y' + x_c)) ∈ F.B.c.source :=
          F.B.c.map_target hw_tgt
        have hcm_eq : cMetricInChart4 g_ext c_new (joinTimeSpatial4 t' y') 0 0 =
            cMetricInChart4 g_ext F.B.c (joinTimeSpatial4 (t' + F.B.f x_c) (y' + x_c)) 0 0 := by
          dsimp [cMetricInChart4]
          rw [hsymm_eq, hfield_eq hq_src (basisVec4 0)]
        rw [hcm_eq]
        exact F.B.hdt_timelike _ (ht_shift_Icc t' ht') _
          (Metric.ball_subset_closedBall (hy_in_ball y' hy'))
      hdt_future := fun p hp_src hsp ht_lo ht_hi => by
        have hp_Fc : ι p ∈ F.B.c.source := hp_src.1
        rw [hfield_eq hp_Fc (basisVec4 0)]
        let y' := spatialProj4 (c_new (ι p))
        let t' := c_new (ι p) 0
        have hcnew_eta : c_new (ι p) = joinTimeSpatial4 t' y' :=
          (joinTimeSpatial4_eta4_dich (c_new (ι p))).symm
        have hFc_eq : F.B.c (ι p) = joinTimeSpatial4 (t' + F.B.f x_c) (y' + x_c) := by
          have h1 : c_new (ι p) = F.B.c (ι p) - w_center := rfl
          have h2 : F.B.c (ι p) = c_new (ι p) + w_center := by rw [h1, sub_add_cancel]
          rw [h2, hcnew_eta, joinTimeSpatial4_add_dich]
        have hy_b : y' + x_c ∈ Metric.ball (0 : Vec3) F.B.r :=
          hy_in_ball y' (Metric.ball_subset_closedBall hsp)
        have ht_b : t' + F.B.f x_c ∈ Set.Ioo (-F.B.ε₀) (F.B.f (y' + x_c)) :=
          ht_shift_Ioo ⟨ht_lo, ht_hi⟩
        have hsp_Fc : spatialProj4 (F.B.c (ι p)) = y' + x_c := by
          rw [hFc_eq, spatialProj4_joinTimeSpatial4]
        have ht0_Fc : F.B.c (ι p) 0 = t' + F.B.f x_c := by
          rw [hFc_eq, joinTimeSpatial4_zero]
        exact F.B.hdt_future p hp_Fc (by rwa [hsp_Fc])
          (by rw [ht0_Fc]; exact ht_b.1) (by rw [ht0_Fc, hsp_Fc]; exact ht_b.2) }
  let F_sub : FutureSliceExitBox4 g T m g_ext ι :=
    { B := B_new
      hunder_future := fun y' hy' t' ht' => by
        change c_new.symm (joinTimeSpatial4 t' y') ∈ _
        rw [hsymm_eq]
        exact F.hunder_future _ (hy_in_ball y' (Metric.ball_subset_closedBall hy')) _
          (ht_shift_Ioo ht') }
  refine ⟨F_sub, fun y' hy' => ⟨?_, fun t' ht' => ⟨ht_shift_Ioo ht', hsymm_eq t' y'⟩⟩⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
  have hy_lt : ‖y'‖ < r₁ := by simpa [Metric.mem_ball, dist_zero_right] using hy'
  exact lt_of_lt_of_le hy_lt hr₁_le_ρ


/-! ### 4. The Initial-Past Dichotomy Theorem (Sector I vs. Sector II) -/

/-- A future exit box (`FutureSliceExitBox4`) whose entire open under-graph region has initial
causal past contained in a single compact subset `K ⊆ S`. -/
structure CompactInitialPastBox4
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} (T : TimeOrientation g) (m : SpacelikeMarking g Vec3 S)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext) (K : Set S) where
  box : FutureSliceExitBox4 g T m g_ext ι
  isCompact_bound : IsCompact K
  past_subset : ∀ (q : M),
    (∃ y ∈ Metric.ball (0 : Vec3) box.B.r, ∃ t ∈ Set.Ioo (-box.B.ε₀) (box.B.f y),
      ι q = box.B.c.symm (joinTimeSpatial4 t y)) →
    initialPast3 T m q ⊆ K

/-- Subset of spatial parameters `y ∈ closedBall 0 r₁` whose entire vertical under-graph ray
`t ∈ (-ε₀, f(y))` has initial causal past contained in `L ⊆ S`. -/
def boundedPastLabels3
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g} {m : SpacelikeMarking g Vec3 S}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (F : FutureSliceExitBox4 g T m g_ext ι)
    (hc0 : IsProperC0Extension4 g g_ext ι) (s₀ : S) (r₁ : ℝ) (L : Set S) : Set Vec3 :=
  {y : Vec3 | y ∈ Metric.closedBall (0 : Vec3) r₁ ∧
    ∀ t ∈ Set.Ioo (-F.B.ε₀) (F.B.f y),
      initialPast3 T m (F.verticalPoint hc0 s₀ y t) ⊆ L}

/-- **Closedness of `boundedPastLabels3`**:
for any `r₁ < F.B.r` and any subset `L ⊆ S`, `boundedPastLabels3 F hc0 s₀ r₁ L` is closed in
`Vec3` (using strict chronological monotonicity along vertical rays, openness of
`I⁺_T({m.map s})`, and continuity of `F.B.f`). -/
theorem isClosed_boundedPastLabels3
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g} {m : SpacelikeMarking g Vec3 S}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (F : FutureSliceExitBox4 g T m g_ext ι)
    (hc0 : IsProperC0Extension4 g g_ext ι) (s₀ : S)
    {r₁ : ℝ} (hr₁_lt : r₁ < F.B.r) (L : Set S) :
    IsClosed (boundedPastLabels3 F hc0 s₀ r₁ L) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro y₀ hy₀_not
  by_cases hy₀_cb : y₀ ∈ Metric.closedBall (0 : Vec3) r₁
  · have hy₀_ball : y₀ ∈ Metric.ball (0 : Vec3) F.B.r :=
      Metric.closedBall_subset_ball hr₁_lt hy₀_cb
    have hex_fail : ∃ t₀ ∈ Set.Ioo (-F.B.ε₀) (F.B.f y₀),
        ¬ (initialPast3 T m (F.verticalPoint hc0 s₀ y₀ t₀) ⊆ L) := by
      by_contra! hall
      exact hy₀_not ⟨hy₀_cb, hall⟩
    obtain ⟨t₀, ht₀, hnot_sub⟩ := hex_fail
    obtain ⟨s_bad, hs_past, hs_notL⟩ := Set.not_subset.mp hnot_sub
    let t₁ : ℝ := (t₀ + F.B.f y₀) / 2
    have ht₀₁ : t₀ < t₁ := by dsimp [t₁]; linarith [ht₀.2]
    have ht₁_hi : t₁ < F.B.f y₀ := by dsimp [t₁]; linarith [ht₀.2]
    have ht₁_ioo : t₁ ∈ Set.Ioo (-F.B.ε₀) (F.B.f y₀) :=
      ⟨lt_trans ht₀.1 ht₀₁, ht₁_hi⟩
    have hchr₀₁ : T.Chronological (F.verticalPoint hc0 s₀ y₀ t₀)
        (F.verticalPoint hc0 s₀ y₀ t₁) :=
      F.verticalPoint_chronological hc0 s₀ hy₀_ball ht₀.1 ht₀₁ ht₁_hi
    have hs_chr1 : F.verticalPoint hc0 s₀ y₀ t₁ ∈ T.chronologicalFuture {m.map s_bad} :=
      ⟨m.map s_bad, rfl, hs_past.trans_chronological hchr₀₁⟩
    have hf_cont : ContinuousAt F.B.f y₀ := F.B.hf_lip.continuous.continuousAt
    have hv_cont : ContinuousAt (fun y : Vec3 => F.verticalPoint hc0 s₀ y t₁) y₀ :=
      F.continuousAt_verticalPoint_spatial hc0 s₀ hy₀_ball ht₁_ioo
    have hev_f : ∀ᶠ y in 𝓝 y₀, t₁ < F.B.f y :=
      hf_cont.eventually (lt_mem_nhds ht₁_hi)
    have hev_v : ∀ᶠ y in 𝓝 y₀,
        F.verticalPoint hc0 s₀ y t₁ ∈ T.chronologicalFuture {m.map s_bad} :=
      hv_cont.eventually ((T.isOpen_chronologicalFuture {m.map s_bad}).mem_nhds hs_chr1)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp (hev_f.and hev_v)
    refine ⟨δ, hδ_pos, fun y hy_δ hy_mem => ?_⟩
    obtain ⟨ht₁_fy, hv_chr⟩ := hball hy_δ
    have ht₁_y : t₁ ∈ Set.Ioo (-F.B.ε₀) (F.B.f y) := ⟨lt_trans ht₀.1 ht₀₁, ht₁_fy⟩
    have hs_in_y : s_bad ∈ initialPast3 T m (F.verticalPoint hc0 s₀ y t₁) := by
      rcases hv_chr with ⟨_, rfl, hchr⟩
      exact hchr.causal
    exact hs_notL (hy_mem.2 t₁ ht₁_y hs_in_y)
  · obtain ⟨δ, hδ_pos, hball⟩ :=
      Metric.isOpen_iff.mp Metric.isClosed_closedBall.isOpen_compl y₀ hy₀_cb
    exact ⟨δ, hδ_pos, fun y hy_δ hy_mem => hball hy_δ hy_mem.1⟩

/-- **The Initial-Past Dichotomy Theorem (`initialPast_dichotomy_of_properC0Extension4`)**:
For every 4D globally hyperbolic spacetime `(M, g, T)` with achronal Cauchy marking
`m : SpacelikeMarking g Vec3 S` (`[Nonempty S]`), every proper `C⁰` Lorentzian extension
`(M_ext, g_ext, ι)` with `(futureBoundary4 g T g_ext ι).Nonempty`, and every sequence of compact
sets `K : ℕ → Set S` (`∀ n, IsCompact (K n)`), **either**:
- **(Sector I — Compact-Initial-Past Sub-Box):** for some `n : ℕ`, there exists a recentered exit
  box `CompactInitialPastBox4 T m g_ext ι (K n)` whose entire open under-graph region lies to the
  future of `Set.range m.map` and has initial causal past bounded in `K n`; **or**
- **(Sector II — Dense-`G_δ` Unbounded-Initial-Past Exit Rays):** there exist an exit box
  `F : FutureSliceExitBox4 g T m g_ext ι`, a positive radius `0 < r₁ < F.B.r`, and a subset
  `G_rays ⊆ Metric.ball (0 : Vec3) r₁` such that `IsGδ G_rays`,
  `Metric.ball (0 : Vec3) r₁ ⊆ closure G_rays`, and along every vertical exit line `y ∈ G_rays`
  and every `n : ℕ` there exists `t ∈ (-F.B.ε₀, F.B.f y)` whose pullback event in `M` has initial
  causal past escaping `K n`. -/
theorem initialPast_dichotomy_of_properC0Extension4
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S] [Nonempty S]
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g} {m : SpacelikeMarking g Vec3 S}
    (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q))
    (hachr : CauchySplitting.Achronal T (Set.range m.map))
    (hcauchy : T.IsCauchyOn (Set.range m.map) Set.univ)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (hbdy : (futureBoundary4 g T g_ext ι).Nonempty)
    (K : ℕ → Set S) (hK : ∀ n : ℕ, IsCompact (K n)) :
    (∃ n : ℕ, Nonempty (CompactInitialPastBox4 T m g_ext ι (K n))) ∨
    (∃ (F : FutureSliceExitBox4 g T m g_ext ι) (s₀ : S) (r₁ : ℝ),
      0 < r₁ ∧ r₁ < F.B.r ∧
      ∃ G_rays : Set Vec3,
        G_rays ⊆ Metric.ball (0 : Vec3) r₁ ∧
        IsGδ G_rays ∧
        Metric.ball (0 : Vec3) r₁ ⊆ closure G_rays ∧
        ∀ y ∈ G_rays, ∀ n : ℕ,
          ∃ t ∈ Set.Ioo (-F.B.ε₀) (F.B.f y),
            ¬ (initialPast3 T m (F.verticalPoint hc0 s₀ y t) ⊆ K n)) := by
  classical
  let s₀ : S := Classical.choice ‹Nonempty S›
  obtain ⟨F⟩ := exists_futureSliceExitBox4_of_properC0 strong compact hachr hcauchy hc0 hbdy
  let r₁ : ℝ := F.B.r / 2
  have hr₁_pos : 0 < r₁ := half_pos F.B.hr_pos
  have hr₁_lt : r₁ < F.B.r := half_lt_self F.B.hr_pos
  let E_set : ℕ → Set Vec3 := fun n => boundedPastLabels3 F hc0 s₀ r₁ (K n)
  have hE_closed : ∀ n : ℕ, IsClosed (E_set n) :=
    fun n => isClosed_boundedPastLabels3 F hc0 s₀ hr₁_lt (K n)
  by_cases hex_int : ∃ n : ℕ, (interior (E_set n) ∩ Metric.ball (0 : Vec3) r₁).Nonempty
  · left
    obtain ⟨n, x_c, hx_int, hx_ball1⟩ := hex_int
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x_c hx_int
    have hxc_norm : ‖x_c‖ < r₁ := by simpa [Metric.mem_ball, dist_zero_right] using hx_ball1
    let ρ_c : ℝ := min (δ / 2) ((F.B.r - r₁) / 2)
    have hρ_pos : 0 < ρ_c := lt_min (half_pos hδ_pos) (by linarith [hr₁_lt])
    have hρ_le_δ : ρ_c < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    have hcb_sub_F : Metric.closedBall x_c ρ_c ⊆ Metric.ball (0 : Vec3) F.B.r := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : ‖z‖ ≤ ‖x_c‖ + ‖z - x_c‖ := norm_le_insert' z x_c
      have hρ2 : ρ_c ≤ (F.B.r - r₁) / 2 := min_le_right _ _
      linarith
    obtain ⟨F_sub, hF_sub⟩ := F.recenter x_c hρ_pos hcb_sub_F
    refine ⟨n, ⟨{
      box := F_sub
      isCompact_bound := hK n
      past_subset := fun q ⟨y', hy', t', ht', hq_eq⟩ => by
        obtain ⟨hy'_xc, hshift⟩ := hF_sub y' hy'
        obtain ⟨ht_shift, hsymm_shift⟩ := hshift t' ht'
        have hy_E : y' + x_c ∈ E_set n :=
          interior_subset (hδ_sub (Metric.ball_subset_ball hρ_le_δ.le hy'_xc))
        have hy_Fball : y' + x_c ∈ Metric.ball (0 : Vec3) F.B.r :=
          hcb_sub_F (Metric.ball_subset_closedBall hy'_xc)
        have hq_vert : q = F.verticalPoint hc0 s₀ (y' + x_c) (t' + F.B.f x_c) := by
          apply hc0.injective
          rw [hq_eq, hsymm_shift, ← F.ι_verticalPoint hc0 s₀ hy_Fball ht_shift]
        rw [hq_vert]
        exact hy_E.2 (t' + F.B.f x_c) ht_shift
    }⟩⟩
  · right
    push Not at hex_int
    let U_open : ℕ → Set Vec3 := fun n => Metric.ball (0 : Vec3) r₁ \ E_set n
    have hU_isOpen : ∀ n : ℕ, IsOpen (U_open n) :=
      fun n => Metric.isOpen_ball.sdiff (hE_closed n)
    let B_sub := Metric.ball (0 : Vec3) r₁
    let U_rel : ℕ → Set B_sub := fun n => Subtype.val ⁻¹' U_open n
    have hU_rel_open : ∀ n : ℕ, IsOpen (U_rel n) :=
      fun n => (hU_isOpen n).preimage continuous_subtype_val
    have hU_rel_dense : ∀ n : ℕ, Dense (U_rel n) := by
      intro n
      rw [dense_iff_inter_open]
      intro W hW_open hW_ne
      obtain ⟨⟨w₀, hw₀_B⟩, hw₀_W⟩ := hW_ne
      obtain ⟨V_amb, hV_open, hW_eq⟩ := isOpen_induced_iff.mp hW_open
      have hw₀_VB : w₀ ∈ V_amb ∩ B_sub := by
        have hm : (⟨w₀, hw₀_B⟩ : B_sub) ∈ Subtype.val ⁻¹' V_amb := by rwa [hW_eq]
        exact ⟨hm, hw₀_B⟩
      have hVB_open : IsOpen (V_amb ∩ B_sub) := hV_open.inter Metric.isOpen_ball
      have hnot_sub : ¬ (V_amb ∩ B_sub ⊆ E_set n) := by
        intro hsub
        have hw₀_int : w₀ ∈ interior (E_set n) :=
          mem_interior.mpr ⟨V_amb ∩ B_sub, hsub, hVB_open, hw₀_VB⟩
        exact (Set.eq_empty_iff_forall_notMem.mp (hex_int n)) w₀ ⟨hw₀_int, hw₀_B⟩
      obtain ⟨z, ⟨hz_V, hz_B⟩, hz_notE⟩ := Set.not_subset.mp hnot_sub
      refine ⟨⟨z, hz_B⟩, ?_, ⟨hz_B, hz_notE⟩⟩
      rw [← hW_eq]
      exact hz_V
    let : BaireSpace B_sub := Metric.isOpen_ball.baireSpace
    have hdense_iInter : Dense (⋂ n : ℕ, U_rel n) :=
      dense_iInter_of_isOpen_nat hU_rel_open hU_rel_dense
    let G_rays : Set Vec3 := ⋂ n : ℕ, U_open n
    have hG_sub : G_rays ⊆ B_sub := by
      intro y hy
      exact (mem_iInter.mp hy 0).1
    have hG_gdelta : IsGδ G_rays :=
      IsGδ.iInter_of_isOpen hU_isOpen
    have hB_cl : B_sub ⊆ closure G_rays := by
      intro y hy
      rw [mem_closure_iff]
      intro W hW_open hy_W
      obtain ⟨⟨z, hz_B⟩, hz_W, hz_inter⟩ :=
        dense_iff_inter_open.mp hdense_iInter (Subtype.val ⁻¹' W)
          (hW_open.preimage continuous_subtype_val) ⟨⟨y, hy⟩, hy_W⟩
      refine ⟨z, hz_W, mem_iInter.mpr fun n => ?_⟩
      exact mem_iInter.mp hz_inter n
    refine ⟨F, s₀, r₁, hr₁_pos, hr₁_lt, G_rays, hG_sub, hG_gdelta, hB_cl, ?_⟩
    intro y hy n
    have hy_notE : y ∉ E_set n := (mem_iInter.mp hy n).2
    have hy_cb : y ∈ Metric.closedBall (0 : Vec3) r₁ :=
      Metric.ball_subset_closedBall (hG_sub hy)
    by_contra! hall
    exact hy_notE ⟨hy_cb, hall⟩

/-- **Asymptotically Flat Initial-Past Dichotomy
(`initialPast_dichotomy_af_of_isFutureC0W12LocExtendible4`)**:
For every smooth asymptotically flat 3-manifold `(S, E)`, every vacuum initial data set
`D : VacuumInitialData Vec3 S`, every globally hyperbolic vacuum development `(M, g, T, m)` of `D`,
and every proper `C⁰ ∩ W^{1,2}_loc` future extension `(M_ext, g_ext, ι)` with
`(futureBoundary4 g T g_ext ι).Nonempty`, **either**:
- **(Sector I — Compact-Initial-Past Sub-Box):** for some `n : ℕ`, there exists a
  `CompactInitialPastBox4 T m g_ext ι (afCompactExhaustion3 E n)`; **or**
- **(Sector II — Dense-`G_δ` Asymptotically Flat End-Escaping Exit Rays):** there exist a
  `FutureSliceExitBox4 g T m g_ext ι`, a positive radius `0 < r₁ < F.B.r`, and a dense-`G_δ` subset
  `G_rays ⊆ Metric.ball (0 : Vec3) r₁` such that along every vertical exit line `y ∈ G_rays` and
  for every `n : ℕ`, some event `F.verticalPoint hproper.toProperC0 s₀ y t` (`t ∈ (-F.B.ε₀, F.B.f y)`)
  has an initial causal past point `s_n ∈ S` lying in one of the asymptotically flat ends
  `a : Fin E.numEnds` at Euclidean coordinate radius `‖E.endChart a s_n‖ > E.R₀ + 2 + n`. -/
theorem initialPast_dichotomy_af_of_isFutureC0W12LocExtendible4
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S)
    {D : VacuumInitialData Vec3 S}
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g} {m : SpacelikeMarking g Vec3 S}
    (hdev : IsGloballyHyperbolicVacuumDevelopment4 D g T m)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext] [SecondCountableTopology M_ext]
    [ConnectedSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hproper : IsProperC0W12LocExtension4 g g_ext ι)
    (hbdy : (futureBoundary4 g T g_ext ι).Nonempty) :
    (∃ n : ℕ, Nonempty (CompactInitialPastBox4 T m g_ext ι (afCompactExhaustion3 E n))) ∨
    (∃ (F : FutureSliceExitBox4 g T m g_ext ι) (s₀ : S) (r₁ : ℝ),
      0 < r₁ ∧ r₁ < F.B.r ∧
      ∃ G_rays : Set Vec3,
        G_rays ⊆ Metric.ball (0 : Vec3) r₁ ∧
        IsGδ G_rays ∧
        Metric.ball (0 : Vec3) r₁ ⊆ closure G_rays ∧
        ∀ y ∈ G_rays, ∀ n : ℕ,
          ∃ t ∈ Set.Ioo (-F.B.ε₀) (F.B.f y),
            ∃ s_n ∈ initialPast3 T m (F.verticalPoint hproper.toProperC0 s₀ y t),
              ∃ a : Fin E.numEnds, s_n ∈ (E.endChart a).source ∧
                E.R₀ + 2 + (n : ℝ) < ‖E.endChart a s_n‖) := by
  let : Nonempty S := E.nonempty
  rcases initialPast_dichotomy_of_properC0Extension4
      hdev.strongly_causal hdev.compact_diamonds hdev.achronal_slice hdev.cauchy_slice
      hproper.toProperC0 hbdy (afCompactExhaustion3 E) (isCompact_afCompactExhaustion3 E) with
    hsec1 | ⟨F, s₀, r₁, hr₁_pos, hr₁_lt, G_rays, hG_sub, hG_gdelta, hG_cl, hunb⟩
  · exact Or.inl hsec1
  · right
    refine ⟨F, s₀, r₁, hr₁_pos, hr₁_lt, G_rays, hG_sub, hG_gdelta, hG_cl, fun y hy n => ?_⟩
    obtain ⟨t, ht, hnot_sub⟩ := hunb y hy n
    obtain ⟨s_n, hs_past, hs_out⟩ := Set.not_subset.mp hnot_sub
    obtain ⟨a, hs_src, hrad⟩ := endRadius_gt_of_notMem_afCompactExhaustion3 E hs_out
    exact ⟨t, ht, s_n, hs_past, a, hs_src, hrad⟩

end TruthMines.Results.CompactPastVacuumCauchyHorizon
