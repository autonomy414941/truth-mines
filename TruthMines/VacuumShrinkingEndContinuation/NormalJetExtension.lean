module

public import TruthMines.VacuumShrinkingEndContinuation.NormalChartCoverage

/-!
# All-Order `G_U` Curvature Bootstrap and Synchronous Metric Jet Extension at the Tip (Stage IIb, §4)

Implements Sections 4A and 4B of **Proof II** (`Retain smoothness for maximality`):

1. **Section 4A — Continuous Normal Observer `U` Up to the Lateral Boundary and All-Order `G_U`
   Curvature Boundedness**:
   * Extends `(patchPos4 A.Z)⁻¹` continuously from `fullOpenCone4 A.a` to the closed-lateral cone
     `semiClosedCone4 A.a = {q | -A.a < q 0 < 0 ∧ ‖spatialPart4 q‖ ≤ -q 0}` (`patchSemiInv4`),
     yielding the unit normal geodesic vector field `patchNormalVec4` continuous up to the lateral
     boundary and `C^∞` on `fullOpenCone4 A.a` with `|∇U|_{G_U} ≤ (8 * Λ * A.a)⁻¹`.
   * Integrates the ranked `G_U`-Maxwell curvature currents `rankedCurvCurrent4 g4 U j` on
     translated interior cones `‖x‖ ≤ -t - δ` (`δ ↓ 0`), combining `W.lateral_outflow`, two-observer
     flux comparison against `T` (losing `b_U = O((-t)^(-1/10000))` in a single slot independent of
     rank), `two_step_segment_closedBall_avg_le`, and geodesic descent along `U` to prove
     `sup_{q ∈ fullOpenCone4 A.a} |∇^k Rm(q)|_{G_U} < ∞` for every `k : ℕ`.
2. **Section 4B — All-Order Synchronous Metric Partial Derivative Bounds and Continuous Jet
   Extension Up to `s = L(y)` Including the Tip `(s_*, y_*)`**:
   * Differentiates the Jacobi + parallel-frame spatial connection system inductively in `y` and
     `s`, proving uniform bounds on `∂_s^m ∂_y^α (patchSyncMetric3 g4 A.Z p i j)` across
     `patchFullDomain`.
   * Connects every pair of points in a collar neighborhood of the tip `(L y_tip, y_tip)` inside
     `patchFullDomain` via a 3-segment lowered-height path of length `≤ (4 √Λ + 5) ‖p₁ - p₂‖`,
     establishing uniform Lipschitz continuity and unique continuous jet extensions up to `s = L(y)`
     including `(L y_tip, y_tip)`.
-/

@[expose] public section

noncomputable section

open Filter Matrix Set Topology MeasureTheory
open scoped ContDiff ENNReal NNReal Real Topology

namespace TruthMines.VacuumShrinkingEndContinuation

open TruthMines.VacuumTrappedSurfaces

/-! ## Section 4A. Continuous Normal Observer `U` on `semiClosedCone4` and All-Order `G_U` Curvature Bounds -/

/-! ### 4A.1. Semi-Closed Cone Bijection `patchSemiInv4` and Global Unit Geodesic Observer `patchNormalVec4` -/

/-- Closed-lateral cone slice slab `semiClosedCone4 a = {q | -a < q 0 < 0 ∧ ‖spatialPart4 q‖ ≤ -q 0}`. -/
def semiClosedCone4 (a : ℝ) : Set SpacetimePt4 :=
  {q : SpacetimePt4 | -a < q 0 ∧ q 0 < 0 ∧ ‖spatialPart4 q‖ ≤ -q 0}

/-- Synchronous normal domain including the punctured lateral exit graph `(L y, y)` (`y ≠ y_tip`):
`patchSemiDomain = {(s, y) | 0 < s ∧ y ∈ ball 0 a ∧ (s < L y ∨ (s = L y ∧ y ≠ y_tip))}`. -/
def patchSemiDomain (R a : ℝ) (𝒟_open : Set (ℝ × Vec3)) (Z : ℝ × Vec3 → State20)
    (y_tip : Vec3) : Set (ℝ × Vec3) :=
  {p : ℝ × Vec3 | 0 < p.1 ∧ p.2 ∈ Metric.ball (0 : Vec3) a ∧
    (p.1 < patchStopTime R 𝒟_open Z p.2 ∨
      (p.1 = patchStopTime R 𝒟_open Z p.2 ∧ p.2 ≠ y_tip))}

/-- Inverse `(patchPos4 Z)⁻¹ : semiClosedCone4 a → patchSemiDomain` extending `patchGlobalInv4`
continuously up to the lateral boundary `‖spatialPart4 q‖ = -q 0`. -/
def patchSemiInv4 (R a : ℝ) (𝒟_open : Set (ℝ × Vec3)) (Z : ℝ × Vec3 → State20)
    (y_tip : Vec3) : SpacetimePt4 → ℝ × Vec3 :=
  Function.invFunOn (patchPos4 Z) (patchSemiDomain R a 𝒟_open Z y_tip)

/-- Global unit normal geodesic frame `e_b(q) = patchFrame4 Z (patchSemiInv4 ... q) b` on
`semiClosedCone4 a`. -/
def patchNormalFrame4 (R a : ℝ) (𝒟_open : Set (ℝ × Vec3)) (Z : ℝ × Vec3 → State20)
    (y_tip : Vec3) (b : Fin 4) (q : SpacetimePt4) : Fin 4 → ℝ :=
  patchFrame4 Z (patchSemiInv4 R a 𝒟_open Z y_tip q) b

/-- Global unit normal geodesic observer `U(q) = e_0(q)` on `semiClosedCone4 a`. -/
def patchNormalVec4 (R a : ℝ) (𝒟_open : Set (ℝ × Vec3)) (Z : ℝ × Vec3 → State20)
    (y_tip : Vec3) (q : SpacetimePt4) : Fin 4 → ℝ :=
  patchNormalFrame4 R a 𝒟_open Z y_tip 0 q

lemma fullOpenCone4_subset_semiClosedCone4 (a : ℝ) :
    fullOpenCone4 a ⊆ semiClosedCone4 a :=
  fun _ hq => ⟨hq.1, hq.2.1, hq.2.2.le⟩

lemma semiClosedCone4_subset_shrinkingCone4 {a R : ℝ} (ha_le_R : a ≤ R) :
    semiClosedCone4 a ⊆ shrinkingCone4 R :=
  fun _ hq => ⟨by linarith [hq.1, ha_le_R], hq.2.1, hq.2.2⟩

/-- Compactness of `(patchSemiDomain ...) ∩ (patchPos4 A.Z) ⁻¹' K` for every compact
`K ⊆ semiClosedCone4 A.a`. -/
lemma patchPos4_proper_on_semiClosedCone4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4)
    {y_tip : Vec3}
    (htip_tend0 : Filter.Tendsto (fun s => patchPos4 A.Z (s, y_tip))
      (𝓝[<] (patchStopTime R A.𝒟_open A.Z y_tip)) (nhds 0))
    (hoff_tip_lat : ∀ y ∈ Metric.ball (0 : Vec3) A.a, y ≠ y_tip →
      (patchStopTime R A.𝒟_open A.Z y, y) ∈ A.𝒟_open ∧
      patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y) ∈ shrinkingCone4 R ∧
      ‖spatialPart4 (patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y))‖ =
        -(patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y)) 0)
    {K : Set SpacetimePt4} (hK_comp : IsCompact K) (hK_sub : K ⊆ semiClosedCone4 A.a) :
    IsCompact (patchSemiDomain R A.a A.𝒟_open A.Z y_tip ∩ (patchPos4 A.Z) ⁻¹' K) := by
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hC_pos : 0 < A.C_boot := lt_of_lt_of_le zero_lt_one A.hC_boot
  have hZ_adm : ∀ p ∈ A.𝒟_open,
      state20Pos (A.Z p) ∈ windowAdmOpen4 W.toShrinkingVacuumEndWindow4 :=
    fun p hp => (A.hZ_star p hp).2.1
  obtain ⟨hpos_cd, _, _, _, _, _, _, _, hinit0⟩ :=
    patch_smoothness_and_initial dev W.toShrinkingVacuumEndWindow4 A.a
      A.h𝒟_open A.hZ_cd A.hZ_zero hZ_adm
  obtain ⟨hbasic, _, hint_ball, _, _, _⟩ := patchStopTime_props_and_open_domain dev hΛ W A
  let L := patchStopTime R A.𝒟_open A.Z
  let 𝒟_semi := patchSemiDomain R A.a A.𝒟_open A.Z y_tip
  have hsemi_adm : ∀ p ∈ 𝒟_semi, p.1 ∈ patchRayAdmSet R A.𝒟_open A.Z p.2 := by
    rintro ⟨s, y⟩ ⟨hs_pos, hy_ball, hlt | ⟨heq, hne⟩⟩
    · exact (hint_ball y hy_ball).2.1 s ⟨hs_pos.le, hlt⟩
    · dsimp only at hs_pos hy_ball heq hne ⊢
      subst heq
      obtain ⟨hD, hcone, _⟩ := hoff_tip_lat y hy_ball hne
      refine ⟨hs_pos.le, fun τ hτ => ?_⟩
      by_cases hτ_eq : τ = L y
      · subst hτ_eq; exact ⟨hD, hcone⟩
      · exact ((hint_ball y hy_ball).2.1 τ ⟨hτ.1, lt_of_le_of_ne hτ.2 hτ_eq⟩).2 τ ⟨hτ.1, le_rfl⟩
  let S_K := 𝒟_semi ∩ (patchPos4 A.Z) ⁻¹' K
  have hbdd_SK : Bornology.IsBounded S_K := by
    refine Metric.isBounded_iff_subset_closedBall (0 : ℝ × Vec3) |>.mpr
      ⟨max (Λ * A.a) A.a, fun p hp => ?_⟩
    rcases hp with ⟨⟨hs_pos, hy_ball, hlt | ⟨heq, _⟩⟩, _⟩
    · have hy_cb := Metric.ball_subset_closedBall hy_ball
      have hL_le := (hbasic p.2 hy_cb).2.2.2.2
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_of_nonneg hs_pos.le]
      exact max_le (le_trans (le_trans hlt.le hL_le) (le_max_left _ _))
        (le_trans (by simpa [Metric.mem_closedBall] using hy_cb) (le_max_right _ _))
    · have hy_cb := Metric.ball_subset_closedBall hy_ball
      have hL_le := (hbasic p.2 hy_cb).2.2.2.2
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_of_nonneg hs_pos.le]
      exact max_le (le_trans (heq.trans_le hL_le) (le_max_left _ _))
        (le_trans (by simpa [Metric.mem_closedBall] using hy_cb) (le_max_right _ _))
  refine Metric.isCompact_of_isClosed_isBounded ?_ hbdd_SK
  refine isClosed_of_closure_subset fun p_lim hp_lim_cl => ?_
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hp_lim_cl
  have hK_ne : K.Nonempty := ⟨patchPos4 A.Z (u 0), (hu_mem 0).2⟩
  have hc_K : ContinuousOn (fun q : SpacetimePt4 => q 0) K :=
    (coordCLM4 0).continuous.continuousOn
  obtain ⟨q_min, hq_min_K, hq_min_le⟩ := hK_comp.exists_isMinOn hK_ne hc_K
  obtain ⟨q_max, hq_max_K, hq_max_ge⟩ := hK_comp.exists_isMaxOn hK_ne hc_K
  have hq_min_gt : -A.a < q_min 0 := (hK_sub hq_min_K).1
  have hq_max_lt : q_max 0 < 0 := (hK_sub hq_max_K).2.1
  let r : ℝ := min (-q_max 0) (A.a / 2)
  have hr_pos : 0 < r := lt_min (neg_pos.mpr hq_max_lt) (half_pos A.ha_pos)
  have hr_le_a : r ≤ A.a := le_trans (min_le_right _ _) (half_lt_self A.ha_pos).le
  have hu_le_r : ∀ n : ℕ, (patchPos4 A.Z (u n)) 0 ≤ -r := by
    intro n
    have h1 : (patchPos4 A.Z (u n)) 0 ≤ q_max 0 := hq_max_ge (hu_mem n).2
    have h2 : r ≤ -q_max 0 := min_le_left _ _
    linarith only [h1, h2]
  -- Time-growth upper bound `(patchPos4 A.Z p) 0 + A.a ≤ M_r * p.1` on `S_K`.
  let M_r : ℝ := Λ * A.C_boot * (R / r) ^ ((1 : ℝ) / 10000)
  have hMr_pos : 0 < M_r := by
    dsimp only [M_r]
    have := Real.rpow_pos_of_pos (div_pos hR hr_pos) ((1 : ℝ) / 10000)
    positivity
  have hs_lower : ∀ n : ℕ, (q_min 0 - (-A.a)) / M_r ≤ (u n).1 := by
    intro n
    let s := (u n).1
    let y := (u n).2
    have hs_pos : 0 < s := (hu_mem n).1.1
    have hy_cb : y ∈ Metric.closedBall (0 : Vec3) A.a :=
      Metric.ball_subset_closedBall (hu_mem n).1.2.1
    have hs_adm : s ∈ patchRayAdmSet R A.𝒟_open A.Z y := hsemi_adm (u n) (hu_mem n).1
    have hy_adm := A.hball_Y y hy_cb
    have hp0_y := (hinit0 y hy_adm).1
    have hfr0_y := (hinit0 y hy_adm).2.1
    have hz0_pos : (state20Pos (A.Z (0, y))) 0 = -A.a := by
      change (patchPos4 A.Z (0, y)) 0 = -A.a; rw [hp0_y, mkSpacetimePt4_zero]
    have hz0_vel : state20Frame (A.Z (0, y)) 0 =
        admObserverVec4 (dev.pullbackMetric Φ) (state20Pos (A.Z (0, y))) := by
      change patchFrame4 A.Z (0, y) 0 =
        admObserverVec4 (dev.pullbackMetric Φ) (patchPos4 A.Z (0, y))
      rw [hp0_y, hfr0_y 0, initLorentzFrame4_zero]
    have hb_all := geodesicFrameSpray20_bU_bounds dev hR hΛ W.toShrinkingVacuumEndWindow4
      A.ha_pos A.ha_le_R hs_pos.le hz0_pos hz0_vel
      (fun τ hτ => (hs_adm.2 τ hτ).2)
      (fun τ hτ => (A.hZ_ode (τ, y) (hs_adm.2 τ hτ).1).hasDerivWithinAt)
    obtain ⟨hU0_p, hcomp_p, _, _⟩ :=
      patch_time_strictMono_on_open dev W.toShrinkingVacuumEndWindow4 A.h𝒟_open A.hZ_cd
        A.hZ_zero hZ_adm A.hZ_ode A.hZ_orth hy_adm hs_pos.le
        (fun τ hτ => (hs_adm.2 τ hτ).1)
    have hcont_t : ContinuousOn (fun τ => (patchPos4 A.Z (τ, y)) 0) (Icc 0 s) :=
      fun τ hτ => ((hcomp_p τ hτ 0).hasDerivWithinAt).continuousWithinAt
    have hmono_t : MonotoneOn (fun τ => (patchPos4 A.Z (τ, y)) 0) (Icc 0 s) :=
      (strictMonoOn_of_deriv_pos (convex_Icc 0 s) hcont_t fun τ hτ => by
        rw [(hcomp_p τ (interior_subset hτ) 0).deriv]
        exact hU0_p τ (interior_subset hτ)).monotoneOn
    let φ_u : ℝ → ℝ := fun τ => M_r * τ - (patchPos4 A.Z (τ, y)) 0
    have hφ_c : ContinuousOn φ_u (Icc 0 s) := (continuousOn_id.const_mul M_r).sub hcont_t
    have hφ_d : ∀ τ ∈ interior (Icc 0 s),
        HasDerivWithinAt φ_u (M_r - patchFrame4 A.Z (τ, y) 0 0) (interior (Icc 0 s)) τ :=
      fun τ hτ =>
        (((hasDerivAt_id τ).const_mul M_r).congr_deriv (mul_one M_r)).hasDerivWithinAt.sub
          ((hcomp_p τ (interior_subset hτ) 0).hasDerivWithinAt)
    have hφ_nn : ∀ τ ∈ interior (Icc 0 s), 0 ≤ M_r - patchFrame4 A.Z (τ, y) 0 0 := by
      intro τ hτ
      have hc := interior_subset hτ
      have hsub_adm : τ ∈ patchRayAdmSet R A.𝒟_open A.Z y :=
        (hbasic y hy_cb).2.1 hc.1 hc.2 hs_adm
      have hb_le := (A.hray_bounds hy_cb hc.1 hsub_adm.2).2.2.2.2.1
      have heq : - dotProduct (patchFrame4 A.Z (τ, y) 0)
          (((dev.pullbackMetric Φ) (patchPos4 A.Z (τ, y))).mulVec
            (admObserverVec4 (dev.pullbackMetric Φ) (patchPos4 A.Z (τ, y)))) =
          admLapse4 (dev.pullbackMetric Φ) (patchPos4 A.Z (τ, y)) *
            patchFrame4 A.Z (τ, y) 0 0 := (hb_all τ hc).2.1
      have hn_ge := (W.lapse_bounds (patchPos4 A.Z (τ, y)) (hs_adm.2 τ hc).2).2.1
      have hn_pos : 0 < admLapse4 (dev.pullbackMetric Φ) (patchPos4 A.Z (τ, y)) :=
        lt_of_lt_of_le (inv_pos.mpr hΛ_pos) hn_ge
      have hle_s : (patchPos4 A.Z (τ, y)) 0 ≤ (patchPos4 A.Z (u n)) 0 :=
        hmono_t hc ⟨hs_pos.le, le_rfl⟩ hc.2
      have hr_le_neg : r ≤ -(patchPos4 A.Z (τ, y)) 0 := by
        have h1 := hu_le_r n; linarith only [hle_s, h1]
      have hneg_p : 0 < -(patchPos4 A.Z (τ, y)) 0 := lt_of_lt_of_le hr_pos hr_le_neg
      have hrpow_le : (R / (-(patchPos4 A.Z (τ, y)) 0)) ^ ((1 : ℝ) / 10000) ≤
          (R / r) ^ ((1 : ℝ) / 10000) :=
        Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_left hR.le hr_pos hr_le_neg) (by norm_num)
      have hRr_pos : 0 < (R / r) ^ ((1 : ℝ) / 10000) :=
        Real.rpow_pos_of_pos (div_pos hR hr_pos) _
      have hU0_eq : patchFrame4 A.Z (τ, y) 0 0 =
          (- dotProduct (patchFrame4 A.Z (τ, y) 0)
            (((dev.pullbackMetric Φ) (patchPos4 A.Z (τ, y))).mulVec
              (admObserverVec4 (dev.pullbackMetric Φ) (patchPos4 A.Z (τ, y))))) /
            admLapse4 (dev.pullbackMetric Φ) (patchPos4 A.Z (τ, y)) := by
        rw [heq, mul_div_cancel_left₀ _ hn_pos.ne']
      have hU0_le : patchFrame4 A.Z (τ, y) 0 0 ≤ M_r := by
        rw [hU0_eq]
        calc _ ≤ (A.C_boot * (R / r) ^ ((1 : ℝ) / 10000)) / Λ⁻¹ :=
              div_le_div₀ (by positivity)
                (le_trans hb_le (mul_le_mul_of_nonneg_left hrpow_le hC_pos.le))
                (inv_pos.mpr hΛ_pos) hn_ge
          _ = M_r := by dsimp only [M_r]; rw [div_inv_eq_mul]; ring
      linarith only [hU0_le]
    have hle := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s) hφ_c hφ_d hφ_nn
      ⟨le_rfl, hs_pos.le⟩ ⟨hs_pos.le, le_rfl⟩ hs_pos.le
    dsimp only [φ_u] at hle
    rw [hp0_y, mkSpacetimePt4_zero, mul_zero, zero_sub] at hle
    have hqm : q_min 0 ≤ (patchPos4 A.Z (u n)) 0 := hq_min_le (hu_mem n).2
    exact (div_le_iff₀ hMr_pos).mpr (by change q_min 0 - -A.a ≤ s * M_r; linarith only [hle, hqm])
  have hut1 : Filter.Tendsto (fun n => (u n).1) Filter.atTop (nhds p_lim.1) :=
    continuous_fst.continuousAt.tendsto.comp hu_tend
  have hut2 : Filter.Tendsto (fun n => (u n).2) Filter.atTop (nhds p_lim.2) :=
    continuous_snd.continuousAt.tendsto.comp hu_tend
  have hs_lim_pos : 0 < p_lim.1 :=
    lt_of_lt_of_le (div_pos (sub_pos.mpr hq_min_gt) hMr_pos)
      (ge_of_tendsto' hut1 hs_lower)
  have hy_lim_cb : p_lim.2 ∈ Metric.closedBall (0 : Vec3) A.a :=
    Metric.isClosed_closedBall.mem_of_tendsto hut2
      (Filter.Eventually.of_forall fun n =>
        Metric.ball_subset_closedBall (hu_mem n).1.2.1)
  -- Continuation along `[0, p_lim.1]` via `A.hZ_cont_strip`.
  let A_set : Set ℝ :=
    {σ ∈ Icc 0 p_lim.1 | ∀ τ ∈ Icc 0 σ,
      (τ, p_lim.2) ∈ A.𝒟_open ∧
      patchPos4 A.Z (τ, p_lim.2) ∈ shrinkingCone4 R ∧
      (patchPos4 A.Z (τ, p_lim.2)) 0 ≤ -r}
  have h0_A : (0 : ℝ) ∈ A_set := by
    have hy_adm := A.hball_Y p_lim.2 hy_lim_cb
    have hp0 := (hinit0 p_lim.2 hy_adm).1
    refine ⟨⟨le_rfl, hs_lim_pos.le⟩, fun τ hτ => ?_⟩
    have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
    subst hτ0
    refine ⟨(A.hZ_zero p_lim.2 hy_adm).1, ?_, ?_⟩
    · rw [hp0]
      exact ⟨by simp; linarith [A.ha_le_R], by simp; linarith [A.ha_pos],
        by simpa [spatialPart4_mkSpacetimePt4, Metric.mem_closedBall] using hy_lim_cb⟩
    · rw [hp0, mkSpacetimePt4_zero]; linarith
  have hbdd_A : BddAbove A_set := ⟨p_lim.1, fun _ hσ => hσ.1.2⟩
  let σ_star : ℝ := sSup A_set
  have hσ_ge0 : 0 ≤ σ_star := le_csSup hbdd_A h0_A
  have hσ_le : σ_star ≤ p_lim.1 := csSup_le ⟨0, h0_A⟩ fun _ hσ => hσ.1.2
  have hσ_in_A : σ_star ∈ A_set := by
    by_cases hσ0 : σ_star = 0
    · rwa [hσ0]
    · have hσ_pos : 0 < σ_star := lt_of_le_of_ne hσ_ge0 (Ne.symm hσ0)
      have hIco : ∀ τ ∈ Ico 0 σ_star,
          (τ, p_lim.2) ∈ A.𝒟_open ∧
          state20Pos (A.Z (τ, p_lim.2)) ∈ shrinkingCone4 R ∧
          (state20Pos (A.Z (τ, p_lim.2))) 0 ≤ -r := by
        intro τ hτ
        obtain ⟨σ, hσ_A, hτ_lt⟩ := exists_lt_of_lt_csSup ⟨0, h0_A⟩ hτ.2
        exact hσ_A.2 τ ⟨hτ.1, hτ_lt.le⟩
      have hend := A.hZ_cont_strip hy_lim_cb hr_pos hr_le_a hσ_pos hIco
      refine ⟨⟨hσ_ge0, hσ_le⟩, fun τ hτ => ?_⟩
      by_cases hτ_eq : τ = σ_star
      · subst hτ_eq; exact hend
      · exact hIco τ ⟨hτ.1, lt_of_le_of_ne hτ.2 hτ_eq⟩
  have hσ_eq : σ_star = p_lim.1 := by
    refine le_antisymm hσ_le ?_
    by_contra hlt_lim
    have hlt' : σ_star < p_lim.1 := lt_of_not_ge hlt_lim
    obtain ⟨δ, hδ_pos, hball_D⟩ :=
      Metric.isOpen_iff.mp A.h𝒟_open (σ_star, p_lim.2)
        (hσ_in_A.2 σ_star ⟨hσ_ge0, le_rfl⟩).1
    let η : ℝ := min (δ / 2) ((p_lim.1 - σ_star) / 2)
    have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hlt'))
    have hη_in_A : σ_star + η ∈ A_set := by
      refine ⟨⟨by linarith,
        by dsimp only [η]; linarith [min_le_right (δ / 2) ((p_lim.1 - σ_star) / 2)]⟩,
        fun τ hτ => ?_⟩
      by_cases hτσ : τ ≤ σ_star
      · exact hσ_in_A.2 τ ⟨hτ.1, hτσ⟩
      · have hgt : σ_star < τ := lt_of_not_ge hτσ
        have hτ_lt_lim : τ < p_lim.1 := by
          have h1 : η ≤ (p_lim.1 - σ_star) / 2 := min_le_right _ _
          linarith [hτ.2, h1]
        have hτ_in_D : (τ, p_lim.2) ∈ A.𝒟_open := by
          refine hball_D ?_
          rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr hgt.le), dist_self]
          have h1 : η ≤ δ / 2 := min_le_left _ _
          exact max_lt (by linarith [hτ.2, h1, half_lt_self hδ_pos]) hδ_pos
        have hev_n : ∀ᶠ n in Filter.atTop, τ < (u n).1 :=
          (tendsto_order.mp hut1).1 τ hτ_lt_lim
        have hpos_cont : ContinuousAt (patchPos4 A.Z) (τ, p_lim.2) :=
          hpos_cd.continuousOn.continuousAt (A.h𝒟_open.mem_nhds hτ_in_D)
        have htend_q : Filter.Tendsto (fun n => patchPos4 A.Z (τ, (u n).2))
            Filter.atTop (nhds (patchPos4 A.Z (τ, p_lim.2))) :=
          hpos_cont.tendsto.comp (tendsto_const_nhds.prodMk_nhds hut2)
        have hev_strip : ∀ᶠ n in Filter.atTop,
            -R ≤ (patchPos4 A.Z (τ, (u n).2)) 0 ∧
            (patchPos4 A.Z (τ, (u n).2)) 0 ≤ -r ∧
            ‖spatialPart4 (patchPos4 A.Z (τ, (u n).2))‖ ≤ -(patchPos4 A.Z (τ, (u n).2)) 0 := by
          filter_upwards [hev_n] with n hn_s
          have hun_adm := hsemi_adm (u n) (hu_mem n).1
          have hy_un_cb := Metric.ball_subset_closedBall (hu_mem n).1.2.1
          have hc := hun_adm.2 τ ⟨hτ.1, hn_s.le⟩
          obtain ⟨hU0_n, hcomp_n, _, _⟩ :=
            patch_time_strictMono_on_open dev W.toShrinkingVacuumEndWindow4 A.h𝒟_open A.hZ_cd
              A.hZ_zero hZ_adm A.hZ_ode A.hZ_orth (A.hball_Y _ hy_un_cb) (hu_mem n).1.1.le
              (fun r' hr' => (hun_adm.2 r' hr').1)
          have hcont_n : ContinuousOn (fun r' => (patchPos4 A.Z (r', (u n).2)) 0)
              (Icc 0 (u n).1) :=
            fun r' hr' => ((hcomp_n r' hr' 0).hasDerivWithinAt).continuousWithinAt
          have hmono_n := (strictMonoOn_of_deriv_pos (convex_Icc 0 (u n).1) hcont_n
            fun r' hr' => by
              rw [(hcomp_n r' (interior_subset hr') 0).deriv]
              exact hU0_n r' (interior_subset hr')).monotoneOn
          have hle_un : (patchPos4 A.Z (τ, (u n).2)) 0 ≤ (patchPos4 A.Z (u n)) 0 :=
            hmono_n ⟨hτ.1, hn_s.le⟩ ⟨(hu_mem n).1.1.le, le_rfl⟩ hn_s.le
          exact ⟨hc.2.1, le_trans hle_un (hu_le_r n), hc.2.2.2⟩
        have ht0_tend := (coordCLM4 0).continuous.continuousAt.tendsto.comp htend_q
        have hsp_tend := continuous_spatialPart4.norm.continuousAt.tendsto.comp htend_q
        have hge_R : -R ≤ (patchPos4 A.Z (τ, p_lim.2)) 0 :=
          ge_of_tendsto ht0_tend (hev_strip.mono fun _ h => h.1)
        have hle_r : (patchPos4 A.Z (τ, p_lim.2)) 0 ≤ -r :=
          le_of_tendsto ht0_tend (hev_strip.mono fun _ h => h.2.1)
        have hsp_le : ‖spatialPart4 (patchPos4 A.Z (τ, p_lim.2))‖ ≤
            -(patchPos4 A.Z (τ, p_lim.2)) 0 := by
          have hdiff_nn : 0 ≤ -(patchPos4 A.Z (τ, p_lim.2)) 0 -
              ‖spatialPart4 (patchPos4 A.Z (τ, p_lim.2))‖ :=
            ge_of_tendsto (ht0_tend.neg.sub hsp_tend)
              (hev_strip.mono fun _ h => sub_nonneg.mpr h.2.2)
          linarith only [hdiff_nn]
        exact ⟨hτ_in_D, ⟨hge_R, lt_of_le_of_lt hle_r (by linarith), hsp_le⟩, hle_r⟩
    have hle_sup := le_csSup hbdd_A hη_in_A
    linarith only [hle_sup, hη_pos]
  rw [hσ_eq] at hσ_in_A
  have hp_lim_D : p_lim ∈ A.𝒟_open := (hσ_in_A.2 p_lim.1 ⟨hs_lim_pos.le, le_rfl⟩).1
  have hq_lim_tend : Filter.Tendsto (fun n => patchPos4 A.Z (u n))
      Filter.atTop (nhds (patchPos4 A.Z p_lim)) :=
    (hpos_cd.continuousOn.continuousAt (A.h𝒟_open.mem_nhds hp_lim_D)).tendsto.comp hu_tend
  have hq_lim_K : patchPos4 A.Z p_lim ∈ K :=
    hK_comp.isClosed.mem_of_tendsto hq_lim_tend
      (Filter.Eventually.of_forall fun n => (hu_mem n).2)
  have hp_lim_adm : p_lim.1 ∈ patchRayAdmSet R A.𝒟_open A.Z p_lim.2 :=
    ⟨hs_lim_pos.le, fun τ hτ => ⟨(hσ_in_A.2 τ hτ).1, (hσ_in_A.2 τ hτ).2.1⟩⟩
  have hy_lim_ball : p_lim.2 ∈ Metric.ball (0 : Vec3) A.a :=
    (no_lateral_grazing_along_geodesic dev A.ha_pos W A.h𝒟_open A.hZ_cd
      A.hZ_zero A.hball_Y hZ_adm A.hZ_ode A.hZ_orth hy_lim_cb hs_lim_pos hp_lim_adm.2).2.1
  have hs_le_L : p_lim.1 ≤ L p_lim.2 :=
    le_csSup (hbasic p_lim.2 hy_lim_cb).2.2.1 hp_lim_adm
  have hp_lim_semi : p_lim ∈ 𝒟_semi := by
    refine ⟨hs_lim_pos, hy_lim_ball, ?_⟩
    rcases lt_or_eq_of_le hs_le_L with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, fun hy_eq_tip => ?_⟩
      -- If `p_lim.2 = y_tip` and `p_lim.1 = L y_tip`, continuity at `p_lim ∈ A.𝒟_open` gives
      -- `patchPos4 A.Z p_lim = 0`, contradicting `hq_lim_K ∈ K ⊆ semiClosedCone4 A.a` (`q 0 < 0`).
      have hp_eq : p_lim = (L y_tip, y_tip) := by
        ext
        · rw [heq, hy_eq_tip]
        · rw [hy_eq_tip]
      have htip_D : (L y_tip, y_tip) ∈ A.𝒟_open := hp_eq ▸ hp_lim_D
      have hcont_ray : ContinuousAt (fun s => patchPos4 A.Z (s, y_tip)) (L y_tip) :=
        ContinuousAt.comp (g := patchPos4 A.Z) (f := fun s : ℝ => (s, y_tip))
          (hpos_cd.continuousOn.continuousAt (A.h𝒟_open.mem_nhds htip_D))
          (continuousAt_id.prodMk continuousAt_const)
      have ht1 : Filter.Tendsto (fun s => patchPos4 A.Z (s, y_tip))
          (𝓝[<] (L y_tip)) (nhds (patchPos4 A.Z (L y_tip, y_tip))) :=
        hcont_ray.tendsto.mono_left nhdsWithin_le_nhds
      have heq0 : patchPos4 A.Z (L y_tip, y_tip) = 0 := tendsto_nhds_unique ht1 htip_tend0
      have hq_lt0 : (patchPos4 A.Z p_lim) 0 < 0 := (hK_sub hq_lim_K).2.1
      rw [hp_eq, heq0] at hq_lt0
      exact lt_irrefl (0 : ℝ) hq_lt0
  exact ⟨hp_lim_semi, hq_lim_K⟩

/-- **Global Bijectivity and Continuity of `patchSemiInv4` and `patchNormalVec4` on
`semiClosedCone4 A.a`**:
For `y_tip` from `patchGlobalInv4_unique_interior_tip`:
1. `Set.BijOn (patchPos4 A.Z) 𝒟_semi (semiClosedCone4 A.a)` and `𝒟_semi ⊆ A.𝒟_open`;
2. `patchSemiInv4` is bijective `semiClosedCone4 A.a → 𝒟_semi`, continuous on
   `semiClosedCone4 A.a`, and agrees with `patchGlobalInv4` on `fullOpenCone4 A.a`;
3. `patchNormalFrame4 ... b` is continuous on `semiClosedCone4 A.a`, `C^∞` on `fullOpenCone4 A.a`,
   Lorentz-orthonormal everywhere on `semiClosedCone4 A.a`, and `U = patchNormalVec4 ...` satisfies
   `1 ≤ b_U(q) ≤ A.C_boot * (R / (-q 0))^(1/10000)`, `Λ⁻¹ ≤ U q 0` on `semiClosedCone4 A.a`, and
   `unitObserverDeformationNorm4 g4 U q ≤ (8 * Λ * A.a)⁻¹` on `fullOpenCone4 A.a`. -/
theorem patchSemiInv4_and_normalVec_props {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4)
    {y_tip : Vec3}
    (htip_tend0 : Filter.Tendsto (fun s => patchPos4 A.Z (s, y_tip))
      (𝓝[<] (patchStopTime R A.𝒟_open A.Z y_tip)) (nhds 0))
    (hoff_tip_lat : ∀ y ∈ Metric.ball (0 : Vec3) A.a, y ≠ y_tip →
      (patchStopTime R A.𝒟_open A.Z y, y) ∈ A.𝒟_open ∧
      patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y) ∈ shrinkingCone4 R ∧
      ‖spatialPart4 (patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y))‖ =
        -(patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y)) 0) :
    let 𝒟_semi := patchSemiDomain R A.a A.𝒟_open A.Z y_tip
    let E_semi := patchSemiInv4 R A.a A.𝒟_open A.Z y_tip
    let U := patchNormalVec4 R A.a A.𝒟_open A.Z y_tip
    let g4 := dev.pullbackMetric Φ
    𝒟_semi ⊆ A.𝒟_open ∧
    Set.BijOn (patchPos4 A.Z) 𝒟_semi (semiClosedCone4 A.a) ∧
    Set.BijOn E_semi (semiClosedCone4 A.a) 𝒟_semi ∧
    (∀ p ∈ 𝒟_semi, E_semi (patchPos4 A.Z p) = p) ∧
    (∀ q ∈ semiClosedCone4 A.a, patchPos4 A.Z (E_semi q) = q) ∧
    (∀ q ∈ fullOpenCone4 A.a, E_semi q = patchGlobalInv4 R A.a A.𝒟_open A.Z q) ∧
    ContinuousOn E_semi (semiClosedCone4 A.a) ∧
    (∀ b μ : Fin 4,
      ContinuousOn (fun q => patchNormalFrame4 R A.a A.𝒟_open A.Z y_tip b q μ)
        (semiClosedCone4 A.a) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q => patchNormalFrame4 R A.a A.𝒟_open A.Z y_tip b q μ)
        (fullOpenCone4 A.a)) ∧
    (∀ q ∈ semiClosedCone4 A.a,
      (∀ b c : Fin 4,
        dotProduct (patchNormalFrame4 R A.a A.𝒟_open A.Z y_tip b q)
          ((g4 q).mulVec (patchNormalFrame4 R A.a A.𝒟_open A.Z y_tip c q)) =
          minkowskiMetric4 q b c) ∧
      1 ≤ - dotProduct (U q) ((g4 q).mulVec (admObserverVec4 g4 q)) ∧
      - dotProduct (U q) ((g4 q).mulVec (admObserverVec4 g4 q)) ≤
        A.C_boot * (R / (-q 0)) ^ ((1 : ℝ) / 10000) ∧
      Λ⁻¹ ≤ U q 0) ∧
    (∀ q ∈ fullOpenCone4 A.a,
      unitObserverDeformationNorm4 g4 U q ≤ (8 * Λ * A.a)⁻¹) := by
  intro 𝒟_semi E_semi U g4
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hZ_adm : ∀ p ∈ A.𝒟_open,
      state20Pos (A.Z p) ∈ windowAdmOpen4 W.toShrinkingVacuumEndWindow4 :=
    fun p hp => (A.hZ_star p hp).2.1
  obtain ⟨hpos_cd, hfr_cd, _, _, _, _, _, _, hinit0⟩ :=
    patch_smoothness_and_initial dev W.toShrinkingVacuumEndWindow4 A.a
      A.h𝒟_open A.hZ_cd A.hZ_zero hZ_adm
  obtain ⟨hbasic, _, hint_ball, hfull_iff, ⟨hfull_sub, hfull_open, _⟩, _⟩ :=
    patchStopTime_props_and_open_domain dev hΛ W A
  obtain ⟨_, _, hfull_bij⟩ := patchPos4_proper_and_global_bijOn dev hR hΛ W A
  obtain ⟨_, hL_cont⟩ := patchStopTime_lipschitzOn dev hΛ W A
  obtain ⟨_, hleft_glob, hright_glob, hEinv_cd, _⟩ :=
    patchGlobalInv4_smooth_and_fderiv_bounds dev hR hΛ W A
  let L := patchStopTime R A.𝒟_open A.Z
  have hfull_sub_semi : patchFullDomain R A.a A.𝒟_open A.Z ⊆ 𝒟_semi :=
    fun p hp => ⟨hp.1, hp.2.1, Or.inl hp.2.2⟩
  have hsemi_adm : ∀ p ∈ 𝒟_semi, p.1 ∈ patchRayAdmSet R A.𝒟_open A.Z p.2 := by
    rintro ⟨s, y⟩ ⟨hs_pos, hy_ball, hlt | ⟨heq, hne⟩⟩
    · exact (hint_ball y hy_ball).2.1 s ⟨hs_pos.le, hlt⟩
    · dsimp only at hs_pos hy_ball heq hne ⊢
      subst heq
      obtain ⟨hD, hcone, _⟩ := hoff_tip_lat y hy_ball hne
      refine ⟨hs_pos.le, fun τ hτ => ?_⟩
      by_cases hτ_eq : τ = L y
      · subst hτ_eq; exact ⟨hD, hcone⟩
      · exact ((hint_ball y hy_ball).2.1 τ ⟨hτ.1, lt_of_le_of_ne hτ.2 hτ_eq⟩).2 τ ⟨hτ.1, le_rfl⟩
  have hsemi_sub_D : 𝒟_semi ⊆ A.𝒟_open := fun p hp =>
    ((hsemi_adm p hp).2 p.1 ⟨hp.1.le, le_rfl⟩).1
  -- 1. `MapsTo (patchPos4 A.Z) 𝒟_semi (semiClosedCone4 A.a)`.
  have hsemi_maps : Set.MapsTo (patchPos4 A.Z) 𝒟_semi (semiClosedCone4 A.a) := by
    rintro ⟨s, y⟩ hp
    rcases hp.2.2 with hlt | ⟨heq, hne⟩
    · exact fullOpenCone4_subset_semiClosedCone4 A.a (hfull_bij.mapsTo ⟨hp.1, hp.2.1, hlt⟩)
    · have hs_pos : 0 < s := hp.1
      have hy_ball : y ∈ Metric.ball (0 : Vec3) A.a := hp.2.1
      dsimp only at heq hne
      subst heq
      obtain ⟨_, hcone, hlat⟩ := hoff_tip_lat y hp.2.1 hne
      have hadm := hsemi_adm (L y, y) hp
      have hgt_a : -A.a < (patchPos4 A.Z (L y, y)) 0 :=
        (patch_time_strictMono_on_open dev W.toShrinkingVacuumEndWindow4 A.h𝒟_open A.hZ_cd
          A.hZ_zero hZ_adm A.hZ_ode A.hZ_orth
          (A.hball_Y y (Metric.ball_subset_closedBall hy_ball)) hs_pos.le
          (fun τ hτ => (hadm.2 τ hτ).1)).2.2.2 (L y) ⟨hs_pos, le_rfl⟩
      exact ⟨hgt_a, hcone.2.1, hlat.le⟩
  -- 2. Surjectivity `SurjOn (patchPos4 A.Z) 𝒟_semi (semiClosedCone4 A.a)`.
  have hsemi_surj : Set.SurjOn (patchPos4 A.Z) 𝒟_semi (semiClosedCone4 A.a) := by
    intro q hq
    let q_seq : ℕ → SpacetimePt4 :=
      fun n => mkSpacetimePt4 (q 0) ((1 - 1 / ((n : ℝ) + 2)) • spatialPart4 q)
    have hq_seq_full : ∀ n : ℕ, q_seq n ∈ fullOpenCone4 A.a := by
      intro n
      have hden_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h1 : 0 < 1 - 1 / ((n : ℝ) + 2) := by
        have hlt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hden_pos).mpr (by linarith)
        linarith
      have h2 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
        have hpos : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one hden_pos
        linarith
      have hneg_pos : 0 < -q 0 := neg_pos.mpr hq.2.1
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [q_seq]; rw [mkSpacetimePt4_zero]; exact hq.1
      · dsimp only [q_seq]; rw [mkSpacetimePt4_zero]; exact hq.2.1
      · dsimp only [q_seq]
        rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4, norm_smul,
          Real.norm_of_nonneg h1.le]
        calc (1 - 1 / ((n : ℝ) + 2)) * ‖spatialPart4 q‖
            ≤ (1 - 1 / ((n : ℝ) + 2)) * (-q 0) :=
              mul_le_mul_of_nonneg_left hq.2.2 h1.le
          _ < 1 * (-q 0) := mul_lt_mul_of_pos_right h2 hneg_pos
          _ = -q 0 := one_mul _
    have hq_seq_tend : Filter.Tendsto q_seq Filter.atTop (nhds q) := by
      have hinv : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      have hc : Filter.Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 1) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
      have hfn : q_seq = fun n : ℕ =>
          (q 0) • basisE4 0 + (1 - 1 / ((n : ℝ) + 2)) • mkSpacetimePt4 0 (spatialPart4 q) := by
        funext n
        dsimp only [q_seq]
        rw [mkSpacetimePt4_linear_decomp, mkSpacetimePt4_zero_smul]
      rw [hfn]
      have ht := (hc.smul_const (mkSpacetimePt4 0 (spatialPart4 q))).const_add ((q 0) • basisE4 0)
      rw [one_smul, ← mkSpacetimePt4_linear_decomp, mkSpacetimePt4_reconstruct] at ht
      exact ht
    let K_seq : Set SpacetimePt4 := insert q (Set.range q_seq)
    have hK_comp : IsCompact K_seq := hq_seq_tend.isCompact_insert_range
    have hK_sub : K_seq ⊆ semiClosedCone4 A.a := by
      rintro x (rfl | ⟨n, rfl⟩)
      · exact hq
      · exact fullOpenCone4_subset_semiClosedCone4 A.a (hq_seq_full n)
    have hSK_comp := patchPos4_proper_on_semiClosedCone4 dev hR hΛ W A
      htip_tend0 hoff_tip_lat hK_comp hK_sub
    let p_seq : ℕ → ℝ × Vec3 := fun n => patchGlobalInv4 R A.a A.𝒟_open A.Z (q_seq n)
    have hp_seq_SK : ∀ n : ℕ, p_seq n ∈ 𝒟_semi ∩ (patchPos4 A.Z) ⁻¹' K_seq := by
      intro n
      have hfull_n : p_seq n ∈ patchFullDomain R A.a A.𝒟_open A.Z := by
        obtain ⟨p, hp, heq⟩ := hfull_bij.surjOn (hq_seq_full n)
        dsimp only [p_seq]; rw [← heq, hleft_glob p hp]; exact hp
      refine ⟨hfull_sub_semi hfull_n, ?_⟩
      change patchPos4 A.Z (p_seq n) ∈ K_seq
      rw [hright_glob (q_seq n) (hq_seq_full n)]
      exact Or.inr ⟨n, rfl⟩
    obtain ⟨p_lim, hp_lim_SK, φ, hφ_mono, hφ_tend⟩ := hSK_comp.isSeqCompact hp_seq_SK
    have hcont_lim : ContinuousAt (patchPos4 A.Z) p_lim :=
      hpos_cd.continuousOn.continuousAt (A.h𝒟_open.mem_nhds (hsemi_sub_D hp_lim_SK.1))
    have hE_φ : Filter.Tendsto (fun k => patchPos4 A.Z (p_seq (φ k)))
        Filter.atTop (nhds (patchPos4 A.Z p_lim)) :=
      hcont_lim.tendsto.comp hφ_tend
    have hfn_φ : (fun k => patchPos4 A.Z (p_seq (φ k))) = fun k => q_seq (φ k) := by
      funext k; exact hright_glob (q_seq (φ k)) (hq_seq_full (φ k))
    rw [hfn_φ] at hE_φ
    have hEp_eq : patchPos4 A.Z p_lim = q :=
      tendsto_nhds_unique hE_φ (hq_seq_tend.comp hφ_mono.tendsto_atTop)
    exact ⟨p_lim, hp_lim_SK.1, hEp_eq⟩
  -- 3. Injectivity `InjOn (patchPos4 A.Z) 𝒟_semi` via local inverse identification with `patchGlobalInv4`.
  have hloc_inv_on_open : ∀ p ∈ 𝒟_semi,
      ∃ W_p : Set SpacetimePt4, IsOpen W_p ∧ patchPos4 A.Z p ∈ W_p ∧
        ∃ g_inv : SpacetimePt4 → ℝ × Vec3,
          ContinuousOn g_inv W_p ∧
          g_inv (patchPos4 A.Z p) = p ∧
          ∀ q' ∈ W_p ∩ fullOpenCone4 A.a,
            g_inv q' = patchGlobalInv4 R A.a A.𝒟_open A.Z q' := by
    intro p hp
    rcases hp.2.2 with hlt | ⟨heq_L, hne_tip⟩
    · have hp_full : p ∈ patchFullDomain R A.a A.𝒟_open A.Z := ⟨hp.1, hp.2.1, hlt⟩
      refine ⟨fullOpenCone4 A.a, isOpen_fullOpenCone4 A.a, hfull_bij.mapsTo hp_full,
        patchGlobalInv4 R A.a A.𝒟_open A.Z, hEinv_cd.continuousOn,
        hleft_glob p hp_full, fun _ _ => rfl⟩
    · let y₀ := p.2
      have hp_eq : p = (L y₀, y₀) := Prod.ext heq_L rfl
      have hy₀_ball : y₀ ∈ Metric.ball (0 : Vec3) A.a := hp.2.1
      have hadm₀ := hsemi_adm p hp
      obtain ⟨hD₀, hcone₀, hlat₀⟩ := hoff_tip_lat y₀ hy₀_ball hne_tip
      obtain ⟨DE_equiv, hstrict₀, _⟩ :=
        (A.hray_bounds (Metric.ball_subset_closedBall hy₀_ball) hp.1.le
          hadm₀.2).2.2.2.2.2.2.2.2.2.2.2.1
      let e0 := hstrict₀.toOpenPartialHomeomorph (patchPos4 A.Z)
      -- Choose small product neighborhood `(L y₀ - δ, L y₀ + δ) × ball y₀ ρ` inside `e0.source ∩ A.𝒟_open`
      -- where `∂_s (E_0 + ‖spatialPart4 E‖) > 0` and `|L y - L y₀| < δ`.
      have hU_causal : dotProduct (patchFrame4 A.Z p 0)
          ((g4 (patchPos4 A.Z p)).mulVec (patchFrame4 A.Z p 0)) ≤ 0 := by
        have h0 := A.hZ_orth p (hsemi_sub_D hp) 0 0
        have h1 : dotProduct (patchFrame4 A.Z p 0)
            ((g4 (patchPos4 A.Z p)).mulVec (patchFrame4 A.Z p 0)) = -1 := by
          dsimp only [patchFrame4, patchPos4]
          simpa only [minkowskiMetric4, Matrix.diagonal_apply, ↓reduceIte] using h0
        linarith only [h1]
      obtain ⟨hU0_p, _, _, _⟩ :=
        patch_time_strictMono_on_open dev W.toShrinkingVacuumEndWindow4 A.h𝒟_open A.hZ_cd
          A.hZ_zero hZ_adm A.hZ_ode A.hZ_orth
          (A.hball_Y y₀ (Metric.ball_subset_closedBall hy₀_ball)) hp.1.le
          (fun τ hτ => (hadm₀.2 τ hτ).1)
      have hcone_p : patchPos4 A.Z p ∈ shrinkingCone4 R := by rw [hp_eq]; exact hcone₀
      have hlat_p : ‖spatialPart4 (patchPos4 A.Z p)‖ = -(patchPos4 A.Z p) 0 := by
        rw [hp_eq]; exact hlat₀
      obtain ⟨hsp_ne_p, hd_lat_pos⟩ :=
        strict_lateral_outflow_of_zero_pos dev W hcone_p hlat_p hU_causal
          (hU0_p p.1 ⟨hp.1.le, le_rfl⟩)
      let d_fn : ℝ × Vec3 → ℝ := fun r =>
        patchFrame4 A.Z r 0 0 +
          ∑ i : Fin 3,
            (spatialPart4 (patchPos4 A.Z r) i / ‖spatialPart4 (patchPos4 A.Z r)‖) *
              patchFrame4 A.Z r 0 (spatialIdx4 i)
      have hd_cont : ContinuousAt d_fn p := by
        have hpos_at : ContinuousAt (patchPos4 A.Z) p :=
          hpos_cd.continuousOn.continuousAt (A.h𝒟_open.mem_nhds (hsemi_sub_D hp))
        have hfr_at : ∀ μ : Fin 4, ContinuousAt (fun r => patchFrame4 A.Z r 0 μ) p :=
          fun μ => (hfr_cd 0 μ).continuousOn.continuousAt (A.h𝒟_open.mem_nhds (hsemi_sub_D hp))
        have hsp_at : ContinuousAt (fun r => spatialPart4 (patchPos4 A.Z r)) p :=
          continuous_spatialPart4.continuousAt.comp hpos_at
        have hterm : ∀ i : Fin 3, ContinuousAt
            (fun r => (spatialPart4 (patchPos4 A.Z r) i / ‖spatialPart4 (patchPos4 A.Z r)‖) *
              patchFrame4 A.Z r 0 (spatialIdx4 i)) p := by
          intro i
          have hproj_at : ContinuousAt (fun r => spatialPart4 (patchPos4 A.Z r) i) p :=
            ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous.continuousAt).comp hsp_at
          exact (hproj_at.div hsp_at.norm (norm_ne_zero_iff.mpr hsp_ne_p)).mul
            (hfr_at (spatialIdx4 i))
        have hsum_at : ContinuousAt
            (fun r => ∑ i : Fin 3,
              (spatialPart4 (patchPos4 A.Z r) i / ‖spatialPart4 (patchPos4 A.Z r)‖) *
                patchFrame4 A.Z r 0 (spatialIdx4 i)) p := by
          have hfn : (fun r => ∑ i : Fin 3,
              (spatialPart4 (patchPos4 A.Z r) i / ‖spatialPart4 (patchPos4 A.Z r)‖) *
                patchFrame4 A.Z r 0 (spatialIdx4 i)) =
              fun r =>
                ((spatialPart4 (patchPos4 A.Z r) 0 / ‖spatialPart4 (patchPos4 A.Z r)‖) *
                  patchFrame4 A.Z r 0 (spatialIdx4 0) +
                (spatialPart4 (patchPos4 A.Z r) 1 / ‖spatialPart4 (patchPos4 A.Z r)‖) *
                  patchFrame4 A.Z r 0 (spatialIdx4 1)) +
                (spatialPart4 (patchPos4 A.Z r) 2 / ‖spatialPart4 (patchPos4 A.Z r)‖) *
                  patchFrame4 A.Z r 0 (spatialIdx4 2) := by
            funext r; simp only [Fin.sum_univ_three]
          rw [hfn]
          exact ((hterm 0).add (hterm 1)).add (hterm 2)
        exact (hfr_at 0).add hsum_at
      have hsp_cont : ContinuousAt (fun r => ‖spatialPart4 (patchPos4 A.Z r)‖) p :=
        continuous_spatialPart4.norm.continuousAt.comp
          (hpos_cd.continuousOn.continuousAt (A.h𝒟_open.mem_nhds (hsemi_sub_D hp)))
      have hev_box : ∀ᶠ r in nhds p,
          r ∈ e0.source ∧ r ∈ A.𝒟_open ∧ 0 < r.1 ∧
          r.2 ∈ Metric.ball (0 : Vec3) A.a \ {y_tip} ∧
          0 < ‖spatialPart4 (patchPos4 A.Z r)‖ ∧ 0 < d_fn r := by
        have hS_open : IsOpen (Metric.ball (0 : Vec3) A.a \ {y_tip}) :=
          Metric.isOpen_ball.sdiff isClosed_singleton
        have h1 : ∀ᶠ r in nhds p, r ∈ e0.source :=
          e0.open_source.mem_nhds hstrict₀.mem_toOpenPartialHomeomorph_source
        have h2 : ∀ᶠ r in nhds p, r ∈ A.𝒟_open := A.h𝒟_open.mem_nhds (hsemi_sub_D hp)
        have hp1_pos : p.1 ∈ Ioi (0 : ℝ) := hp.1
        refine h1.and <| h2.and <|
          (continuous_fst.continuousAt.eventually (isOpen_Ioi.mem_nhds hp1_pos)).and <|
          (continuous_snd.continuousAt.eventually (hS_open.mem_nhds ⟨hy₀_ball, hne_tip⟩)).and <|
          (hsp_cont.eventually (isOpen_Ioi.mem_nhds (norm_pos_iff.mpr hsp_ne_p))).and <|
          (hd_cont.eventually (isOpen_Ioi.mem_nhds hd_lat_pos))
      obtain ⟨δ, hδ_pos, hball_box⟩ := Metric.eventually_nhds_iff.mp hev_box
      have hL_cont_at : ContinuousAt L y₀ :=
        hL_cont.continuousAt (Metric.closedBall_mem_nhds_of_mem hy₀_ball)
      have hev_L : ∀ᶠ y in nhds y₀, |L y - L y₀| < δ / 2 := by
        have h := hL_cont_at.eventually (Metric.ball_mem_nhds (L y₀) (half_pos hδ_pos))
        exact h.mono fun y hy => by simpa [Real.dist_eq] using hy
      obtain ⟨ρ, hρ_pos, hball_L⟩ := Metric.eventually_nhds_iff.mp hev_L
      let ρ₁ : ℝ := min (δ / 2) ρ
      have hρ₁_pos : 0 < ρ₁ := lt_min (half_pos hδ_pos) hρ_pos
      let U_box : Set (ℝ × Vec3) := Ioo (L y₀ - δ / 2) (L y₀ + δ / 2) ×ˢ Metric.ball y₀ ρ₁
      have hU_box_open : IsOpen U_box := isOpen_Ioo.prod Metric.isOpen_ball
      have hp_U_box : p ∈ U_box := by
        rw [hp_eq]
        exact ⟨⟨by linarith, by linarith⟩, Metric.mem_ball_self hρ₁_pos⟩
      let e_box := e0.restrOpen U_box hU_box_open
      have hp_src_box : p ∈ e_box.source :=
        ⟨hstrict₀.mem_toOpenPartialHomeomorph_source, hp_U_box⟩
      refine ⟨e_box.target, e_box.open_target, e_box.map_source hp_src_box, e_box.symm,
        e_box.continuousOn_symm, e_box.left_inv hp_src_box, ?_⟩
      rintro q' ⟨hq'_tgt, hq'_full⟩
      let r' := e_box.symm q'
      have hr'_src : r' ∈ e_box.source := e_box.map_target hq'_tgt
      have hr'_U : r' ∈ U_box := hr'_src.2
      have hEr' : patchPos4 A.Z r' = q' := e_box.right_inv hq'_tgt
      -- Show `r' ∈ 𝒟_full` by monotonicity of `τ ↦ E_0(τ, r'.2) + ‖spatialPart4 E(τ, r'.2)‖` on
      -- `[min r'.1 (L r'.2), max r'.1 (L r'.2)] ⊆ (L y₀ - δ/2, L y₀ + δ/2)`.
      have hr'_dist : dist r' p < δ := by
        rw [hp_eq, Prod.dist_eq, Real.dist_eq]
        have hs_lt : |r'.1 - L y₀| < δ / 2 :=
          abs_lt.mpr ⟨by linarith [hr'_U.1.1], by linarith [hr'_U.1.2]⟩
        have hy_lt : dist r'.2 y₀ < δ / 2 := lt_of_lt_of_le hr'_U.2 (min_le_left _ _)
        exact max_lt (lt_trans hs_lt (half_lt_self hδ_pos)) (lt_trans hy_lt (half_lt_self hδ_pos))
      obtain ⟨_, _, hr'1_pos, hr'2_S, _, _⟩ := hball_box hr'_dist
      have hLr'_near : |L r'.2 - L y₀| < δ / 2 :=
        hball_L (lt_of_lt_of_le hr'_U.2 (min_le_right _ _))
      have hr'1_lt_L : r'.1 < L r'.2 := by
        by_contra hge_L
        have hle_L : L r'.2 ≤ r'.1 := le_of_not_gt hge_L
        let f_lat : ℝ → ℝ := fun τ =>
          (patchPos4 A.Z (τ, r'.2)) 0 + ‖spatialPart4 (patchPos4 A.Z (τ, r'.2))‖
        have hsub_seg : ∀ τ ∈ Icc (L r'.2) r'.1, dist (τ, r'.2) p < δ := by
          intro τ hτ
          rw [hp_eq, Prod.dist_eq, Real.dist_eq]
          have h1 : -(δ / 2) < L r'.2 - L y₀ := (abs_lt.mp hLr'_near).1
          have h2 : r'.1 < L y₀ + δ / 2 := hr'_U.1.2
          have hs_lt : |τ - L y₀| < δ / 2 :=
            abs_lt.mpr ⟨by linarith [hτ.1, h1], by linarith [hτ.2, h2]⟩
          have hy_lt : dist r'.2 y₀ < δ / 2 := lt_of_lt_of_le hr'_U.2 (min_le_left _ _)
          exact max_lt (lt_trans hs_lt (half_lt_self hδ_pos)) (lt_trans hy_lt (half_lt_self hδ_pos))
        have hf_d_pos : ∀ τ ∈ Icc (L r'.2) r'.1, HasDerivAt f_lat (d_fn (τ, r'.2)) τ ∧
            0 < d_fn (τ, r'.2) := by
          intro τ hτ
          obtain ⟨_, hD_τ, _, _, hsp_pos_τ, hd_pos_τ⟩ := hball_box (hsub_seg τ hτ)
          have hcomp_τ : ∀ μ : Fin 4,
              HasDerivAt (fun s => (patchPos4 A.Z (s, r'.2)) μ)
                (patchFrame4 A.Z (τ, r'.2) 0 μ) τ := by
            intro μ
            have hd_z := ((coordCLM4 μ).comp state20Pos).hasFDerivAt.comp_hasDerivAt τ
              (A.hZ_ode (τ, r'.2) hD_τ)
            have hval : ((coordCLM4 μ).comp state20Pos)
                (geodesicFrameSpray20 g4 (A.Z (τ, r'.2))) =
                patchFrame4 A.Z (τ, r'.2) 0 μ := by
              change (state20Pos (geodesicFrameSpray20 g4 (A.Z (τ, r'.2)))) μ = _
              dsimp [geodesicFrameSpray20, patchFrame4]
              rw [state20Pos_mkState20, piLp_sum_apply, Finset.sum_eq_single μ]
              · simp [PiLp.smul_apply]
              · intro ν _ hne; simp [PiLp.smul_apply, Ne.symm hne]
              · intro h; exact (h (Finset.mem_univ μ)).elim
            rwa [hval] at hd_z
          exact ⟨hasDerivAt_lateral_func4 hcomp_τ (norm_pos_iff.mp hsp_pos_τ), hd_pos_τ⟩
        have hf_cont : ContinuousOn f_lat (Icc (L r'.2) r'.1) :=
          fun τ hτ => (hf_d_pos τ hτ).1.hasDerivWithinAt.continuousWithinAt
        have hf_mono : MonotoneOn f_lat (Icc (L r'.2) r'.1) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hf_cont
            (fun τ hτ => (hf_d_pos τ (interior_subset hτ)).1.hasDerivWithinAt)
            (fun τ hτ => (hf_d_pos τ (interior_subset hτ)).2.le)
        have hf_L0 : f_lat (L r'.2) = 0 := by
          obtain ⟨_, _, hlat_r'⟩ := hoff_tip_lat r'.2 hr'2_S.1 hr'2_S.2
          dsimp only [f_lat]; linarith only [hlat_r']
        have hf_ge0 : 0 ≤ f_lat r'.1 := by
          rw [← hf_L0]
          exact hf_mono ⟨le_rfl, hle_L⟩ ⟨hle_L, le_rfl⟩ hle_L
        have hf_neg : f_lat r'.1 < 0 := by
          dsimp only [f_lat]
          change (patchPos4 A.Z r') 0 + ‖spatialPart4 (patchPos4 A.Z r')‖ < 0
          rw [hEr']; linarith [hq'_full.2.2]
        linarith only [hf_ge0, hf_neg]
      have hr'_full : r' ∈ patchFullDomain R A.a A.𝒟_open A.Z :=
        ⟨hr'1_pos, hr'2_S.1, hr'1_lt_L⟩
      change r' = patchGlobalInv4 R A.a A.𝒟_open A.Z q'
      rw [← hEr', hleft_glob r' hr'_full]
  have hsemi_inj : Set.InjOn (patchPos4 A.Z) 𝒟_semi := by
    intro p₁ hp₁ p₂ hp₂ heq
    let q := patchPos4 A.Z p₁
    have hq_semi : q ∈ semiClosedCone4 A.a := hsemi_maps hp₁
    obtain ⟨W₁, hW₁_open, hq_W₁, g₁, hg₁_cont, hg₁_p₁, hg₁_eq⟩ := hloc_inv_on_open p₁ hp₁
    obtain ⟨W₂, hW₂_open, hq_W₂, g₂, hg₂_cont, hg₂_p₂, hg₂_eq⟩ := hloc_inv_on_open p₂ hp₂
    rw [← heq] at hq_W₂ hg₂_p₂
    let q_seq : ℕ → SpacetimePt4 :=
      fun n => mkSpacetimePt4 (q 0) ((1 - 1 / ((n : ℝ) + 2)) • spatialPart4 q)
    have hq_seq_full : ∀ n : ℕ, q_seq n ∈ fullOpenCone4 A.a := by
      intro n
      have hden_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h1 : 0 < 1 - 1 / ((n : ℝ) + 2) := by
        have hlt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hden_pos).mpr (by linarith)
        linarith
      have h2 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
        have hpos : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one hden_pos
        linarith
      refine ⟨by dsimp only [q_seq]; rw [mkSpacetimePt4_zero]; exact hq_semi.1,
              by dsimp only [q_seq]; rw [mkSpacetimePt4_zero]; exact hq_semi.2.1, ?_⟩
      dsimp only [q_seq]
      rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4, norm_smul, Real.norm_of_nonneg h1.le]
      calc (1 - 1 / ((n : ℝ) + 2)) * ‖spatialPart4 q‖
          ≤ (1 - 1 / ((n : ℝ) + 2)) * (-q 0) := mul_le_mul_of_nonneg_left hq_semi.2.2 h1.le
        _ < 1 * (-q 0) := mul_lt_mul_of_pos_right h2 (neg_pos.mpr hq_semi.2.1)
        _ = -q 0 := one_mul _
    have hq_seq_tend : Filter.Tendsto q_seq Filter.atTop (nhds q) := by
      have hinv : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      have hc : Filter.Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 1) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
      have hfn : q_seq = fun n : ℕ =>
          (q 0) • basisE4 0 + (1 - 1 / ((n : ℝ) + 2)) • mkSpacetimePt4 0 (spatialPart4 q) := by
        funext n; dsimp only [q_seq]
        rw [mkSpacetimePt4_linear_decomp, mkSpacetimePt4_zero_smul]
      rw [hfn]
      have ht := (hc.smul_const (mkSpacetimePt4 0 (spatialPart4 q))).const_add ((q 0) • basisE4 0)
      rw [one_smul, ← mkSpacetimePt4_linear_decomp, mkSpacetimePt4_reconstruct] at ht
      exact ht
    have ht1 : Filter.Tendsto (g₁ ∘ q_seq) Filter.atTop (nhds p₁) := by
      rw [← hg₁_p₁]
      exact (hg₁_cont.continuousAt (hW₁_open.mem_nhds hq_W₁)).tendsto.comp hq_seq_tend
    have ht2 : Filter.Tendsto (g₂ ∘ q_seq) Filter.atTop (nhds p₂) := by
      rw [← hg₂_p₂]
      exact (hg₂_cont.continuousAt (hW₂_open.mem_nhds hq_W₂)).tendsto.comp hq_seq_tend
    have hev_eq : (g₁ ∘ q_seq) =ᶠ[Filter.atTop] (g₂ ∘ q_seq) := by
      filter_upwards [hq_seq_tend.eventually (hW₁_open.mem_nhds hq_W₁),
        hq_seq_tend.eventually (hW₂_open.mem_nhds hq_W₂)] with n hn₁ hn₂
      dsimp only [Function.comp]
      rw [hg₁_eq (q_seq n) ⟨hn₁, hq_seq_full n⟩, hg₂_eq (q_seq n) ⟨hn₂, hq_seq_full n⟩]
    exact tendsto_nhds_unique ht1 (ht2.congr' hev_eq.symm)
  have hsemi_bij : Set.BijOn (patchPos4 A.Z) 𝒟_semi (semiClosedCone4 A.a) :=
    ⟨hsemi_maps, hsemi_inj, hsemi_surj⟩
  -- 4. Properties of `E_semi` and `patchNormalFrame4` / `U`.
  have hleft_semi : ∀ p ∈ 𝒟_semi, E_semi (patchPos4 A.Z p) = p := by
    intro p hp
    have hex : ∃ p' ∈ 𝒟_semi, patchPos4 A.Z p' = patchPos4 A.Z p := ⟨p, hp, rfl⟩
    have hpos := Function.invFunOn_pos hex
    exact hsemi_inj hpos.1 hp hpos.2
  have hmaps_semi : Set.MapsTo E_semi (semiClosedCone4 A.a) 𝒟_semi := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := hsemi_surj hq
    rwa [hleft_semi p hp]
  have hright_semi : ∀ q ∈ semiClosedCone4 A.a, patchPos4 A.Z (E_semi q) = q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := hsemi_surj hq
    rw [hleft_semi p hp]
  have hbij_inv_semi : Set.BijOn E_semi (semiClosedCone4 A.a) 𝒟_semi := by
    refine ⟨hmaps_semi, ?_, ?_⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      rw [← hright_semi q₁ hq₁, ← hright_semi q₂ hq₂, heq]
    · intro p hp
      exact ⟨patchPos4 A.Z p, hsemi_maps hp, hleft_semi p hp⟩
  have heq_on_full : ∀ q ∈ fullOpenCone4 A.a,
      E_semi q = patchGlobalInv4 R A.a A.𝒟_open A.Z q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := hfull_bij.surjOn hq
    rw [hleft_semi p (hfull_sub_semi hp), hleft_glob p hp]
  -- Continuity of `E_semi` on `semiClosedCone4 A.a` via sequential compactness from properness.
  have hEsemi_cont : ContinuousOn E_semi (semiClosedCone4 A.a) := by
    intro q₀ hq₀
    rw [Metric.continuousWithinAt_iff]
    intro ε₀ hε₀_pos
    by_contra hnot_δ
    push Not at hnot_δ
    have hex_seq : ∀ n : ℕ, ∃ q' ∈ semiClosedCone4 A.a,
        dist q' q₀ < 1 / ((n : ℝ) + 1) ∧ ε₀ ≤ dist (E_semi q') (E_semi q₀) :=
      fun n => hnot_δ (1 / ((n : ℝ) + 1)) (by positivity)
    choose q_seq hq_mem hq_dist hq_far using hex_seq
    have hq_tend : Filter.Tendsto q_seq Filter.atTop (nhds q₀) := by
      rw [Metric.tendsto_atTop]
      intro ε hε_pos
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε_pos
      refine ⟨N, fun n hn => lt_trans (hq_dist n) ?_⟩
      exact (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN
    let K_seq : Set SpacetimePt4 := insert q₀ (Set.range q_seq)
    have hK_comp : IsCompact K_seq := hq_tend.isCompact_insert_range
    have hK_sub : K_seq ⊆ semiClosedCone4 A.a := by
      rintro x (rfl | ⟨n, rfl⟩)
      · exact hq₀
      · exact hq_mem n
    have hSK_comp := patchPos4_proper_on_semiClosedCone4 dev hR hΛ W A
      htip_tend0 hoff_tip_lat hK_comp hK_sub
    have hp_SK : ∀ n : ℕ, E_semi (q_seq n) ∈ 𝒟_semi ∩ (patchPos4 A.Z) ⁻¹' K_seq := fun n =>
      ⟨hmaps_semi (hq_mem n), by
        change patchPos4 A.Z (E_semi (q_seq n)) ∈ K_seq
        rw [hright_semi (q_seq n) (hq_mem n)]
        exact Or.inr ⟨n, rfl⟩⟩
    obtain ⟨p_lim, hp_lim_SK, φ, hφ_mono, hφ_tend⟩ := hSK_comp.isSeqCompact hp_SK
    have hcont_lim : ContinuousAt (patchPos4 A.Z) p_lim :=
      hpos_cd.continuousOn.continuousAt (A.h𝒟_open.mem_nhds (hsemi_sub_D hp_lim_SK.1))
    have hE_φ : Filter.Tendsto (fun k => patchPos4 A.Z (E_semi (q_seq (φ k))))
        Filter.atTop (nhds (patchPos4 A.Z p_lim)) :=
      hcont_lim.tendsto.comp hφ_tend
    have hfn_φ : (fun k => patchPos4 A.Z (E_semi (q_seq (φ k)))) = fun k => q_seq (φ k) := by
      funext k; exact hright_semi (q_seq (φ k)) (hq_mem (φ k))
    rw [hfn_φ] at hE_φ
    have hEp_eq : patchPos4 A.Z p_lim = q₀ :=
      tendsto_nhds_unique hE_φ (hq_tend.comp hφ_mono.tendsto_atTop)
    have hp_lim_eq : p_lim = E_semi q₀ := by
      rw [← hEp_eq, hleft_semi p_lim hp_lim_SK.1]
    rw [hp_lim_eq] at hφ_tend
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hφ_tend ε₀ hε₀_pos
    exact lt_irrefl ε₀ (lt_of_le_of_lt (hq_far (φ N₀)) (hN₀ N₀ le_rfl))
  have hframe_reg : ∀ b μ : Fin 4,
      ContinuousOn (fun q => patchNormalFrame4 R A.a A.𝒟_open A.Z y_tip b q μ)
        (semiClosedCone4 A.a) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q => patchNormalFrame4 R A.a A.𝒟_open A.Z y_tip b q μ)
        (fullOpenCone4 A.a) := by
    intro b μ
    refine ⟨(hfr_cd b μ).continuousOn.comp hEsemi_cont (fun q hq => hsemi_sub_D (hmaps_semi hq)), ?_⟩
    have hcd_glob : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q => patchFrame4 A.Z (patchGlobalInv4 R A.a A.𝒟_open A.Z q) b μ)
        (fullOpenCone4 A.a) :=
      (hfr_cd b μ).comp hEinv_cd fun q hq => by
        obtain ⟨p, hp, rfl⟩ := hfull_bij.surjOn hq
        rw [hleft_glob p hp]; exact hfull_sub hp
    exact hcd_glob.congr fun q hq => by
      dsimp only [patchNormalFrame4]
      change patchFrame4 A.Z (E_semi q) b μ = _
      rw [heq_on_full q hq]
  have hframe_pt : ∀ q ∈ semiClosedCone4 A.a,
      (∀ b c : Fin 4,
        dotProduct (patchNormalFrame4 R A.a A.𝒟_open A.Z y_tip b q)
          ((g4 q).mulVec (patchNormalFrame4 R A.a A.𝒟_open A.Z y_tip c q)) =
          minkowskiMetric4 q b c) ∧
      1 ≤ - dotProduct (U q) ((g4 q).mulVec (admObserverVec4 g4 q)) ∧
      - dotProduct (U q) ((g4 q).mulVec (admObserverVec4 g4 q)) ≤
        A.C_boot * (R / (-q 0)) ^ ((1 : ℝ) / 10000) ∧
      Λ⁻¹ ≤ U q 0 := by
    intro q hq
    let p := E_semi q
    have hp_semi : p ∈ 𝒟_semi := hmaps_semi hq
    have hEp : patchPos4 A.Z p = q := hright_semi q hq
    have hp_D : p ∈ A.𝒟_open := hsemi_sub_D hp_semi
    have hadm_p := hsemi_adm p hp_semi
    have hy_cb := Metric.ball_subset_closedBall hp_semi.2.1
    have horth_q : ∀ b c : Fin 4,
        dotProduct (patchNormalFrame4 R A.a A.𝒟_open A.Z y_tip b q)
          ((g4 q).mulVec (patchNormalFrame4 R A.a A.𝒟_open A.Z y_tip c q)) =
          minkowskiMetric4 q b c := by
      intro b c
      have h0 := A.hZ_orth p hp_D b c
      change dotProduct (patchFrame4 A.Z p b)
        ((g4 (patchPos4 A.Z p)).mulVec (patchFrame4 A.Z p c)) =
        minkowskiMetric4 (patchPos4 A.Z p) b c at h0
      rwa [hEp] at h0
    have hrb := A.hray_bounds hy_cb hp_semi.1.le hadm_p.2
    have hb1 := hrb.2.2.2.1
    have hb_le := hrb.2.2.2.2.1
    rw [hEp] at hb1 hb_le
    have hy_adm := A.hball_Y p.2 hy_cb
    have hp0_y := (hinit0 p.2 hy_adm).1
    have hfr0_y := (hinit0 p.2 hy_adm).2.1
    have hz0_pos : (state20Pos (A.Z (0, p.2))) 0 = -A.a := by
      change (patchPos4 A.Z (0, p.2)) 0 = -A.a; rw [hp0_y, mkSpacetimePt4_zero]
    have hz0_vel : state20Frame (A.Z (0, p.2)) 0 =
        admObserverVec4 g4 (state20Pos (A.Z (0, p.2))) := by
      change patchFrame4 A.Z (0, p.2) 0 = admObserverVec4 g4 (patchPos4 A.Z (0, p.2))
      rw [hp0_y, hfr0_y 0, initLorentzFrame4_zero]
    have hb_all := geodesicFrameSpray20_bU_bounds dev hR hΛ W.toShrinkingVacuumEndWindow4
      A.ha_pos A.ha_le_R hp_semi.1.le hz0_pos hz0_vel
      (fun τ hτ => (hadm_p.2 τ hτ).2)
      (fun τ hτ => (A.hZ_ode (τ, p.2) (hadm_p.2 τ hτ).1).hasDerivWithinAt)
    have hU0_ge : Λ⁻¹ ≤ U q 0 := (hb_all p.1 ⟨hp_semi.1.le, le_rfl⟩).2.2.2.1
    exact ⟨horth_q, hb1, hb_le, hU0_ge⟩
  have hU_deform : ∀ q ∈ fullOpenCone4 A.a,
      unitObserverDeformationNorm4 g4 U q ≤ (8 * Λ * A.a)⁻¹ := by
    intro q hq
    let p := E_semi q
    have hq_semi : q ∈ semiClosedCone4 A.a := fullOpenCone4_subset_semiClosedCone4 A.a hq
    have hp_full : p ∈ patchFullDomain R A.a A.𝒟_open A.Z := by
      dsimp only [p]; rw [heq_on_full q hq]
      obtain ⟨p', hp', rfl⟩ := hfull_bij.surjOn hq
      rwa [hleft_glob p' hp']
    have hEp : patchPos4 A.Z p = q := hright_semi q hq_semi
    have hf := (hfull_iff p).mp hp_full
    have hU_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun r => U r μ) (patchPos4 A.Z (p.1, p.2)) := by
      change ∀ μ : Fin 4, DifferentiableAt ℝ (fun r => U r μ) (patchPos4 A.Z p)
      rw [hEp]
      intro μ
      exact ((hframe_reg 0 μ).2.contDiffAt
        ((isOpen_fullOpenCone4 A.a).mem_nhds hq)).differentiableAt (by simp)
    have hev_comp : (fun r => U (patchPos4 A.Z r)) =ᶠ[nhds (p.1, p.2)]
        (fun r => patchFrame4 A.Z r 0) := by
      change (fun r => U (patchPos4 A.Z r)) =ᶠ[nhds p] (fun r => patchFrame4 A.Z r 0)
      filter_upwards [hfull_open.mem_nhds hp_full] with r hr_full
      dsimp only [U, patchNormalVec4, patchNormalFrame4]
      change patchFrame4 A.Z (E_semi (patchPos4 A.Z r)) 0 = _
      rw [hleft_semi r (hfull_sub_semi hr_full)]
    have hbd := (A.hray_bounds hf.2.1 hf.1.le hf.2.2.1.2).2.2.2.2.2.2.2.2.2.2.2.2
      hU_diff hev_comp
    change unitObserverDeformationNorm4 g4 U (patchPos4 A.Z p) ≤ (8 * Λ * A.a)⁻¹ at hbd
    rwa [hEp] at hbd
  exact ⟨hsemi_sub_D, hsemi_bij, hbij_inv_semi, hleft_semi, hright_semi, heq_on_full,
    hEsemi_cont, hframe_reg, hframe_pt, hU_deform⟩

/-! ### 4A.2. `G_U`-Adapted Ranked Curvature Currents and Integrated Grönwall Step -/

/-- Squared `G_U` norm `|∇^j Rm(q)|_{G_{U(q)}}²` of the `j`-th covariant derivative of Riemann
curvature with respect to an arbitrary observer field `U`. -/
def curvUNormSq4 (g4 : Sym2Field4) (U : SpacetimePt4 → Fin 4 → ℝ)
    (j : ℕ) (q : SpacetimePt4) : ℝ :=
  genObserverNormSq4 g4 q (U q) (iteratedCovRiemannGen4 g4 j q)

/-- `G_U` norm `|∇^j Rm(q)|_{G_{U(q)}}` of `∇^j Rm(q)`. -/
def curvUNorm4 (g4 : Sym2Field4) (U : SpacetimePt4 → Fin 4 → ℝ)
    (j : ℕ) (q : SpacetimePt4) : ℝ :=
  genObserverNorm4 g4 q (U q) (iteratedCovRiemannGen4 g4 j q)

/-- Densitized `0`-component `√(-det g(q)) * J_U^{(j), 0}(q)` of the `G_U`-adapted ranked
Maxwell–Bianchi current on constant-`t` slices. -/
def curvUFluxDensity4 (g4 : Sym2Field4) (U : SpacetimePt4 → Fin 4 → ℝ)
    (j : ℕ) (q : SpacetimePt4) : ℝ :=
  Real.sqrt (- (g4 q).det) * rankedCurvCurrent4 g4 U j q 0

/-- Slice supremum `v_j(t) = sup_{‖x‖ ≤ -t} |∇^j Rm(t, x)|_{G_U}`. -/
def sliceCurvUMax4 (g4 : Sym2Field4) (U : SpacetimePt4 → Fin 4 → ℝ)
    (j : ℕ) (t : ℝ) : ℝ :=
  sSup ((fun x : Vec3 => curvUNorm4 g4 U j (mkSpacetimePt4 t x)) '' Metric.closedBall 0 (-t))

/-- Slice flux integral `z_j(t)² = ∫_{‖x‖ ≤ -t} √(-det g(t, x)) J_U^{(j), 0}(t, x) dx`. -/
def sliceCurvUFluxSq4 (g4 : Sym2Field4) (U : SpacetimePt4 → Fin 4 → ℝ)
    (j : ℕ) (t : ℝ) : ℝ :=
  ∫ x in Metric.closedBall (0 : Vec3) (-t), curvUFluxDensity4 g4 U j (mkSpacetimePt4 t x)

/-- Square-root slice flux `z_j(t) = √(sliceCurvUFluxSq4 g4 U j t)`. -/
def sliceCurvUFlux4 (g4 : Sym2Field4) (U : SpacetimePt4 → Fin 4 → ℝ)
    (j : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (sliceCurvUFluxSq4 g4 U j t)

/-- **Regularity, Two-Observer Coercivity, Lateral Outflow, and Slice Continuity of `G_U` Fluxes**:
For `U = patchNormalVec4 R A.a A.𝒟_open A.Z y_tip` and every rank `j : ℕ`:
1. `curvUNormSq4 g4 U j`, `curvUNorm4 g4 U j`, and the densitized current components
   `q ↦ √(-det g(q)) * J_U^{(j), λ}(q)` are continuous on `semiClosedCone4 A.a`, and
   `curvUNormSq4 g4 U j` and the densitized current components are `C^∞` on `fullOpenCone4 A.a`.
2. On `semiClosedCone4 A.a`, `U` is unit timelike, `curvUFluxDensity4` satisfies the two-sided
   coercivity bound with tilt factor `B_q = A.C_boot * (R / (-q 0)) ^ (1 / 10000)`, and the
   lateral flux across `‖x‖ = -t` (`t ∈ (-A.a, 0)`) is nonnegative.
3. On any closed subinterval `[t₁, t₂] ⊂ (-A.a, 0)`, `sliceCurvUFluxSq4 g4 U j` is continuous
   and nonnegative. -/
lemma curvU_regularity_and_flux_bounds {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4)
    {y_tip : Vec3}
    (htip_tend0 : Filter.Tendsto (fun s => patchPos4 A.Z (s, y_tip))
      (nhdsWithin (patchStopTime R A.𝒟_open A.Z y_tip)
        (Iio (patchStopTime R A.𝒟_open A.Z y_tip)))
      (nhds (0 : SpacetimePt4)))
    (hoff_tip_lat : ∀ y ∈ Metric.ball (0 : Vec3) A.a, y ≠ y_tip →
      (patchStopTime R A.𝒟_open A.Z y, y) ∈ A.𝒟_open ∧
      patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y) ∈ shrinkingCone4 R ∧
      ‖spatialPart4 (patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y))‖ =
        -(patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y)) 0)
    (j : ℕ) :
    let g4 := dev.pullbackMetric Φ
    let U := patchNormalVec4 R A.a A.𝒟_open A.Z y_tip
    (semiClosedCone4 A.a ⊆ shrinkingCone4 R ∧
      semiClosedCone4 A.a ⊆ windowAdmOpen4 W.toShrinkingVacuumEndWindow4) ∧
    (ContinuousOn (curvUNormSq4 g4 U j) (semiClosedCone4 A.a) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (curvUNormSq4 g4 U j) (fullOpenCone4 A.a) ∧
      ContinuousOn (curvUNorm4 g4 U j) (semiClosedCone4 A.a)) ∧
    (∀ lam : Fin 4,
      ContinuousOn (fun q => Real.sqrt (- (g4 q).det) * rankedCurvCurrent4 g4 U j q lam)
        (semiClosedCone4 A.a) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Real.sqrt (- (g4 q).det) * rankedCurvCurrent4 g4 U j q lam)
        (fullOpenCone4 A.a)) ∧
    (∀ q ∈ semiClosedCone4 A.a,
      let B_q := A.C_boot * (R / (-q 0)) ^ ((1 : ℝ) / 10000)
      dotProduct (U q) ((g4 q).mulVec (U q)) = -1 ∧
      0 ≤ curvUNormSq4 g4 U j q ∧
      (curvUNorm4 g4 U j q) ^ 2 = curvUNormSq4 g4 U j q ∧
      ((8 * B_q)⁻¹) * sliceSpatialDensity4 g4 q * curvUNormSq4 g4 U j q ≤
        curvUFluxDensity4 g4 U j q ∧
      curvUFluxDensity4 g4 U j q ≤
        (B_q / 2) * sliceSpatialDensity4 g4 q * curvUNormSq4 g4 U j q ∧
      0 ≤ curvUFluxDensity4 g4 U j q) ∧
    (∀ t ∈ Ioo (-A.a) (0 : ℝ), ∀ om : Metric.sphere (0 : Vec3) 1,
      let q := mkSpacetimePt4 t ((-t) • (om : Vec3))
      0 ≤ Real.sqrt (- (g4 q).det) *
        (rankedCurvCurrent4 g4 U j q 0 +
          ∑ i : Fin 3, (om : Vec3) i * rankedCurvCurrent4 g4 U j q (spatialIdx4 i))) ∧
    (∀ t₁ t₂ : ℝ, -A.a < t₁ → t₁ ≤ t₂ → t₂ < 0 →
      ContinuousOn (sliceCurvUFluxSq4 g4 U j) (Icc t₁ t₂)) ∧
    (∀ t ∈ Ioo (-A.a) (0 : ℝ),
      0 ≤ sliceCurvUFluxSq4 g4 U j t ∧
      (sliceCurvUFlux4 g4 U j t) ^ 2 = sliceCurvUFluxSq4 g4 U j t) := by
  intro g4 U
  obtain ⟨_, _, _, _, _, _, _, hframe_reg, hframe_pt, _⟩ :=
    patchSemiInv4_and_normalVec_props dev hR hΛ W A htip_tend0 hoff_tip_lat
  obtain ⟨hU_adm, hcone_sub, hvac, hg4_cd, _, _, hpt_adm⟩ :=
    windowAdmOpen4_props dev W.toShrinkingVacuumEndWindow4
  have hsemi_cone : semiClosedCone4 A.a ⊆ shrinkingCone4 R := fun q hq =>
    ⟨by linarith [A.ha_le_R, hq.1], hq.2.1, hq.2.2⟩
  have hsemi_adm : semiClosedCone4 A.a ⊆ windowAdmOpen4 W.toShrinkingVacuumEndWindow4 :=
    fun q hq => hcone_sub (hsemi_cone hq)
  have hfull_adm : fullOpenCone4 A.a ⊆ windowAdmOpen4 W.toShrinkingVacuumEndWindow4 :=
    fun q hq => hsemi_adm (fullOpenCone4_subset_semiClosedCone4 A.a hq)
  have hU_cont : ∀ μ : Fin 4, ContinuousOn (fun q => U q μ) (semiClosedCone4 A.a) :=
    fun μ => (hframe_reg 0 μ).1
  have hU_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => U q μ) (fullOpenCone4 A.a) :=
    fun μ => (hframe_reg 0 μ).2
  have hginv_cd : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (g4 p)⁻¹ α β)
      (windowAdmOpen4 W.toShrinkingVacuumEndWindow4) :=
    contDiffOn_inv_matrix4 hg4_cd fun p hp => ne_of_lt (hvac.lorentzian.det_neg p hp)
  have hGUinv_cont : ∀ α β : Fin 4,
      ContinuousOn (fun q => unitObserverInv4 g4 q (U q) α β) (semiClosedCone4 A.a) := by
    intro α β
    change ContinuousOn (fun q => (g4 q)⁻¹ α β + 2 * U q α * U q β) (semiClosedCone4 A.a)
    exact ((hginv_cd α β).continuousOn.mono hsemi_adm).add
      ((continuousOn_const.mul (hU_cont α)).mul (hU_cont β))
  have hGUinv_cd : ∀ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q => unitObserverInv4 g4 q (U q) α β) (fullOpenCone4 A.a) := by
    intro α β
    change ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (g4 q)⁻¹ α β + 2 * U q α * U q β) (fullOpenCone4 A.a)
    exact ((hginv_cd α β).mono hfull_adm).add
      ((contDiffOn_const.mul (hU_cd α)).mul (hU_cd β))
  have hFj_cd : ∀ I : Fin ((j + 2) + 2) → Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => iteratedCovRiemannGen4 g4 j p I)
        (windowAdmOpen4 W.toShrinkingVacuumEndWindow4) := by
    intro I
    rw [contDiffOn_infty]
    intro m
    exact contDiffOn_iteratedCovRiemannGen4 hU_adm hvac.lorentzian j m
      (fun a b => (hg4_cd a b).of_le (by simp)) I
  have hinner_reg : ∀ (r : ℕ) (F G : GenTensorField4 r),
      (∀ I : Fin r → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => F p I)
        (windowAdmOpen4 W.toShrinkingVacuumEndWindow4)) →
      (∀ I : Fin r → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => G p I)
        (windowAdmOpen4 W.toShrinkingVacuumEndWindow4)) →
      ContinuousOn (fun q => genObserverInner4 g4 q (U q) (F q) (G q)) (semiClosedCone4 A.a) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q => genObserverInner4 g4 q (U q) (F q) (G q))
        (fullOpenCone4 A.a) := by
    intro r
    induction r with
    | zero =>
        intro F G hF hG
        change ContinuousOn (fun q => F q Fin.elim0 * G q Fin.elim0) (semiClosedCone4 A.a) ∧
          ContDiffOn ℝ (⊤ : ℕ∞) (fun q => F q Fin.elim0 * G q Fin.elim0) (fullOpenCone4 A.a)
        exact ⟨((hF Fin.elim0).continuousOn.mono hsemi_adm).mul
            ((hG Fin.elim0).continuousOn.mono hsemi_adm),
          ((hF Fin.elim0).mono hfull_adm).mul ((hG Fin.elim0).mono hfull_adm)⟩
    | succ r ih =>
        intro F G hF hG
        simp only [genObserverInner4_succ]
        refine ⟨continuousOn_finsetSum _ fun α _ => continuousOn_finsetSum _ fun α' _ =>
            (hGUinv_cont α α').mul (ih (fun p J => F p (Fin.cons α J))
              (fun p J' => G p (Fin.cons α' J'))
              (fun J => hF (Fin.cons α J)) (fun J' => hG (Fin.cons α' J'))).1,
          ContDiffOn.sum fun α _ => ContDiffOn.sum fun α' _ =>
            (hGUinv_cd α α').mul (ih (fun p J => F p (Fin.cons α J))
              (fun p J' => G p (Fin.cons α' J'))
              (fun J => hF (Fin.cons α J)) (fun J' => hG (Fin.cons α' J'))).2⟩
  have hS_reg := hinner_reg ((j + 2) + 2)
    (iteratedCovRiemannGen4 g4 j) (iteratedCovRiemannGen4 g4 j) hFj_cd hFj_cd
  have hnorm_cont : ContinuousOn (curvUNorm4 g4 U j) (semiClosedCone4 A.a) :=
    hS_reg.1.sqrt
  have hsqrt_det_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => Real.sqrt (- (g4 p).det))
      (windowAdmOpen4 W.toShrinkingVacuumEndWindow4) := by
    have hdet4_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => - (g4 p).det)
        (windowAdmOpen4 W.toShrinkingVacuumEndWindow4) := by
      have h1 : (fun p : SpacetimePt4 => (g4 p).det) =
          fun p => ∑ σ : Equiv.Perm (Fin 4),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin 4, g4 p (σ k) k := by
        ext p; rw [Matrix.det_apply]
        exact Finset.sum_congr rfl fun σ _ => by rw [Units.smul_def, zsmul_eq_mul]
      rw [show (fun p => - (g4 p).det) = fun p => - ((fun q => (g4 q).det) p) from rfl, h1]
      refine (ContDiffOn.sum fun σ _ => contDiffOn_const.mul ?_).neg
      have hprod : ∀ s : Finset (Fin 4),
          ContDiffOn ℝ (⊤ : ℕ∞) (fun p => ∏ k ∈ s, g4 p (σ k) k)
            (windowAdmOpen4 W.toShrinkingVacuumEndWindow4) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa only [Finset.prod_empty] using contDiffOn_const
        | @insert a s ha ih =>
            have hfn : (fun p => ∏ k ∈ insert a s, g4 p (σ k) k) =
                fun p => g4 p (σ a) a * ∏ k ∈ s, g4 p (σ k) k := by
              funext p; exact Finset.prod_insert ha
            rw [hfn]
            exact (hg4_cd (σ a) a).mul ih
      exact hprod Finset.univ
    exact hdet4_cd.sqrt fun p hp => ne_of_gt (neg_pos.mpr (hvac.lorentzian.det_neg p hp))
  have hstress_reg : ∀ (m : ℕ) (F G : GenTensorField4 (m + 2)),
      (∀ I : Fin (m + 2) → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => F p I)
        (windowAdmOpen4 W.toShrinkingVacuumEndWindow4)) →
      (∀ I : Fin (m + 2) → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => G p I)
        (windowAdmOpen4 W.toShrinkingVacuumEndWindow4)) →
      ∀ (a b : Fin 4),
        ContinuousOn (fun q => rankedMaxwellStress4 g4 q (U q) (F q) (G q) a b)
          (semiClosedCone4 A.a) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (fun q => rankedMaxwellStress4 g4 q (U q) (F q) (G q) a b)
          (fullOpenCone4 A.a) := by
    intro m
    induction m with
    | zero =>
        intro F G hF hG a b
        have hcd_adm : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun p => maxwellStress4 g4 p
              (fun μ ν => F p ![μ, ν]) (fun μ ν => G p ![μ, ν]) a b)
            (windowAdmOpen4 W.toShrinkingVacuumEndWindow4) := by
          unfold maxwellStress4
          refine (contDiffOn_const.mul (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
            ContDiffOn.sum fun σ _ =>
              (((hginv_cd a μ).mul (hginv_cd ν σ)).mul
                (((hF ![μ, ν]).mul (hG ![b, σ])).add ((hG ![μ, ν]).mul (hF ![b, σ])))))).sub ?_
          refine contDiffOn_const.mul (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
            ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
              ((((hginv_cd μ α).mul (hginv_cd ν β)).mul (hF ![μ, ν])).mul (hG ![α, β])))
        change ContinuousOn
            (fun q => maxwellStress4 g4 q
              (fun μ ν => F q ![μ, ν]) (fun μ ν => G q ![μ, ν]) a b)
            (semiClosedCone4 A.a) ∧
          ContDiffOn ℝ (⊤ : ℕ∞)
            (fun q => maxwellStress4 g4 q
              (fun μ ν => F q ![μ, ν]) (fun μ ν => G q ![μ, ν]) a b)
            (fullOpenCone4 A.a)
        exact ⟨hcd_adm.continuousOn.mono hsemi_adm, hcd_adm.mono hfull_adm⟩
    | succ m ih =>
        intro F G hF hG a b
        unfold rankedMaxwellStress4
        refine ⟨continuousOn_finsetSum _ fun α _ => continuousOn_finsetSum _ fun α' _ =>
            (hGUinv_cont α α').mul (ih (fun p J => F p (Fin.cons α J))
              (fun p J' => G p (Fin.cons α' J'))
              (fun J => hF (Fin.cons α J)) (fun J' => hG (Fin.cons α' J')) a b).1,
          ContDiffOn.sum fun α _ => ContDiffOn.sum fun α' _ =>
            (hGUinv_cd α α').mul (ih (fun p J => F p (Fin.cons α J))
              (fun p J' => G p (Fin.cons α' J'))
              (fun J => hF (Fin.cons α J)) (fun J' => hG (Fin.cons α' J')) a b).2⟩
  have hJ_reg : ∀ lam : Fin 4,
      ContinuousOn (fun q => Real.sqrt (- (g4 q).det) * rankedCurvCurrent4 g4 U j q lam)
        (semiClosedCone4 A.a) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Real.sqrt (- (g4 q).det) * rankedCurvCurrent4 g4 U j q lam)
        (fullOpenCone4 A.a) := by
    intro lam
    have hst := fun ρ => hstress_reg (j + 2)
      (iteratedCovRiemannGen4 g4 j) (iteratedCovRiemannGen4 g4 j) hFj_cd hFj_cd lam ρ
    refine ⟨(hsqrt_det_cd.continuousOn.mono hsemi_adm).mul ?_,
      (hsqrt_det_cd.mono hfull_adm).mul ?_⟩
    · unfold rankedCurvCurrent4 rankedMaxwellCurrent4
      exact (continuousOn_finsetSum _ fun ρ _ => (hU_cont ρ).mul (hst ρ).1).neg
    · unfold rankedCurvCurrent4 rankedMaxwellCurrent4
      exact (ContDiffOn.sum fun ρ _ => (hU_cd ρ).mul (hst ρ).2).neg
  have hpt_coerc : ∀ q ∈ semiClosedCone4 A.a,
      let B_q := A.C_boot * (R / (-q 0)) ^ ((1 : ℝ) / 10000)
      dotProduct (U q) ((g4 q).mulVec (U q)) = -1 ∧
      0 ≤ curvUNormSq4 g4 U j q ∧
      (curvUNorm4 g4 U j q) ^ 2 = curvUNormSq4 g4 U j q ∧
      ((8 * B_q)⁻¹) * sliceSpatialDensity4 g4 q * curvUNormSq4 g4 U j q ≤
        curvUFluxDensity4 g4 U j q ∧
      curvUFluxDensity4 g4 U j q ≤
        (B_q / 2) * sliceSpatialDensity4 g4 q * curvUNormSq4 g4 U j q ∧
      0 ≤ curvUFluxDensity4 g4 U j q := by
    intro q hq B_q
    have hq_adm : q ∈ windowAdmOpen4 W.toShrinkingVacuumEndWindow4 := hsemi_adm hq
    obtain ⟨horth, hb1, hb_le, _⟩ := hframe_pt q hq
    have hU_unit : dotProduct (U q) ((g4 q).mulVec (U q)) = -1 := by
      have h00 := horth 0 0
      change dotProduct (U q) ((g4 q).mulVec (U q)) = minkowskiMetric4 q 0 0 at h00
      simpa only [minkowskiMetric4, Matrix.diagonal_apply_eq, ↓reduceIte] using h00
    obtain ⟨hn_pos, hT_unit, hsqrt_det⟩ := hpt_adm q hq_adm
    have hS_nn : 0 ≤ curvUNormSq4 g4 U j q :=
      genObserverNormSq4_nonneg hvac.lorentzian hq_adm hU_unit (iteratedCovRiemannGen4 g4 j q)
    have hnorm_sq : (curvUNorm4 g4 U j q) ^ 2 = curvUNormSq4 g4 U j q :=
      Real.sq_sqrt hS_nn
    let b : ℝ := - dotProduct (U q) ((g4 q).mulVec (admObserverVec4 g4 q))
    have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb1
    have hB_pos : 0 < B_q := lt_of_lt_of_le hb_pos hb_le
    obtain ⟨hfl_low, hfl_hi⟩ := rankedCurvCurrent4_two_observer_flux_bounds
      hvac.lorentzian hq_adm hU_unit hT_unit hb_pos j
    have hcovec := (admObserverCovec4_eq_and_unit g4 q (hvac.lorentzian.symm q hq_adm)
      hq_adm.2 hn_pos).1
    have hJT_eq : - dotProduct (rankedCurvCurrent4 g4 U j q)
        ((g4 q).mulVec (admObserverVec4 g4 q)) =
        admLapse4 g4 q * rankedCurvCurrent4 g4 U j q 0 := by
      have hmv : (g4 q).mulVec (admObserverVec4 g4 q) = admObserverCovec4 g4 q := rfl
      rw [hmv]
      simp only [dotProduct, Fin.sum_univ_four, hcovec, ↓reduceIte]
      norm_num
      ring
    have hdens_eq : curvUFluxDensity4 g4 U j q =
        sliceSpatialDensity4 g4 q *
          (- dotProduct (rankedCurvCurrent4 g4 U j q)
            ((g4 q).mulVec (admObserverVec4 g4 q))) := by
      unfold curvUFluxDensity4
      rw [hsqrt_det, hJT_eq]; ring
    have hb_le' : b ≤ B_q := hb_le
    have hinv_le : (8 * B_q)⁻¹ ≤ (8 * b)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith only [hb_le'])
    have hhalf_le : b / 2 ≤ B_q / 2 := by linarith only [hb_le']
    have hsd_nn : 0 ≤ sliceSpatialDensity4 g4 q := Real.sqrt_nonneg _
    have hlow : ((8 * B_q)⁻¹) * sliceSpatialDensity4 g4 q * curvUNormSq4 g4 U j q ≤
        curvUFluxDensity4 g4 U j q := by
      rw [hdens_eq]
      have h1 : (8 * B_q)⁻¹ * curvUNormSq4 g4 U j q ≤
          - dotProduct (rankedCurvCurrent4 g4 U j q)
            ((g4 q).mulVec (admObserverVec4 g4 q)) :=
        le_trans (mul_le_mul_of_nonneg_right hinv_le hS_nn) hfl_low
      calc ((8 * B_q)⁻¹) * sliceSpatialDensity4 g4 q * curvUNormSq4 g4 U j q
          = sliceSpatialDensity4 g4 q * ((8 * B_q)⁻¹ * curvUNormSq4 g4 U j q) := by ring
        _ ≤ sliceSpatialDensity4 g4 q *
            (- dotProduct (rankedCurvCurrent4 g4 U j q)
              ((g4 q).mulVec (admObserverVec4 g4 q))) :=
            mul_le_mul_of_nonneg_left h1 hsd_nn
    have hhi : curvUFluxDensity4 g4 U j q ≤
        (B_q / 2) * sliceSpatialDensity4 g4 q * curvUNormSq4 g4 U j q := by
      rw [hdens_eq]
      have h1 : - dotProduct (rankedCurvCurrent4 g4 U j q)
            ((g4 q).mulVec (admObserverVec4 g4 q)) ≤
          (B_q / 2) * curvUNormSq4 g4 U j q :=
        le_trans hfl_hi (mul_le_mul_of_nonneg_right hhalf_le hS_nn)
      calc sliceSpatialDensity4 g4 q *
            (- dotProduct (rankedCurvCurrent4 g4 U j q)
              ((g4 q).mulVec (admObserverVec4 g4 q)))
          ≤ sliceSpatialDensity4 g4 q * ((B_q / 2) * curvUNormSq4 g4 U j q) :=
            mul_le_mul_of_nonneg_left h1 hsd_nn
        _ = (B_q / 2) * sliceSpatialDensity4 g4 q * curvUNormSq4 g4 U j q := by ring
    have hfl_nn : 0 ≤ curvUFluxDensity4 g4 U j q :=
      le_trans (mul_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity)) hsd_nn) hS_nn) hlow
    exact ⟨hU_unit, hS_nn, hnorm_sq, hlow, hhi, hfl_nn⟩
  have hlat_out : ∀ t ∈ Ioo (-A.a) (0 : ℝ), ∀ om : Metric.sphere (0 : Vec3) 1,
      let q := mkSpacetimePt4 t ((-t) • (om : Vec3))
      0 ≤ Real.sqrt (- (g4 q).det) *
        (rankedCurvCurrent4 g4 U j q 0 +
          ∑ i : Fin 3, (om : Vec3) i * rankedCurvCurrent4 g4 U j q (spatialIdx4 i)) := by
    intro t ht om q
    have hτ_pos : 0 < -t := neg_pos.mpr ht.2
    have hom1 : ‖(om : Vec3)‖ = 1 := by simp
    have hlat : ‖spatialPart4 q‖ = -q 0 := by
      dsimp only [q]
      rw [spatialPart4_mkSpacetimePt4, mkSpacetimePt4_zero, norm_smul,
        Real.norm_of_nonneg hτ_pos.le, hom1, mul_one]
    have hq_semi : q ∈ semiClosedCone4 A.a :=
      ⟨by simpa only [q, mkSpacetimePt4_zero] using ht.1,
        by simpa only [q, mkSpacetimePt4_zero] using ht.2, le_of_eq hlat⟩
    have hq_cone : q ∈ shrinkingCone4 R := hsemi_cone hq_semi
    have hq_adm : q ∈ windowAdmOpen4 W.toShrinkingVacuumEndWindow4 := hsemi_adm hq_semi
    have hU_unit := (hpt_coerc q hq_semi).1
    have hfl_nn := (hpt_coerc q hq_semi).2.2.2.2.2
    obtain ⟨hcausal_rel, _⟩ := rankedCurvCurrent4_energy_and_causal
      hvac.lorentzian hq_adm hU_unit j
    refine mul_nonneg (Real.sqrt_nonneg _) ?_
    let J := rankedCurvCurrent4 g4 U j q
    change 0 ≤ J 0 + ∑ i : Fin 3, (om : Vec3) i * J (spatialIdx4 i)
    by_cases hJ0 : J = 0
    · simp only [hJ0, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, le_rfl]
    · have hsqrt_pos : 0 < Real.sqrt (- (g4 q).det) :=
        Real.sqrt_pos.mpr (neg_pos.mpr (hvac.lorentzian.det_neg q hq_adm))
      have hJ0_nn : 0 ≤ J 0 :=
        nonneg_of_mul_nonneg_right hfl_nn hsqrt_pos
      have hJ0_ne : J 0 ≠ 0 :=
        causal_vec_zero_ne_zero_of_spatial_posDef
          (W.spatial_posDef q hq_cone) hJ0 hcausal_rel.1
      have hJ0_pos : 0 < J 0 := lt_of_le_of_ne hJ0_nn hJ0_ne.symm
      have hfut : dev.pullbackTimePairing Φ q J < 0 :=
        (futureCausal_pullbackTimePairing_neg_iff_zero_pos dev W.compatible_chart
          W.chart.open_target Subset.rfl W.eq_symm_on_target hq_adm.1
          (W.spatial_posDef q hq_cone) (W.t_future_increasing q hq_cone) hcausal_rel.1).mpr
          hJ0_pos
      have hout := W.lateral_outflow q hq_cone hlat J hcausal_rel.1 hfut
      have hdir : ∀ i : Fin 3, (spatialPart4 q i) / ‖spatialPart4 q‖ = (om : Vec3) i := by
        intro i
        rw [hlat]
        dsimp only [q]
        rw [spatialPart4_mkSpacetimePt4, mkSpacetimePt4_zero, PiLp.smul_apply, smul_eq_mul,
          mul_div_cancel_left₀ _ hτ_pos.ne']
      have hsum_eq :
          (∑ i : Fin 3, ((spatialPart4 q i) / ‖spatialPart4 q‖) * J (spatialIdx4 i)) =
            ∑ i : Fin 3, (om : Vec3) i * J (spatialIdx4 i) :=
        Finset.sum_congr rfl fun i _ => by rw [hdir i]
      linarith only [hout, hsum_eq]
  have hflux_cont : ∀ t₁ t₂ : ℝ, -A.a < t₁ → t₁ ≤ t₂ → t₂ < 0 →
      ContinuousOn (sliceCurvUFluxSq4 g4 U j) (Icc t₁ t₂) := by
    intro t₁ t₂ ht₁ _ ht₂
    have heq : ∀ t ∈ Icc t₁ t₂,
        sliceCurvUFluxSq4 g4 U j t =
          (-t) ^ 3 * ∫ y in Metric.closedBall (0 : Vec3) 1,
            curvUFluxDensity4 g4 U j (mkSpacetimePt4 t ((-t) • y)) := by
      intro t ht
      have hτ_pos : 0 < -t := by linarith only [ht.2, ht₂]
      unfold sliceCurvUFluxSq4
      exact setIntegral_closedBall_smul hτ_pos _
    refine ContinuousOn.congr ?_ heq
    let g_map : ℝ × Vec3 → SpacetimePt4 := fun p => mkSpacetimePt4 p.1 ((-p.1) • p.2)
    have hg_cont : Continuous g_map := by
      have heq' : g_map = fun p : ℝ × Vec3 =>
          p.1 • basisE4 0 + ∑ k : Fin 3, (-p.1 * p.2 k) • basisE4 (spatialIdx4 k) := by
        ext p μ; dsimp only [g_map]; rw [mkSpacetimePt4_eq_basis_sum]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [heq']
      exact (continuous_fst.smul continuous_const).add
        (continuous_finsetSum _ fun k _ =>
          ((continuous_fst.neg.mul
            (((EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).continuous).comp continuous_snd)).smul
            continuous_const))
    have hmaps : MapsTo g_map (Icc t₁ t₂ ×ˢ Metric.closedBall (0 : Vec3) 1)
        (semiClosedCone4 A.a) := by
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      have hτ_pos : 0 < -t := by linarith only [ht.2, ht₂]
      simp only [Metric.mem_closedBall, dist_zero_right] at hy
      refine ⟨by dsimp only [g_map]; rw [mkSpacetimePt4_zero]; linarith only [ht₁, ht.1],
        by dsimp only [g_map]; rw [mkSpacetimePt4_zero]; linarith only [ht.2, ht₂], ?_⟩
      dsimp only [g_map]
      rw [spatialPart4_mkSpacetimePt4, mkSpacetimePt4_zero, norm_smul,
        Real.norm_of_nonneg hτ_pos.le]
      nlinarith only [hτ_pos, hy]
    have hint_c : ContinuousOn (fun p : ℝ × Vec3 => curvUFluxDensity4 g4 U j (g_map p))
        (Icc t₁ t₂ ×ˢ Metric.closedBall (0 : Vec3) 1) :=
      (hJ_reg 0).1.comp hg_cont.continuousOn hmaps
    exact ((continuousOn_id.neg).pow 3).mul
      (continuousOn_setIntegral_closedBall (isCompact_Icc : IsCompact (Icc t₁ t₂)) 0 1 hint_c)
  have hflux_nn : ∀ t ∈ Ioo (-A.a) (0 : ℝ),
      0 ≤ sliceCurvUFluxSq4 g4 U j t ∧
      (sliceCurvUFlux4 g4 U j t) ^ 2 = sliceCurvUFluxSq4 g4 U j t := by
    intro t ht
    have hnn : 0 ≤ sliceCurvUFluxSq4 g4 U j t := by
      unfold sliceCurvUFluxSq4
      refine setIntegral_nonneg measurableSet_closedBall fun x hx => ?_
      have hx_le : ‖x‖ ≤ -t := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
      have hq_semi : mkSpacetimePt4 t x ∈ semiClosedCone4 A.a :=
        ⟨by simpa only [mkSpacetimePt4_zero] using ht.1,
          by simpa only [mkSpacetimePt4_zero] using ht.2,
          by simpa only [spatialPart4_mkSpacetimePt4, mkSpacetimePt4_zero] using hx_le⟩
      exact (hpt_coerc _ hq_semi).2.2.2.2.2
    exact ⟨hnn, Real.sq_sqrt hnn⟩
  exact ⟨⟨hsemi_cone, hsemi_adm⟩, ⟨hS_reg.1, hS_reg.2, hnorm_cont⟩, hJ_reg,
    hpt_coerc, hlat_out, hflux_cont, hflux_nn⟩

/-- **Lower-Slab All-Order Compactness Bound and Low-Rank (`k ≤ 2`) Cone-Wide `G_U` Bound**:
1. For every `k : ℕ`, `curvUNorm4 g4 U k` is uniformly bounded on `{q ∈ semiClosedCone4 A.a | q 0 ≤ -A.a / 2}`
   and `sliceCurvUFluxSq4 g4 U k (-A.a / 2)` is bounded by the same constant.
2. There exists `C_base ≥ 0` such that for all `k ≤ 2` and all `q ∈ semiClosedCone4 A.a`,
   `curvUNorm4 g4 U k q ≤ C_base * (-q 0) ^ (-60 / 100)`. -/
lemma curvUNorm4_lower_slab_and_low_rank_bounds {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4)
    {y_tip : Vec3}
    (htip_tend0 : Filter.Tendsto (fun s => patchPos4 A.Z (s, y_tip))
      (nhdsWithin (patchStopTime R A.𝒟_open A.Z y_tip)
        (Iio (patchStopTime R A.𝒟_open A.Z y_tip)))
      (nhds (0 : SpacetimePt4)))
    (hoff_tip_lat : ∀ y ∈ Metric.ball (0 : Vec3) A.a, y ≠ y_tip →
      (patchStopTime R A.𝒟_open A.Z y, y) ∈ A.𝒟_open ∧
      patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y) ∈ shrinkingCone4 R ∧
      ‖spatialPart4 (patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y))‖ =
        -(patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y)) 0) :
    let g4 := dev.pullbackMetric Φ
    let U := patchNormalVec4 R A.a A.𝒟_open A.Z y_tip
    (∀ k : ℕ, ∃ M_slab : ℝ, 0 ≤ M_slab ∧
      (∀ q ∈ semiClosedCone4 A.a, q 0 ≤ -A.a / 2 → curvUNorm4 g4 U k q ≤ M_slab) ∧
      sliceCurvUFluxSq4 g4 U k (-A.a / 2) ≤ M_slab) ∧
    (∃ C_base : ℝ, 0 ≤ C_base ∧
      ∀ k ≤ 2, ∀ q ∈ semiClosedCone4 A.a,
        curvUNorm4 g4 U k q ≤ C_base * (-q 0) ^ (-(60 : ℝ) / 100)) := by
  intro g4 U
  obtain ⟨_, _, _, _, _, _, _, _, hframe_pt, _⟩ :=
    patchSemiInv4_and_normalVec_props dev hR hΛ W A htip_tend0 hoff_tip_lat
  obtain ⟨_, hcone_sub, hvac, _, _, _, hpt_adm⟩ :=
    windowAdmOpen4_props dev W.toShrinkingVacuumEndWindow4
  have hsemi_cone : semiClosedCone4 A.a ⊆ shrinkingCone4 R := fun q hq =>
    ⟨by linarith [A.ha_le_R, hq.1], hq.2.1, hq.2.2⟩
  refine ⟨?_, ?_⟩
  · intro k
    let K_slab : Set SpacetimePt4 :=
      {q : SpacetimePt4 | -R ≤ q 0 ∧ q 0 ≤ -A.a / 2 ∧ ‖spatialPart4 q‖ ≤ -q 0}
    have hK_closed : IsClosed K_slab :=
      (isClosed_le continuous_const (coordCLM4 0).continuous).inter
        ((isClosed_le (coordCLM4 0).continuous continuous_const).inter
          (isClosed_le continuous_spatialPart4.norm (coordCLM4 0).continuous.neg))
    have hK_ball : K_slab ⊆ Metric.closedBall (0 : SpacetimePt4) (2 * R) := by
      intro q hq
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsp_sq : ‖spatialPart4 q‖ ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (by linarith [hq.1, hq.2.2]) 2
      have h0_sq : (q 0) ^ 2 ≤ R ^ 2 := by
        have h1 : |q 0| ≤ R := by
          rw [abs_of_nonpos (by linarith [hq.2.1, A.ha_pos])]; linarith [hq.1]
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      have htot : ‖q‖ ^ 2 ≤ (2 * R) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
        have hsp_eq : ‖spatialPart4 q‖ ^ 2 = (q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
          simp only [spatialPart4_apply, Real.norm_eq_abs, sq_abs]
          rfl
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith [h0_sq, hsp_sq, hsp_eq, hR]
      exact (abs_le_of_sq_le_sq' htot (by positivity)).2
    have hK_cpt : IsCompact K_slab :=
      (isCompact_closedBall (0 : SpacetimePt4) (2 * R)).of_isClosed_subset hK_closed hK_ball
    have hK_adm : K_slab ⊆ windowAdmOpen4 W.toShrinkingVacuumEndWindow4 := fun q hq =>
      hcone_sub ⟨hq.1, by linarith [hq.2.1, A.ha_pos], hq.2.2⟩
    have hSk_cont : ContinuousOn (curvNorm4 g4 k) K_slab :=
      ((contDiffOn_curvNormSq4_and_rankedCurvCurrent4
        dev W.toShrinkingVacuumEndWindow4 k).1.continuousOn.mono hK_adm).sqrt
    obtain ⟨C_T, hCT⟩ := hK_cpt.exists_bound_of_continuousOn hSk_cont
    let M_T : ℝ := max C_T 0
    have hMT_nn : 0 ≤ M_T := le_max_right C_T 0
    let B_half : ℝ := A.C_boot * (R / (A.a / 2)) ^ ((1 : ℝ) / 10000)
    have hBh_pos : 0 < B_half :=
      mul_pos (lt_of_lt_of_le zero_lt_one A.hC_boot)
        (Real.rpow_pos_of_pos (div_pos hR (half_pos A.ha_pos)) _)
    let M_pt : ℝ := (2 * B_half) ^ ((k + 2) + 2) * M_T
    have hMpt_nn : 0 ≤ M_pt := mul_nonneg (pow_nonneg (by positivity) _) hMT_nn
    have hpt_le : ∀ q ∈ semiClosedCone4 A.a, q 0 ≤ -A.a / 2 → curvUNorm4 g4 U k q ≤ M_pt := by
      intro q hq hq_le
      have hq_K : q ∈ K_slab := ⟨by linarith [A.ha_le_R, hq.1], hq_le, hq.2.2⟩
      have hq_adm : q ∈ windowAdmOpen4 W.toShrinkingVacuumEndWindow4 := hK_adm hq_K
      obtain ⟨horth, hb1, hb_le, _⟩ := hframe_pt q hq
      have hU_unit : dotProduct (U q) ((g4 q).mulVec (U q)) = -1 := by
        have h00 := horth 0 0
        change dotProduct (U q) ((g4 q).mulVec (U q)) = minkowskiMetric4 q 0 0 at h00
        simpa only [minkowskiMetric4, Matrix.diagonal_apply_eq, ↓reduceIte] using h00
      have hT_unit := (hpt_adm q hq_adm).2.1
      let b := - dotProduct (U q) ((g4 q).mulVec (admObserverVec4 g4 q))
      have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb1
      have hcmp := (two_observer_genObserverNormSq4_le hvac.lorentzian hq_adm hU_unit hT_unit
        hb_pos (iteratedCovRiemannGen4 g4 k q)).2
      have hb_le_Bh : b ≤ B_half := by
        refine le_trans hb_le (mul_le_mul_of_nonneg_left ?_ (le_trans zero_le_one A.hC_boot))
        exact Real.rpow_le_rpow (div_nonneg hR.le (neg_pos.mpr hq.2.1).le)
          (div_le_div_of_nonneg_left hR.le (half_pos A.ha_pos) (by linarith only [hq_le]))
          (by norm_num)
      have hT_le : curvNorm4 g4 k q ≤ M_T :=
        le_trans (le_abs_self _)
          (le_trans (by simpa only [Real.norm_eq_abs] using hCT q hq_K) (le_max_left C_T 0))
      calc curvUNorm4 g4 U k q
          ≤ (2 * b) ^ ((k + 2) + 2) * curvNorm4 g4 k q := hcmp
        _ ≤ (2 * B_half) ^ ((k + 2) + 2) * M_T :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith only [hb_le_Bh]) _)
              hT_le (genObserverNorm4_nonneg _ _ _ _) (pow_nonneg (by positivity) _)
    obtain ⟨_, _, hJ_reg, hpt_coerc, _, _, _⟩ :=
      curvU_regularity_and_flux_bounds dev hR hΛ W A htip_tend0 hoff_tip_lat k
    let M_flux : ℝ := (A.a / 2) ^ 3 * unitClosedBallVol3 * ((B_half / 2) * Λ ^ 2 * M_pt ^ 2)
    have hflux_le : sliceCurvUFluxSq4 g4 U k (-A.a / 2) ≤ M_flux := by
      unfold sliceCurvUFluxSq4
      have hrad : -(-A.a / 2) = A.a / 2 := by ring
      rw [hrad]
      have hslice_semi : ∀ x ∈ Metric.closedBall (0 : Vec3) (A.a / 2),
          mkSpacetimePt4 (-A.a / 2) x ∈ semiClosedCone4 A.a := by
        intro x hx
        have hx_le : ‖x‖ ≤ A.a / 2 := by
          simpa only [Metric.mem_closedBall, dist_zero_right] using hx
        refine ⟨by rw [mkSpacetimePt4_zero]; linarith [A.ha_pos],
          by rw [mkSpacetimePt4_zero]; linarith [A.ha_pos], ?_⟩
        rw [spatialPart4_mkSpacetimePt4, mkSpacetimePt4_zero]
        linarith only [hx_le]
      have hint_fl : IntegrableOn
          (fun x => curvUFluxDensity4 g4 U k (mkSpacetimePt4 (-A.a / 2) x))
          (Metric.closedBall (0 : Vec3) (A.a / 2)) volume :=
        ((hJ_reg 0).1.comp (continuous_mkSpacetimePt4_slice (-A.a / 2)).continuousOn
          hslice_semi).integrableOn_compact (isCompact_closedBall 0 (A.a / 2))
      have hm := setIntegral_mono_on (μ := volume)
        (g := fun _ : Vec3 => (B_half / 2) * Λ ^ 2 * M_pt ^ 2)
        hint_fl (continuousOn_const.integrableOn_compact (isCompact_closedBall 0 (A.a / 2)))
        measurableSet_closedBall fun x hx => by
          have hq_s := hslice_semi x hx
          have hq_c : mkSpacetimePt4 (-A.a / 2) x ∈ shrinkingCone4 R := hsemi_cone hq_s
          have hhi := (hpt_coerc _ hq_s).2.2.2.2.1
          have hnorm_sq := (hpt_coerc _ hq_s).2.2.1
          have hd_hi := (sliceSpatialDensity4_bounds dev hΛ
            W.toShrinkingVacuumEndWindow4 hq_c).2
          have hpt_x := hpt_le _ hq_s (by rw [mkSpacetimePt4_zero])
          have hS_le : curvUNormSq4 g4 U k (mkSpacetimePt4 (-A.a / 2) x) ≤ M_pt ^ 2 := by
            rw [← hnorm_sq]
            exact pow_le_pow_left₀ (genObserverNorm4_nonneg _ _ _ _) hpt_x 2
          have hBq_eq : A.C_boot *
              (R / (-(mkSpacetimePt4 (-A.a / 2) x) 0)) ^ ((1 : ℝ) / 10000) = B_half := by
            rw [mkSpacetimePt4_zero, hrad]
          rw [hBq_eq] at hhi
          calc curvUFluxDensity4 g4 U k (mkSpacetimePt4 (-A.a / 2) x)
              ≤ (B_half / 2) * sliceSpatialDensity4 g4 (mkSpacetimePt4 (-A.a / 2) x) *
                  curvUNormSq4 g4 U k (mkSpacetimePt4 (-A.a / 2) x) := hhi
            _ ≤ (B_half / 2) * Λ ^ 2 * M_pt ^ 2 := by
                have h1 : sliceSpatialDensity4 g4 (mkSpacetimePt4 (-A.a / 2) x) *
                    curvUNormSq4 g4 U k (mkSpacetimePt4 (-A.a / 2) x) ≤ Λ ^ 2 * M_pt ^ 2 :=
                  mul_le_mul hd_hi hS_le ((hpt_coerc _ hq_s).2.1) (sq_nonneg Λ)
                have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ B_half / 2)
                linarith only [h2]
      rw [MeasureTheory.setIntegral_const, smul_eq_mul,
        closedBall_vol3_eq 0 (half_pos A.ha_pos).le] at hm
      exact hm
    refine ⟨max M_pt M_flux, le_max_of_le_left hMpt_nn,
      fun q hq hle => le_trans (hpt_le q hq hle) (le_max_left _ _),
      le_trans hflux_le (le_max_right _ _)⟩
  · let C_base : ℝ := (2 * A.C_boot) ^ 6 * A.C_boot * (max R 1) ^ ((6 : ℝ) / 10000)
    have hCb_nn : 0 ≤ C_base := by
      dsimp only [C_base]
      exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith [A.hC_boot]) 6)
        (le_trans zero_le_one A.hC_boot)) (Real.rpow_nonneg (by positivity) _)
    refine ⟨C_base, hCb_nn, ?_⟩
    intro k hk q hq
    have hq_cone : q ∈ shrinkingCone4 R := hsemi_cone hq
    have hq_adm : q ∈ windowAdmOpen4 W.toShrinkingVacuumEndWindow4 := hcone_sub hq_cone
    obtain ⟨horth, hb1, hb_le, _⟩ := hframe_pt q hq
    have hU_unit : dotProduct (U q) ((g4 q).mulVec (U q)) = -1 := by
      have h00 := horth 0 0
      change dotProduct (U q) ((g4 q).mulVec (U q)) = minkowskiMetric4 q 0 0 at h00
      simpa only [minkowskiMetric4, Matrix.diagonal_apply_eq, ↓reduceIte] using h00
    have hT_unit := (hpt_adm q hq_adm).2.1
    let b := - dotProduct (U q) ((g4 q).mulVec (admObserverVec4 g4 q))
    have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb1
    have hcmp := (two_observer_genObserverNormSq4_le hvac.lorentzian hq_adm hU_unit hT_unit
      hb_pos (iteratedCovRiemannGen4 g4 k q)).2
    have hτ_pos : 0 < -q 0 := neg_pos.mpr hq.2.1
    have hτ_le1 : -q 0 ≤ 1 := by linarith [hq.1, A.ha_le_1]
    have ht_mem : q 0 ∈ Ico (-R) (0 : ℝ) := ⟨hq_cone.1, hq.2.1⟩
    have hx_mem : spatialPart4 q ∈ Metric.closedBall (0 : Vec3) (-q 0) := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hq.2.2
    have hq_eq : mkSpacetimePt4 (q 0) (spatialPart4 q) = q := by
      ext μ; fin_cases μ <;> rfl
    have hT_le_sup : curvNorm4 g4 k q ≤ sliceCurvMax4 g4 k (q 0) := by
      rw [← hq_eq]
      exact curvNorm4_le_sliceCurvMax4 dev W.toShrinkingVacuumEndWindow4 k ht_mem hx_mem
    have hu012 := A.hu012 (q 0) hq_cone.1 hq.2.1
    have hs0_nn := sliceCurvMax4_nonneg dev W.toShrinkingVacuumEndWindow4 0 ht_mem
    have hs1_nn := sliceCurvMax4_nonneg dev W.toShrinkingVacuumEndWindow4 1 ht_mem
    have hs2_nn := sliceCurvMax4_nonneg dev W.toShrinkingVacuumEndWindow4 2 ht_mem
    have hsup_le : sliceCurvMax4 g4 k (q 0) ≤ A.C_boot * (-q 0) ^ (-(16 : ℝ) / 100) := by
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · linarith only [hu012, hs1_nn, hs2_nn]
      · linarith only [hu012, hs0_nn, hs2_nn]
      · linarith only [hu012, hs0_nn, hs1_nn]
    have hT_bd : curvNorm4 g4 k q ≤ A.C_boot * (-q 0) ^ (-(16 : ℝ) / 100) :=
      le_trans hT_le_sup hsup_le
    have h2b_ge1 : 1 ≤ 2 * A.C_boot * (R / (-q 0)) ^ ((1 : ℝ) / 10000) := by
      have hdiv_ge1 : 1 ≤ R / (-q 0) :=
        (one_le_div hτ_pos).mpr (by linarith [hq.1, A.ha_le_R])
      have hrp_ge1 : 1 ≤ (R / (-q 0)) ^ ((1 : ℝ) / 10000) :=
        Real.one_le_rpow hdiv_ge1 (by norm_num)
      nlinarith [A.hC_boot, hrp_ge1]
    have hrank_le : (k + 2) + 2 ≤ 6 := by omega
    have hpow_le : (2 * b) ^ ((k + 2) + 2) ≤
        (2 * A.C_boot * (R / (-q 0)) ^ ((1 : ℝ) / 10000)) ^ 6 := by
      calc (2 * b) ^ ((k + 2) + 2)
          ≤ (2 * A.C_boot * (R / (-q 0)) ^ ((1 : ℝ) / 10000)) ^ ((k + 2) + 2) :=
            pow_le_pow_left₀ (by positivity) (by linarith only [hb_le]) _
        _ ≤ (2 * A.C_boot * (R / (-q 0)) ^ ((1 : ℝ) / 10000)) ^ 6 :=
            pow_le_pow_right₀ h2b_ge1 hrank_le
    have hrp6 : ((R / (-q 0)) ^ ((1 : ℝ) / 10000)) ^ 6 ≤
        (max R 1) ^ ((6 : ℝ) / 10000) * (-q 0) ^ (-(6 : ℝ) / 10000) := by
      have hrp_eq : ((R / (-q 0)) ^ ((1 : ℝ) / 10000)) ^ 6 =
          (R / (-q 0)) ^ ((6 : ℝ) / 10000) := by
        calc ((R / (-q 0)) ^ ((1 : ℝ) / 10000)) ^ 6
            = ((R / (-q 0)) ^ ((1 : ℝ) / 10000)) ^ ((6 : ℕ) : ℝ) :=
              (Real.rpow_natCast _ 6).symm
          _ = (R / (-q 0)) ^ (((1 : ℝ) / 10000) * (6 : ℕ)) :=
              (Real.rpow_mul (div_nonneg hR.le hτ_pos.le) _ _).symm
          _ = (R / (-q 0)) ^ ((6 : ℝ) / 10000) := by congr 1; push_cast; ring
      have hinv_rp : ((-q 0) ^ ((6 : ℝ) / 10000))⁻¹ = (-q 0) ^ (-(6 : ℝ) / 10000) := by
        rw [(Real.rpow_neg hτ_pos.le ((6 : ℝ) / 10000)).symm]; congr 1; ring
      rw [hrp_eq, Real.div_rpow hR.le hτ_pos.le, div_eq_mul_inv, hinv_rp]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hR.le (le_max_left R 1) (by norm_num))
        (Real.rpow_nonneg hτ_pos.le _)
    have hexp_comb : (-q 0) ^ (-(6 : ℝ) / 10000) * (-q 0) ^ (-(16 : ℝ) / 100) ≤
        (-q 0) ^ (-(60 : ℝ) / 100) := by
      rw [← Real.rpow_add hτ_pos]
      exact Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ_le1 (by norm_num)
    calc curvUNorm4 g4 U k q
        ≤ (2 * b) ^ ((k + 2) + 2) * curvNorm4 g4 k q := hcmp
      _ ≤ (2 * A.C_boot * (R / (-q 0)) ^ ((1 : ℝ) / 10000)) ^ 6 *
            (A.C_boot * (-q 0) ^ (-(16 : ℝ) / 100)) :=
          mul_le_mul hpow_le hT_bd (genObserverNorm4_nonneg _ _ _ _)
            (pow_nonneg (by positivity) 6)
      _ = (2 * A.C_boot) ^ 6 * A.C_boot *
            (((R / (-q 0)) ^ ((1 : ℝ) / 10000)) ^ 6 * (-q 0) ^ (-(16 : ℝ) / 100)) := by ring
      _ ≤ (2 * A.C_boot) ^ 6 * A.C_boot *
            ((max R 1) ^ ((6 : ℝ) / 10000) * (-q 0) ^ (-(6 : ℝ) / 10000) *
              (-q 0) ^ (-(16 : ℝ) / 100)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hrp6 (Real.rpow_nonneg hτ_pos.le _)) ?_
          exact mul_nonneg (pow_nonneg (by linarith [A.hC_boot]) 6)
            (le_trans zero_le_one A.hC_boot)
      _ = C_base * ((-q 0) ^ (-(6 : ℝ) / 10000) * (-q 0) ^ (-(16 : ℝ) / 100)) := by
          dsimp only [C_base]; ring
      _ ≤ C_base * (-q 0) ^ (-(60 : ℝ) / 100) :=
          mul_le_mul_of_nonneg_left hexp_comb hCb_nn

/-- Parametric continuity of `p ↦ ∫ om : sphere 0 1, F (p, om) ∂sphereMeasure3` on compact `K`. -/
private lemma continuousOn_integral_sphereMeasure3 {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] {K : Set P} (hK : IsCompact K)
    {F : P × Metric.sphere (0 : Vec3) 1 → ℝ}
    (hF : ContinuousOn F (K ×ˢ (Set.univ : Set (Metric.sphere (0 : Vec3) 1)))) :
    ContinuousOn
      (fun p : P => ∫ om : Metric.sphere (0 : Vec3) 1, F (p, om) ∂sphereMeasure3) K := by
  obtain ⟨M, hM⟩ := (hK.prod isCompact_univ).exists_bound_of_continuousOn hF
  refine MeasureTheory.continuousOn_of_dominated (μ := sphereMeasure3)
    (bound := fun _ => M) ?_ ?_ (integrable_const M) ?_
  · intro p hp
    have hc : Continuous (fun om : Metric.sphere (0 : Vec3) 1 => F (p, om)) :=
      continuousOn_univ.mp (hF.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ _ => ⟨hp, trivial⟩))
    exact hc.aestronglyMeasurable
  · intro p hp
    exact Eventually.of_forall fun om => hM (p, om) ⟨hp, trivial⟩
  · exact Eventually.of_forall fun om =>
      hF.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hp => ⟨hp, trivial⟩)

set_option maxHeartbeats 400000 in
/-- **Backward-Shifted (`δ > 0`) Moving-Ball Divergence Inequality on `fullOpenCone4 A.a`**:
For `-A.a / 2 ≤ t ≤ -r < 0` and `0 < δ ≤ min (r / 2) (A.a / 4)`, shifting the densitized
current backward by `δ` keeps `{s} × closedBall 0 (-s)` strictly inside `fullOpenCone4 A.a`,
yielding an integrated flux inequality before taking `δ ↓ 0`. -/
private lemma shifted_sliceCurvUFlux_step_le {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4)
    {y_tip : Vec3}
    (htip_tend0 : Filter.Tendsto (fun s => patchPos4 A.Z (s, y_tip))
      (nhdsWithin (patchStopTime R A.𝒟_open A.Z y_tip)
        (Iio (patchStopTime R A.𝒟_open A.Z y_tip)))
      (nhds (0 : SpacetimePt4)))
    (hoff_tip_lat : ∀ y ∈ Metric.ball (0 : Vec3) A.a, y ≠ y_tip →
      (patchStopTime R A.𝒟_open A.Z y, y) ∈ A.𝒟_open ∧
      patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y) ∈ shrinkingCone4 R ∧
      ‖spatialPart4 (patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y))‖ =
        -(patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y)) 0)
    (j : ℕ) {C_j C_low : ℝ} (hCj_nn : 0 ≤ C_j) (hC_low : 0 ≤ C_low)
    (hdiv_vac : ∀ {g4 : Sym2Field4} {U_reg : Set SpacetimePt4},
      IsOpen U_reg →
      (∀ α β : Fin 4, ContDiffOn ℝ ((j + 3 : ℕ)) (fun q => g4 q α β) U_reg) →
      SatisfiesEinsteinVacuum4 g4 U_reg →
      ∀ {u : SpacetimePt4 → Fin 4 → ℝ} {p : SpacetimePt4}, p ∈ U_reg →
      dotProduct (u p) ((g4 p).mulVec (u p)) = -1 →
      (∀ μ : Fin 4, DifferentiableAt ℝ (fun q => u q μ) p) →
        |∑ lam : Fin 4,
          pderivE4 lam (fun q => Real.sqrt (- (g4 q).det) * rankedCurvCurrent4 g4 u j q lam) p| ≤
        Real.sqrt (- (g4 p).det) *
          (((8 * (j : ℝ) + 18) * unitObserverDeformationNorm4 g4 u p) *
            genObserverNormSq4 g4 p (u p) (iteratedCovRiemannGen4 g4 j p) +
           C_j * genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 j p) *
            ∑ i ∈ Finset.range j,
              genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 i p) *
                genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 (j - 1 - i) p)))
    (hlow_pt : ∀ k ≤ (j - 1) / 2, ∀ q ∈ semiClosedCone4 A.a,
      curvUNorm4 (dev.pullbackMetric Φ) (patchNormalVec4 R A.a A.𝒟_open A.Z y_tip) k q ≤
        C_low * (-q 0) ^ (-(60 : ℝ) / 100))
    {t δ : ℝ} (ht_ge : -A.a / 2 ≤ t) (ht_lt0 : t < 0)
    (hδ_pos : 0 < δ) (hδ_le_a4 : δ ≤ A.a / 4) :
    let g4 := dev.pullbackMetric Φ
    let U := patchNormalVec4 R A.a A.𝒟_open A.Z y_tip
    let J : Fin 4 → SpacetimePt4 → ℝ :=
      fun lam q => Real.sqrt (- (g4 q).det) * rankedCurvCurrent4 g4 U j q lam
    let K_bulk : ℝ :=
      8 * Λ * (A.C_boot * (max R 1) ^ ((1 : ℝ) / 10000)) *
        ((8 * (j : ℝ) + 18) * (8 * Λ * A.a)⁻¹ + C_j * (j : ℝ) * C_low)
    (∫ x in Metric.closedBall (0 : Vec3) (-t), J 0 (mkSpacetimePt4 (t - δ) x)) ≤
      (∫ x in Metric.closedBall (0 : Vec3) (-(-A.a / 2)),
        J 0 (mkSpacetimePt4 (-A.a / 2 - δ) x)) +
      (∫ s in (-A.a / 2)..t,
        (K_bulk * (-s) ^ (-(6001 : ℝ) / 10000)) *
          (sliceCurvUFluxSq4 g4 U j (s - δ) +
            ∑ m ∈ Finset.range j, sliceCurvUFluxSq4 g4 U m (s - δ))) -
      (∫ s in (-A.a / 2)..t, (-s) ^ 2 * ∫ om : Metric.sphere (0 : Vec3) 1,
        (J 0 (mkSpacetimePt4 (s - δ) ((-s) • (om : Vec3))) +
          ∑ i : Fin 3, (om : Vec3) i *
            J (spatialIdx4 i) (mkSpacetimePt4 (s - δ) ((-s) • (om : Vec3))))
        ∂sphereMeasure3) := by
  intro g4 U J K_bulk
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  obtain ⟨_, _, _, _, _, _, _, hframe_reg, _, hU_deform⟩ :=
    patchSemiInv4_and_normalVec_props dev hR hΛ W A htip_tend0 hoff_tip_lat
  obtain ⟨hU_adm, _, hvac, hg4_cd, _, _, hpt_adm⟩ :=
    windowAdmOpen4_props dev W.toShrinkingVacuumEndWindow4
  have hreg_all := fun m : ℕ =>
    curvU_regularity_and_flux_bounds dev hR hΛ W A htip_tend0 hoff_tip_lat m
  obtain ⟨⟨hsemi_cone, hsemi_adm⟩, _, hJ_reg, hpt_coerc_j, _, hflux_cont_j, _⟩ := hreg_all j
  let t₁ : ℝ := -A.a / 2
  let H_U : ℝ := (8 * Λ * A.a)⁻¹
  have hHU_pos : 0 < H_U := inv_pos.mpr (mul_pos (mul_pos (by norm_num) hΛ_pos) A.ha_pos)
  let B_const : ℝ := A.C_boot * (max R 1) ^ ((1 : ℝ) / 10000)
  have hBc_pos : 0 < B_const :=
    mul_pos (lt_of_lt_of_le zero_lt_one A.hC_boot) (Real.rpow_pos_of_pos (by positivity) _)
  have hKb_nn : 0 ≤ K_bulk := by
    dsimp only [K_bulk]
    exact mul_nonneg (mul_nonneg (by positivity) hBc_pos.le)
      (add_nonneg (mul_nonneg (by positivity) hHU_pos.le)
        (mul_nonneg (mul_nonneg hCj_nn (Nat.cast_nonneg j)) hC_low))
  let α_fn : ℝ → ℝ := fun s => K_bulk * (-s) ^ (-(6001 : ℝ) / 10000)
  have hα_cont : ContinuousOn α_fn (Icc t₁ t) := by
    refine continuousOn_const.mul ((continuousOn_id.neg).rpow_const fun s hs => Or.inl ?_)
    exact ne_of_gt (by dsimp; linarith [hs.2, ht_lt0])
  have hα_nn : ∀ s ∈ Icc t₁ t, 0 ≤ α_fn s := fun s hs =>
    mul_nonneg hKb_nn (Real.rpow_nonneg (by linarith [hs.2, ht_lt0]) _)
  let sh : SpacetimePt4 → SpacetimePt4 := fun p => p - δ • basisE4 0
  have hsh_cd : ContDiff ℝ (⊤ : ℕ∞) sh := contDiff_id.sub contDiff_const
  let U_δ : Set SpacetimePt4 := sh ⁻¹' (fullOpenCone4 A.a)
  have hUδ_open : IsOpen U_δ := (isOpen_fullOpenCone4 A.a).preimage hsh_cd.continuous
  let J_δ : Fin 4 → SpacetimePt4 → ℝ := fun lam p => J lam (sh p)
  have hJδ_cd1 : ∀ lam : Fin 4, ContDiffOn ℝ 1 (J_δ lam) U_δ := fun lam =>
    (((hJ_reg lam).2.comp hsh_cd.contDiffOn (fun _ hp => hp)).of_le (by simp))
  have hsh_mk : ∀ (s : ℝ) (x : Vec3),
      sh (mkSpacetimePt4 s x) = mkSpacetimePt4 (s - δ) x := by
    intro s x
    ext μ; fin_cases μ <;>
      simp [sh, mkSpacetimePt4, basisE4, PiLp.smul_apply, sub_eq_add_neg]
  have hslice_Uδ : ∀ s ∈ Icc t₁ t, ∀ x ∈ Metric.closedBall (0 : Vec3) (-s),
      mkSpacetimePt4 s x ∈ U_δ := by
    intro s hs x hx
    change sh (mkSpacetimePt4 s x) ∈ fullOpenCone4 A.a
    rw [hsh_mk]
    have hx_le : ‖x‖ ≤ -s := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    refine ⟨by rw [mkSpacetimePt4_zero]; dsimp only [t₁] at hs; linarith [hs.1, hδ_le_a4, A.ha_pos],
      by rw [mkSpacetimePt4_zero]; linarith [hs.2, ht_lt0, hδ_pos], ?_⟩
    rw [spatialPart4_mkSpacetimePt4, mkSpacetimePt4_zero]
    linarith only [hx_le, hδ_pos]
  have hpderiv_sh : ∀ (lam : Fin 4) {p : SpacetimePt4}, p ∈ U_δ →
      pderivE4 lam (J_δ lam) p = pderivE4 lam (J lam) (sh p) := by
    intro lam p hp
    have hdiff : DifferentiableAt ℝ (J lam) (sh p) :=
      (((hJ_reg lam).2.contDiffAt
        ((isOpen_fullOpenCone4 A.a).mem_nhds hp)).differentiableAt (by simp))
    have hc := hdiff.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const (δ • basisE4 0))
    rw [ContinuousLinearMap.comp_id] at hc
    unfold pderivE4
    exact DFunLike.congr_fun hc.fderiv (basisE4 lam)
  have hbulk_s_cont : ContinuousOn
      (fun s : ℝ => ∫ x in Metric.closedBall (0 : Vec3) (-s),
        ∑ lam : Fin 4, pderivE4 lam (J_δ lam) (mkSpacetimePt4 s x))
      (Icc t₁ t) := by
    have heq_b : ∀ s ∈ Icc t₁ t,
        (∫ x in Metric.closedBall (0 : Vec3) (-s),
          ∑ lam : Fin 4, pderivE4 lam (J_δ lam) (mkSpacetimePt4 s x)) =
        (-s) ^ 3 * ∫ y in Metric.closedBall (0 : Vec3) 1,
          ∑ lam : Fin 4, pderivE4 lam (J_δ lam) (mkSpacetimePt4 s ((-s) • y)) :=
      fun s hs => setIntegral_closedBall_smul (by linarith [hs.2, ht_lt0]) _
    refine ContinuousOn.congr ?_ heq_b
    let g_s : ℝ × Vec3 → SpacetimePt4 := fun p => mkSpacetimePt4 p.1 ((-p.1) • p.2)
    have hgs_c : Continuous g_s := by
      have h1 : g_s = fun p : ℝ × Vec3 =>
          p.1 • basisE4 0 + ∑ k : Fin 3, (-p.1 * p.2 k) • basisE4 (spatialIdx4 k) := by
        ext p μ; dsimp only [g_s]; rw [mkSpacetimePt4_eq_basis_sum]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [h1]
      exact (continuous_fst.smul continuous_const).add
        (continuous_finsetSum _ fun k _ =>
          ((continuous_fst.neg.mul
            (((EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).continuous).comp continuous_snd)).smul
            continuous_const))
    have hgs_m : MapsTo g_s (Icc t₁ t ×ˢ Metric.closedBall (0 : Vec3) 1) U_δ := by
      rintro ⟨s, y⟩ ⟨hs, hy⟩
      refine hslice_Uδ s hs ((-s) • y) ?_
      simp only [Metric.mem_closedBall, dist_zero_right] at hy ⊢
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hs.2, ht_lt0])]
      nlinarith [hy, hs.2, ht_lt0]
    have hdiv_c : ContinuousOn
        (fun q => ∑ lam : Fin 4, pderivE4 lam (J_δ lam) q) U_δ :=
      continuousOn_finsetSum _ fun lam _ =>
        (contDiffOn_pderivE4 hUδ_open (n := 0) (hJδ_cd1 lam) lam).continuousOn
    exact ((continuousOn_id.neg).pow 3).mul
      (continuousOn_setIntegral_closedBall (isCompact_Icc : IsCompact (Icc t₁ t)) 0 1
        (hdiv_c.comp hgs_c.continuousOn hgs_m))
  have hbnd_s_cont : ContinuousOn
      (fun s : ℝ => (-s) ^ 2 * ∫ om : Metric.sphere (0 : Vec3) 1,
        (J_δ 0 (mkSpacetimePt4 s ((-s) • (om : Vec3))) +
          ∑ i : Fin 3, (om : Vec3) i *
            J_δ (spatialIdx4 i) (mkSpacetimePt4 s ((-s) • (om : Vec3))))
        ∂sphereMeasure3)
      (Icc t₁ t) := by
    refine ((continuousOn_id.neg).pow 2).mul ?_
    let F_sph : ℝ × Metric.sphere (0 : Vec3) 1 → ℝ := fun p =>
      J_δ 0 (mkSpacetimePt4 p.1 ((-p.1) • (p.2 : Vec3))) +
        ∑ i : Fin 3, (p.2 : Vec3) i *
          J_δ (spatialIdx4 i) (mkSpacetimePt4 p.1 ((-p.1) • (p.2 : Vec3)))
    have hpt_c : Continuous (fun p : ℝ × Metric.sphere (0 : Vec3) 1 =>
        mkSpacetimePt4 p.1 ((-p.1) • (p.2 : Vec3))) := by
      have h1 : (fun p : ℝ × Metric.sphere (0 : Vec3) 1 =>
          mkSpacetimePt4 p.1 ((-p.1) • (p.2 : Vec3))) =
          fun p => p.1 • basisE4 0 +
            ∑ k : Fin 3, (-p.1 * (p.2 : Vec3) k) • basisE4 (spatialIdx4 k) := by
        ext p μ; rw [mkSpacetimePt4_eq_basis_sum]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [h1]
      exact (continuous_fst.smul continuous_const).add
        (continuous_finsetSum _ fun k _ =>
          ((continuous_fst.neg.mul
            (((EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).continuous).comp
              (continuous_subtype_val.comp continuous_snd))).smul continuous_const))
    have hpt_m : MapsTo (fun p : ℝ × Metric.sphere (0 : Vec3) 1 =>
        mkSpacetimePt4 p.1 ((-p.1) • (p.2 : Vec3)))
        (Icc t₁ t ×ˢ (Set.univ : Set (Metric.sphere (0 : Vec3) 1))) U_δ := by
      rintro ⟨s, om⟩ ⟨hs, _⟩
      refine hslice_Uδ s hs ((-s) • (om : Vec3)) ?_
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (by linarith [hs.2, ht_lt0] : 0 ≤ -s)]
      have hom1 : ‖(om : Vec3)‖ = 1 := by simp
      rw [hom1, mul_one]
    have hFsph_c : ContinuousOn F_sph
        (Icc t₁ t ×ˢ (Set.univ : Set (Metric.sphere (0 : Vec3) 1))) := by
      refine ((hJδ_cd1 0).continuousOn.comp hpt_c.continuousOn hpt_m).add
        (continuousOn_finsetSum _ fun i _ => ?_)
      exact ((((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous).comp
        (continuous_subtype_val.comp continuous_snd)).continuousOn).mul
        ((hJδ_cd1 (spatialIdx4 i)).continuousOn.comp hpt_c.continuousOn hpt_m)
    exact continuousOn_integral_sphereMeasure3
      (isCompact_Icc : IsCompact (Icc t₁ t)) (F := F_sph) hFsph_c
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => ∫ x in Metric.closedBall (0 : Vec3) (-u), J_δ 0 (mkSpacetimePt4 u x))
    (fun s hs => movingClosedBall_spacetimeDiv4_eq hUδ_open
      (by rw [Set.uIcc_of_le ht_ge] at hs; linarith [hs.2, ht_lt0])
      (hslice_Uδ s (by rwa [Set.uIcc_of_le ht_ge] at hs)) hJδ_cd1)
    (((hbulk_s_cont.sub hbnd_s_cont).mono (by rw [Set.uIcc_of_le ht_ge])).intervalIntegrable)
  have hE_eq : ∀ u : ℝ,
      (∫ x in Metric.closedBall (0 : Vec3) (-u), J_δ 0 (mkSpacetimePt4 u x)) =
        ∫ x in Metric.closedBall (0 : Vec3) (-u), J 0 (mkSpacetimePt4 (u - δ) x) :=
    fun u => setIntegral_congr_fun measurableSet_closedBall fun x _ => by
      change J 0 (sh (mkSpacetimePt4 u x)) = _; rw [hsh_mk]
  rw [hE_eq t, hE_eq t₁] at hftc
  rw [intervalIntegral.integral_sub
    ((hbulk_s_cont.mono (by rw [Set.uIcc_of_le ht_ge])).intervalIntegrable)
    ((hbnd_s_cont.mono (by rw [Set.uIcc_of_le ht_ge])).intervalIntegrable)] at hftc
  have hbnd_eq :
      (∫ s in t₁..t, (-s) ^ 2 * ∫ om : Metric.sphere (0 : Vec3) 1,
        (J_δ 0 (mkSpacetimePt4 s ((-s) • (om : Vec3))) +
          ∑ i : Fin 3, (om : Vec3) i *
            J_δ (spatialIdx4 i) (mkSpacetimePt4 s ((-s) • (om : Vec3))))
        ∂sphereMeasure3) =
      ∫ s in t₁..t, (-s) ^ 2 * ∫ om : Metric.sphere (0 : Vec3) 1,
        (J 0 (mkSpacetimePt4 (s - δ) ((-s) • (om : Vec3))) +
          ∑ i : Fin 3, (om : Vec3) i *
            J (spatialIdx4 i) (mkSpacetimePt4 (s - δ) ((-s) • (om : Vec3))))
        ∂sphereMeasure3 := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    refine congrArg ((-s) ^ 2 * ·) (integral_congr_ae (Eventually.of_forall fun om => ?_))
    change J 0 (sh _) + ∑ i : Fin 3, (om : Vec3) i * J (spatialIdx4 i) (sh _) = _
    simp only [hsh_mk]
  rw [hbnd_eq] at hftc
  -- Pointwise in `s ∈ Icc t₁ t` bulk bound.
  have hbulk_pt_s : ∀ s ∈ Icc t₁ t,
      (∫ x in Metric.closedBall (0 : Vec3) (-s),
        ∑ lam : Fin 4, pderivE4 lam (J_δ lam) (mkSpacetimePt4 s x)) ≤
      α_fn s * (sliceCurvUFluxSq4 g4 U j (s - δ) +
        ∑ m ∈ Finset.range j, sliceCurvUFluxSq4 g4 U m (s - δ)) := by
    intro s hs
    have hτ_pos : 0 < -s := by linarith [hs.2, ht_lt0]
    have hτ_le1 : -s ≤ 1 := by dsimp only [t₁] at hs; linarith [hs.1, A.ha_le_1]
    have hsd_in : s - δ ∈ Ioo (-A.a) (0 : ℝ) :=
      ⟨by dsimp only [t₁] at hs; linarith [hs.1, hδ_le_a4, A.ha_pos],
       by linarith [hs.2, ht_lt0, hδ_pos]⟩
    have hpt_x : ∀ x ∈ Metric.closedBall (0 : Vec3) (-s),
        (∑ lam : Fin 4, pderivE4 lam (J_δ lam) (mkSpacetimePt4 s x)) ≤
          α_fn s * (curvUFluxDensity4 g4 U j (mkSpacetimePt4 (s - δ) x) +
            ∑ m ∈ Finset.range j, curvUFluxDensity4 g4 U m (mkSpacetimePt4 (s - δ) x)) := by
      intro x hx
      have hp_Uδ : mkSpacetimePt4 s x ∈ U_δ := hslice_Uδ s hs x hx
      let q := mkSpacetimePt4 (s - δ) x
      have hsh_eq : sh (mkSpacetimePt4 s x) = q := hsh_mk s x
      have hq_full : q ∈ fullOpenCone4 A.a := by rwa [← hsh_eq]
      have hq_semi : q ∈ semiClosedCone4 A.a := fullOpenCone4_subset_semiClosedCone4 A.a hq_full
      have hq_cone : q ∈ shrinkingCone4 R := hsemi_cone hq_semi
      have hq_adm : q ∈ windowAdmOpen4 W.toShrinkingVacuumEndWindow4 := hsemi_adm hq_semi
      have hsum_sh : (∑ lam : Fin 4, pderivE4 lam (J_δ lam) (mkSpacetimePt4 s x)) =
          ∑ lam : Fin 4, pderivE4 lam (J lam) q :=
        Finset.sum_congr rfl fun lam _ => by rw [hpderiv_sh lam hp_Uδ, hsh_eq]
      rw [hsum_sh]
      have hU_unit := (hpt_coerc_j q hq_semi).1
      have hU_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun q' => U q' μ) q := fun μ =>
        (((hframe_reg 0 μ).2.contDiffAt
          ((isOpen_fullOpenCone4 A.a).mem_nhds hq_full)).differentiableAt (by simp))
      have hdiv_q := hdiv_vac hU_adm (fun a b => (hg4_cd a b).of_le (by simp))
        hvac hq_adm hU_unit hU_diff
      have hdef_q := hU_deform q hq_full
      have hsqrt_le : Real.sqrt (- (g4 q).det) ≤ Λ * sliceSpatialDensity4 g4 q := by
        rw [(hpt_adm q hq_adm).2.2]
        exact mul_le_mul_of_nonneg_right (W.lapse_bounds q hq_cone).2.2 (Real.sqrt_nonneg _)
      have hBq_le : A.C_boot * (R / (-q 0)) ^ ((1 : ℝ) / 10000) ≤
          B_const * (-s) ^ (-(1 : ℝ) / 10000) := by
        have hq0_ge : -s ≤ -q 0 := by
          dsimp only [q]; rw [mkSpacetimePt4_zero]; linarith only [hδ_pos]
        have hq0_pos : 0 < -q 0 := lt_of_lt_of_le hτ_pos hq0_ge
        have hdiv1 : (R / (-q 0)) ^ ((1 : ℝ) / 10000) ≤ (R / (-s)) ^ ((1 : ℝ) / 10000) :=
          Real.rpow_le_rpow (div_nonneg hR.le hq0_pos.le)
            (div_le_div_of_nonneg_left hR.le hτ_pos hq0_ge) (by norm_num)
        have hdiv2 : (R / (-s)) ^ ((1 : ℝ) / 10000) ≤
            (max R 1) ^ ((1 : ℝ) / 10000) * (-s) ^ (-(1 : ℝ) / 10000) := by
          have hinv_rp : ((-s) ^ ((1 : ℝ) / 10000))⁻¹ = (-s) ^ (-(1 : ℝ) / 10000) := by
            rw [(Real.rpow_neg hτ_pos.le ((1 : ℝ) / 10000)).symm]; congr 1; ring
          rw [Real.div_rpow hR.le hτ_pos.le, div_eq_mul_inv, hinv_rp]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hR.le (le_max_left R 1) (by norm_num))
            (Real.rpow_nonneg hτ_pos.le _)
        calc A.C_boot * (R / (-q 0)) ^ ((1 : ℝ) / 10000)
            ≤ A.C_boot * ((max R 1) ^ ((1 : ℝ) / 10000) * (-s) ^ (-(1 : ℝ) / 10000)) :=
              mul_le_mul_of_nonneg_left (le_trans hdiv1 hdiv2) (le_trans zero_le_one A.hC_boot)
          _ = B_const * (-s) ^ (-(1 : ℝ) / 10000) := by dsimp only [B_const]; ring
      have hcoerc_m : ∀ m : ℕ,
          sliceSpatialDensity4 g4 q * curvUNormSq4 g4 U m q ≤
            8 * B_const * (-s) ^ (-(1 : ℝ) / 10000) * curvUFluxDensity4 g4 U m q := by
        intro m
        have hc_m := (hreg_all m).2.2.2.1 q hq_semi
        let B_q := A.C_boot * (R / (-q 0)) ^ ((1 : ℝ) / 10000)
        have hBq_pos : 0 < B_q :=
          mul_pos (lt_of_lt_of_le zero_lt_one A.hC_boot)
            (Real.rpow_pos_of_pos (div_pos hR (neg_pos.mpr hq_semi.2.1)) _)
        have hm1 := mul_le_mul_of_nonneg_left hc_m.2.2.2.1 (by positivity : 0 ≤ 8 * B_q)
        have hl : 8 * B_q * ((8 * B_q)⁻¹ * sliceSpatialDensity4 g4 q *
            curvUNormSq4 g4 U m q) =
            sliceSpatialDensity4 g4 q * curvUNormSq4 g4 U m q := by
          field_simp [hBq_pos.ne']
        rw [hl] at hm1
        calc sliceSpatialDensity4 g4 q * curvUNormSq4 g4 U m q
            ≤ 8 * B_q * curvUFluxDensity4 g4 U m q := hm1
          _ ≤ 8 * (B_const * (-s) ^ (-(1 : ℝ) / 10000)) * curvUFluxDensity4 g4 U m q :=
              mul_le_mul_of_nonneg_right
                (by have hBq_le' : B_q ≤ B_const * (-s) ^ (-(1 : ℝ) / 10000) := hBq_le
                    linarith only [hBq_le']) hc_m.2.2.2.2.2
          _ = 8 * B_const * (-s) ^ (-(1 : ℝ) / 10000) * curvUFluxDensity4 g4 U m q := by ring
      have hquad_le :
          curvUNorm4 g4 U j q *
            (∑ i ∈ Finset.range j,
              curvUNorm4 g4 U i q * curvUNorm4 g4 U (j - 1 - i) q) ≤
          (j : ℝ) * C_low * (-s) ^ (-(60 : ℝ) / 100) *
            (curvUNormSq4 g4 U j q + ∑ m ∈ Finset.range j, curvUNormSq4 g4 U m q) := by
        rw [Finset.mul_sum]
        have hterm_le : ∀ i ∈ Finset.range j,
            curvUNorm4 g4 U j q * (curvUNorm4 g4 U i q * curvUNorm4 g4 U (j - 1 - i) q) ≤
              C_low * (-s) ^ (-(60 : ℝ) / 100) *
                (curvUNormSq4 g4 U j q + ∑ m ∈ Finset.range j, curvUNormSq4 g4 U m q) := by
          intro i hi
          have hi_lt : i < j := Finset.mem_range.mp hi
          let r_low := min i (j - 1 - i)
          let r_hi := max i (j - 1 - i)
          have hr_low_le : r_low ≤ (j - 1) / 2 := by dsimp only [r_low]; omega
          have hr_hi_lt : r_hi < j := by dsimp only [r_hi]; omega
          have hprod_comm :
              curvUNorm4 g4 U i q * curvUNorm4 g4 U (j - 1 - i) q =
                curvUNorm4 g4 U r_low q * curvUNorm4 g4 U r_hi q := by
            rcases le_total i (j - 1 - i) with hle | hge
            · dsimp only [r_low, r_hi]; rw [min_eq_left hle, max_eq_right hle]
            · dsimp only [r_low, r_hi]; rw [min_eq_right hge, max_eq_left hge, mul_comm]
          rw [hprod_comm]
          have hq0_ge : -s ≤ -q 0 := by
            dsimp only [q]; rw [mkSpacetimePt4_zero]; linarith only [hδ_pos]
          have hlow_q : curvUNorm4 g4 U r_low q ≤ C_low * (-s) ^ (-(60 : ℝ) / 100) := by
            refine le_trans (hlow_pt r_low hr_low_le q hq_semi)
              (mul_le_mul_of_nonneg_left ?_ hC_low)
            exact Real.rpow_le_rpow_of_nonpos hτ_pos hq0_ge (by norm_num)
          have hfj_nn : 0 ≤ curvUNorm4 g4 U j q := genObserverNorm4_nonneg _ _ _ _
          have hfhi_nn : 0 ≤ curvUNorm4 g4 U r_hi q := genObserverNorm4_nonneg _ _ _ _
          have hamgm : curvUNorm4 g4 U j q * curvUNorm4 g4 U r_hi q ≤
              curvUNormSq4 g4 U j q + curvUNormSq4 g4 U r_hi q := by
            have hsq_j := (hpt_coerc_j q hq_semi).2.2.1
            have hsq_hi := ((hreg_all r_hi).2.2.2.1 q hq_semi).2.2.1
            nlinarith [sq_nonneg (curvUNorm4 g4 U j q - curvUNorm4 g4 U r_hi q),
              hfj_nn, hfhi_nn, hsq_j, hsq_hi]
          have hhi_in_sum : curvUNormSq4 g4 U r_hi q ≤
              ∑ m ∈ Finset.range j, curvUNormSq4 g4 U m q :=
            Finset.single_le_sum (fun m _ => ((hreg_all m).2.2.2.1 q hq_semi).2.1)
              (Finset.mem_range.mpr hr_hi_lt)
          calc curvUNorm4 g4 U j q * (curvUNorm4 g4 U r_low q * curvUNorm4 g4 U r_hi q)
              = curvUNorm4 g4 U r_low q * (curvUNorm4 g4 U j q * curvUNorm4 g4 U r_hi q) := by
                ring
            _ ≤ (C_low * (-s) ^ (-(60 : ℝ) / 100)) *
                (curvUNormSq4 g4 U j q + ∑ m ∈ Finset.range j, curvUNormSq4 g4 U m q) :=
              mul_le_mul hlow_q (le_trans hamgm (by linarith only [hhi_in_sum]))
                (mul_nonneg hfj_nn hfhi_nn)
                (mul_nonneg hC_low (Real.rpow_nonneg hτ_pos.le _))
        calc ∑ i ∈ Finset.range j,
              curvUNorm4 g4 U j q * (curvUNorm4 g4 U i q * curvUNorm4 g4 U (j - 1 - i) q)
            ≤ ∑ _i ∈ Finset.range j,
                C_low * (-s) ^ (-(60 : ℝ) / 100) *
                  (curvUNormSq4 g4 U j q + ∑ m ∈ Finset.range j, curvUNormSq4 g4 U m q) :=
              Finset.sum_le_sum hterm_le
          _ = (j : ℝ) * C_low * (-s) ^ (-(60 : ℝ) / 100) *
                (curvUNormSq4 g4 U j q + ∑ m ∈ Finset.range j, curvUNormSq4 g4 U m q) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have hS_j_nn := (hpt_coerc_j q hq_semi).2.1
      have hS_sum_nn : 0 ≤ ∑ m ∈ Finset.range j, curvUNormSq4 g4 U m q :=
        Finset.sum_nonneg fun m _ => ((hreg_all m).2.2.2.1 q hq_semi).2.1
      have hfl_j_nn := (hpt_coerc_j q hq_semi).2.2.2.2.2
      have hfl_sum_nn : 0 ≤ ∑ m ∈ Finset.range j, curvUFluxDensity4 g4 U m q :=
        Finset.sum_nonneg fun m _ => ((hreg_all m).2.2.2.1 q hq_semi).2.2.2.2.2
      have hinner_le :
          ((8 * (j : ℝ) + 18) * unitObserverDeformationNorm4 g4 U q) * curvUNormSq4 g4 U j q +
            C_j * curvUNorm4 g4 U j q *
              (∑ i ∈ Finset.range j,
                curvUNorm4 g4 U i q * curvUNorm4 g4 U (j - 1 - i) q) ≤
          ((8 * (j : ℝ) + 18) * H_U + C_j * (j : ℝ) * C_low * (-s) ^ (-(60 : ℝ) / 100)) *
            (curvUNormSq4 g4 U j q + ∑ m ∈ Finset.range j, curvUNormSq4 g4 U m q) := by
        have hd1 : ((8 * (j : ℝ) + 18) * unitObserverDeformationNorm4 g4 U q) *
            curvUNormSq4 g4 U j q ≤
            ((8 * (j : ℝ) + 18) * H_U) *
              (curvUNormSq4 g4 U j q + ∑ m ∈ Finset.range j, curvUNormSq4 g4 U m q) := by
          have hm1 : (8 * (j : ℝ) + 18) * unitObserverDeformationNorm4 g4 U q ≤
              (8 * (j : ℝ) + 18) * H_U :=
            mul_le_mul_of_nonneg_left hdef_q (by positivity)
          calc ((8 * (j : ℝ) + 18) * unitObserverDeformationNorm4 g4 U q) *
                curvUNormSq4 g4 U j q
              ≤ ((8 * (j : ℝ) + 18) * H_U) * curvUNormSq4 g4 U j q :=
                mul_le_mul_of_nonneg_right hm1 hS_j_nn
            _ ≤ ((8 * (j : ℝ) + 18) * H_U) *
                (curvUNormSq4 g4 U j q + ∑ m ∈ Finset.range j, curvUNormSq4 g4 U m q) :=
                mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hS_sum_nn)
                  (mul_nonneg (by positivity) hHU_pos.le)
        have hd2 : C_j * curvUNorm4 g4 U j q *
            (∑ i ∈ Finset.range j,
              curvUNorm4 g4 U i q * curvUNorm4 g4 U (j - 1 - i) q) ≤
            (C_j * (j : ℝ) * C_low * (-s) ^ (-(60 : ℝ) / 100)) *
              (curvUNormSq4 g4 U j q + ∑ m ∈ Finset.range j, curvUNormSq4 g4 U m q) := by
          have hm := mul_le_mul_of_nonneg_left hquad_le hCj_nn
          linarith only [hm]
        linarith only [hd1, hd2]
      have hcoerc_sum :
          sliceSpatialDensity4 g4 q *
            (curvUNormSq4 g4 U j q + ∑ m ∈ Finset.range j, curvUNormSq4 g4 U m q) ≤
          8 * B_const * (-s) ^ (-(1 : ℝ) / 10000) *
            (curvUFluxDensity4 g4 U j q + ∑ m ∈ Finset.range j, curvUFluxDensity4 g4 U m q) := by
        rw [mul_add, Finset.mul_sum, mul_add, Finset.mul_sum]
        exact add_le_add (hcoerc_m j) (Finset.sum_le_sum fun m _ => hcoerc_m m)
      have hrp_1 : (-s) ^ (-(1 : ℝ) / 10000) ≤ (-s) ^ (-(6001 : ℝ) / 10000) :=
        Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ_le1 (by norm_num)
      have hrp_2 : (-s) ^ (-(60 : ℝ) / 100) * (-s) ^ (-(1 : ℝ) / 10000) =
          (-s) ^ (-(6001 : ℝ) / 10000) := by
        rw [← Real.rpow_add hτ_pos]; norm_num
      have hcoef_le :
          Λ * (((8 * (j : ℝ) + 18) * H_U +
              C_j * (j : ℝ) * C_low * (-s) ^ (-(60 : ℝ) / 100)) *
            (8 * B_const * (-s) ^ (-(1 : ℝ) / 10000))) ≤ α_fn s := by
        have hexp1 :
            ((8 * (j : ℝ) + 18) * H_U +
                C_j * (j : ℝ) * C_low * (-s) ^ (-(60 : ℝ) / 100)) *
              ((-s) ^ (-(1 : ℝ) / 10000)) ≤
            ((8 * (j : ℝ) + 18) * H_U + C_j * (j : ℝ) * C_low) *
              (-s) ^ (-(6001 : ℝ) / 10000) := by
          have h1 : (8 * (j : ℝ) + 18) * H_U * (-s) ^ (-(1 : ℝ) / 10000) ≤
              (8 * (j : ℝ) + 18) * H_U * (-s) ^ (-(6001 : ℝ) / 10000) :=
            mul_le_mul_of_nonneg_left hrp_1 (mul_nonneg (by positivity) hHU_pos.le)
          have h2 : C_j * (j : ℝ) * C_low * (-s) ^ (-(60 : ℝ) / 100) *
              (-s) ^ (-(1 : ℝ) / 10000) =
              C_j * (j : ℝ) * C_low * (-s) ^ (-(6001 : ℝ) / 10000) := by
            rw [mul_assoc (C_j * (j : ℝ) * C_low), hrp_2]
          linarith only [h1, h2]
        have hm := mul_le_mul_of_nonneg_left hexp1
          (by positivity : 0 ≤ 8 * Λ * B_const)
        dsimp only [α_fn, K_bulk, H_U, B_const]
        linarith only [hm]
      have habs_le := le_trans (le_abs_self _) hdiv_q
      calc ∑ lam : Fin 4, pderivE4 lam (J lam) q
          ≤ Real.sqrt (- (g4 q).det) *
              (((8 * (j : ℝ) + 18) * H_U +
                C_j * (j : ℝ) * C_low * (-s) ^ (-(60 : ℝ) / 100)) *
              (curvUNormSq4 g4 U j q + ∑ m ∈ Finset.range j, curvUNormSq4 g4 U m q)) :=
            le_trans habs_le (mul_le_mul_of_nonneg_left hinner_le (Real.sqrt_nonneg _))
        _ ≤ (Λ * sliceSpatialDensity4 g4 q) *
              (((8 * (j : ℝ) + 18) * H_U +
                C_j * (j : ℝ) * C_low * (-s) ^ (-(60 : ℝ) / 100)) *
              (curvUNormSq4 g4 U j q + ∑ m ∈ Finset.range j, curvUNormSq4 g4 U m q)) :=
            mul_le_mul_of_nonneg_right hsqrt_le
              (mul_nonneg (add_nonneg (mul_nonneg (by positivity) hHU_pos.le)
                (mul_nonneg (mul_nonneg (mul_nonneg hCj_nn (Nat.cast_nonneg j)) hC_low)
                  (Real.rpow_nonneg hτ_pos.le _)))
                (add_nonneg hS_j_nn hS_sum_nn))
        _ = Λ * ((8 * (j : ℝ) + 18) * H_U +
                C_j * (j : ℝ) * C_low * (-s) ^ (-(60 : ℝ) / 100)) *
              (sliceSpatialDensity4 g4 q *
                (curvUNormSq4 g4 U j q + ∑ m ∈ Finset.range j, curvUNormSq4 g4 U m q)) := by
            ring
        _ ≤ Λ * ((8 * (j : ℝ) + 18) * H_U +
                C_j * (j : ℝ) * C_low * (-s) ^ (-(60 : ℝ) / 100)) *
              (8 * B_const * (-s) ^ (-(1 : ℝ) / 10000) *
                (curvUFluxDensity4 g4 U j q +
                  ∑ m ∈ Finset.range j, curvUFluxDensity4 g4 U m q)) :=
            mul_le_mul_of_nonneg_left hcoerc_sum
              (mul_nonneg hΛ_pos.le (add_nonneg (mul_nonneg (by positivity) hHU_pos.le)
                (mul_nonneg (mul_nonneg (mul_nonneg hCj_nn (Nat.cast_nonneg j)) hC_low)
                  (Real.rpow_nonneg hτ_pos.le _))))
        _ = (Λ * (((8 * (j : ℝ) + 18) * H_U +
                C_j * (j : ℝ) * C_low * (-s) ^ (-(60 : ℝ) / 100)) *
              (8 * B_const * (-s) ^ (-(1 : ℝ) / 10000)))) *
              (curvUFluxDensity4 g4 U j q +
                ∑ m ∈ Finset.range j, curvUFluxDensity4 g4 U m q) := by ring
        _ ≤ α_fn s *
              (curvUFluxDensity4 g4 U j q +
                ∑ m ∈ Finset.range j, curvUFluxDensity4 g4 U m q) :=
            mul_le_mul_of_nonneg_right hcoef_le (add_nonneg hfl_j_nn hfl_sum_nn)
    have hball_sub : Metric.closedBall (0 : Vec3) (-s) ⊆
        Metric.closedBall (0 : Vec3) (-(s - δ)) :=
      Metric.closedBall_subset_closedBall (by linarith only [hδ_pos])
    have hslice_sd : ∀ m : ℕ,
        IntegrableOn (fun x => curvUFluxDensity4 g4 U m (mkSpacetimePt4 (s - δ) x))
          (Metric.closedBall (0 : Vec3) (-(s - δ))) volume := by
      intro m
      have hsub_m : ∀ x ∈ Metric.closedBall (0 : Vec3) (-(s - δ)),
          mkSpacetimePt4 (s - δ) x ∈ semiClosedCone4 A.a := fun x hx =>
        ⟨by simpa only [mkSpacetimePt4_zero] using hsd_in.1,
         by simpa only [mkSpacetimePt4_zero] using hsd_in.2,
         by simpa only [spatialPart4_mkSpacetimePt4, mkSpacetimePt4_zero,
           Metric.mem_closedBall, dist_zero_right] using hx⟩
      exact (((hreg_all m).2.2.1 0).1.comp
        (continuous_mkSpacetimePt4_slice (s - δ)).continuousOn hsub_m).integrableOn_compact
        (isCompact_closedBall 0 (-(s - δ)))
    have hmono_m : ∀ m : ℕ,
        (∫ x in Metric.closedBall (0 : Vec3) (-s),
          curvUFluxDensity4 g4 U m (mkSpacetimePt4 (s - δ) x)) ≤
        sliceCurvUFluxSq4 g4 U m (s - δ) := by
      intro m
      unfold sliceCurvUFluxSq4
      refine setIntegral_mono_set (hslice_sd m)
        (ae_restrict_of_forall_mem measurableSet_closedBall fun x hx => ?_)
        (Eventually.of_forall hball_sub)
      have hq_m : mkSpacetimePt4 (s - δ) x ∈ semiClosedCone4 A.a :=
        ⟨by simpa only [mkSpacetimePt4_zero] using hsd_in.1,
         by simpa only [mkSpacetimePt4_zero] using hsd_in.2,
         by simpa only [spatialPart4_mkSpacetimePt4, mkSpacetimePt4_zero,
           Metric.mem_closedBall, dist_zero_right] using hx⟩
      exact ((hreg_all m).2.2.2.1 _ hq_m).2.2.2.2.2
    have hi_lhs : IntegrableOn
        (fun x => ∑ lam : Fin 4, pderivE4 lam (J_δ lam) (mkSpacetimePt4 s x))
        (Metric.closedBall (0 : Vec3) (-s)) volume := by
      have hc : ContinuousOn
          (fun x => ∑ lam : Fin 4, pderivE4 lam (J_δ lam) (mkSpacetimePt4 s x))
          (Metric.closedBall (0 : Vec3) (-s)) :=
        (continuousOn_finsetSum _ fun lam _ =>
          (contDiffOn_pderivE4 hUδ_open (n := 0) (hJδ_cd1 lam) lam).continuousOn).comp
          (continuous_mkSpacetimePt4_slice s).continuousOn (hslice_Uδ s hs)
      exact hc.integrableOn_compact (isCompact_closedBall 0 (-s))
    have hi_sum : IntegrableOn
        (fun x => ∑ m ∈ Finset.range j, curvUFluxDensity4 g4 U m (mkSpacetimePt4 (s - δ) x))
        (Metric.closedBall (0 : Vec3) (-s)) volume :=
      integrable_finsetSum _ fun m _ => (hslice_sd m).mono_set hball_sub
    have hi_rhs : IntegrableOn
        (fun x => α_fn s * (curvUFluxDensity4 g4 U j (mkSpacetimePt4 (s - δ) x) +
          ∑ m ∈ Finset.range j, curvUFluxDensity4 g4 U m (mkSpacetimePt4 (s - δ) x)))
        (Metric.closedBall (0 : Vec3) (-s)) volume :=
      (((hslice_sd j).mono_set hball_sub).add hi_sum).const_mul (α_fn s)
    have hm_int := setIntegral_mono_on (μ := volume) hi_lhs hi_rhs
      measurableSet_closedBall hpt_x
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add ((hslice_sd j).mono_set hball_sub) hi_sum,
      MeasureTheory.integral_finsetSum _
        (fun m _ => (hslice_sd m).mono_set hball_sub)] at hm_int
    exact le_trans hm_int (mul_le_mul_of_nonneg_left
      (add_le_add (hmono_m j) (Finset.sum_le_sum fun m _ => hmono_m m)) (hα_nn s hs))
  have hbulk_int_le :
      (∫ s in t₁..t, ∫ x in Metric.closedBall (0 : Vec3) (-s),
        ∑ lam : Fin 4, pderivE4 lam (J_δ lam) (mkSpacetimePt4 s x)) ≤
      ∫ s in t₁..t, α_fn s *
        (sliceCurvUFluxSq4 g4 U j (s - δ) +
          ∑ m ∈ Finset.range j, sliceCurvUFluxSq4 g4 U m (s - δ)) := by
    have hsub_c : ContinuousOn
        (fun s => α_fn s * (sliceCurvUFluxSq4 g4 U j (s - δ) +
          ∑ m ∈ Finset.range j, sliceCurvUFluxSq4 g4 U m (s - δ)))
        (Icc t₁ t) := by
      have hsh_s : MapsTo (fun s : ℝ => s - δ) (Icc t₁ t) (Icc (t₁ - δ) (t - δ)) :=
        fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have ht1d : -A.a < t₁ - δ := by dsimp only [t₁]; linarith [hδ_le_a4, A.ha_pos]
      have htd0 : t - δ < 0 := by linarith [ht_lt0, hδ_pos]
      refine hα_cont.mul ?_
      refine ((hflux_cont_j (t₁ - δ) (t - δ) ht1d (by dsimp only [t₁]; linarith [ht_ge]) htd0).comp
        (continuousOn_id.sub continuousOn_const) hsh_s).add ?_
      exact continuousOn_finsetSum _ fun m _ =>
        (((hreg_all m).2.2.2.2.2.1 (t₁ - δ) (t - δ) ht1d (by dsimp only [t₁]; linarith [ht_ge]) htd0).comp
          (continuousOn_id.sub continuousOn_const) hsh_s)
    exact intervalIntegral.integral_mono_on ht_ge
      ((hbulk_s_cont.mono (by rw [Set.uIcc_of_le ht_ge])).intervalIntegrable)
      ((hsub_c.mono (by rw [Set.uIcc_of_le ht_ge])).intervalIntegrable)
      hbulk_pt_s
  dsimp only [t₁, α_fn] at hftc hbulk_int_le
  linarith only [hftc, hbulk_int_le]

/-- **Integrated `G_U` Ranked Curvature Flux Grönwall Step (`sliceCurvUFlux_gronwall_step`)**:
If every low rank `k ≤ (j - 1) / 2` satisfies `curvUNorm4 g4 U k q ≤ C_low * (-q 0) ^ (-60 / 100)`
on `semiClosedCone4 A.a` and every strictly lower flux `sliceCurvUFluxSq4 g4 U m s` (`m < j`)
is bounded by `M_sub` on `[-A.a / 2, 0)`, then `sliceCurvUFluxSq4 g4 U j t` and
`sliceCurvUFlux4 g4 U j t` are uniformly bounded on `[-A.a / 2, 0)` without needing any
differentiability of `U` on the lateral boundary `‖x‖ = -t`. -/
theorem sliceCurvUFlux_gronwall_step {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4)
    {y_tip : Vec3}
    (htip_tend0 : Filter.Tendsto (fun s => patchPos4 A.Z (s, y_tip))
      (nhdsWithin (patchStopTime R A.𝒟_open A.Z y_tip)
        (Iio (patchStopTime R A.𝒟_open A.Z y_tip)))
      (nhds (0 : SpacetimePt4)))
    (hoff_tip_lat : ∀ y ∈ Metric.ball (0 : Vec3) A.a, y ≠ y_tip →
      (patchStopTime R A.𝒟_open A.Z y, y) ∈ A.𝒟_open ∧
      patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y) ∈ shrinkingCone4 R ∧
      ‖spatialPart4 (patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y))‖ =
        -(patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y)) 0)
    (j : ℕ) {C_low M_sub : ℝ} (hC_low : 0 ≤ C_low) (hM_sub : 0 ≤ M_sub)
    (hlow_pt : ∀ k ≤ (j - 1) / 2, ∀ q ∈ semiClosedCone4 A.a,
      curvUNorm4 (dev.pullbackMetric Φ) (patchNormalVec4 R A.a A.𝒟_open A.Z y_tip) k q ≤
        C_low * (-q 0) ^ (-(60 : ℝ) / 100))
    (hsub_flux : ∀ m < j, ∀ s ∈ Ico (-A.a / 2) (0 : ℝ),
      sliceCurvUFluxSq4 (dev.pullbackMetric Φ)
        (patchNormalVec4 R A.a A.𝒟_open A.Z y_tip) m s ≤ M_sub) :
    let g4 := dev.pullbackMetric Φ
    let U := patchNormalVec4 R A.a A.𝒟_open A.Z y_tip
    ∃ M_j : ℝ, 0 ≤ M_j ∧
      ∀ t ∈ Ico (-A.a / 2) (0 : ℝ),
        sliceCurvUFluxSq4 g4 U j t ≤ M_j ∧
        sliceCurvUFlux4 g4 U j t ≤ Real.sqrt M_j := by
  intro g4 U
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hreg_all := fun m : ℕ =>
    curvU_regularity_and_flux_bounds dev hR hΛ W A htip_tend0 hoff_tip_lat m
  obtain ⟨_, _, hJ_reg, _, hlat_out, hflux_cont_j, _⟩ := hreg_all j
  obtain ⟨C_j, hCj_nn, hdiv_vac⟩ := abs_coordDiv_densitized_rankedCurvCurrent4_le j
  obtain ⟨hslab_all, _⟩ :=
    curvUNorm4_lower_slab_and_low_rank_bounds dev hR hΛ W A htip_tend0 hoff_tip_lat
  obtain ⟨M_init, hMinit_nn, _, hinit_le⟩ := hslab_all j
  let t₁ : ℝ := -A.a / 2
  have ht₁_gt : -A.a < t₁ := by dsimp only [t₁]; linarith [A.ha_pos]
  have ht₁_lt0 : t₁ < 0 := by dsimp only [t₁]; linarith [A.ha_pos]
  have ht₁_ge_R : -R ≤ t₁ := by dsimp only [t₁]; linarith [A.ha_pos, A.ha_le_R]
  let K_bulk : ℝ :=
    8 * Λ * (A.C_boot * (max R 1) ^ ((1 : ℝ) / 10000)) *
      ((8 * (j : ℝ) + 18) * (8 * Λ * A.a)⁻¹ + C_j * (j : ℝ) * C_low)
  have hKb_nn : 0 ≤ K_bulk := by
    dsimp only [K_bulk]
    have hBc_nn : 0 ≤ A.C_boot * (max R 1) ^ ((1 : ℝ) / 10000) :=
      mul_nonneg (le_trans zero_le_one A.hC_boot) (Real.rpow_nonneg (by positivity) _)
    have hHU_nn : 0 ≤ (8 * Λ * A.a)⁻¹ :=
      inv_nonneg.mpr (mul_nonneg (mul_nonneg (by norm_num) hΛ_pos.le) A.ha_pos.le)
    exact mul_nonneg (mul_nonneg (by positivity) hBc_nn)
      (add_nonneg (mul_nonneg (by positivity) hHU_nn)
        (mul_nonneg (mul_nonneg hCj_nn (Nat.cast_nonneg j)) hC_low))
  let M₀ : ℝ := M_init + (j : ℝ) * M_sub + 1
  have hM₀_nn : 0 ≤ M₀ := by
    dsimp only [M₀]
    exact add_nonneg (add_nonneg hMinit_nn (mul_nonneg (Nat.cast_nonneg j) hM_sub)) zero_le_one
  let M_j : ℝ := Real.exp (K_bulk * (100 * (max R 1) ^ ((3999 : ℝ) / 10000))) * M₀
  refine ⟨M_j, mul_nonneg (Real.exp_pos _).le hM₀_nn, ?_⟩
  intro t_goal ht_goal
  suffices hsq : sliceCurvUFluxSq4 g4 U j t_goal ≤ M_j by
    exact ⟨hsq, Real.sqrt_le_sqrt hsq⟩
  let r : ℝ := -t_goal
  have hr_pos : 0 < r := neg_pos.mpr ht_goal.2
  have ht_goal_eq : -r = t_goal := neg_neg t_goal
  let J : Fin 4 → SpacetimePt4 → ℝ :=
    fun lam q => Real.sqrt (- (g4 q).det) * rankedCurvCurrent4 g4 U j q lam
  let α_fn : ℝ → ℝ := fun s => K_bulk * (-s) ^ (-(6001 : ℝ) / 10000)
  have hα_cont : ContinuousOn α_fn (Icc t₁ (-r)) := by
    refine continuousOn_const.mul ((continuousOn_id.neg).rpow_const fun s hs => Or.inl ?_)
    exact ne_of_gt (by dsimp; linarith [hs.2, hr_pos])
  have hα_nn : ∀ s ∈ Icc t₁ (-r), 0 ≤ α_fn s := fun s hs =>
    mul_nonneg hKb_nn (Real.rpow_nonneg (by linarith [hs.2, hr_pos]) _)
  have hint_ineq : ∀ t ∈ Icc t₁ (-r),
      sliceCurvUFluxSq4 g4 U j t ≤
        sliceCurvUFluxSq4 g4 U j t₁ +
          ∫ s in t₁..t, α_fn s *
            (sliceCurvUFluxSq4 g4 U j s +
              ∑ m ∈ Finset.range j, sliceCurvUFluxSq4 g4 U m s) := by
    intro t ht
    let δ_max : ℝ := min (r / 2) (A.a / 4)
    have hδm_pos : 0 < δ_max := lt_min (half_pos hr_pos) (by linarith [A.ha_pos])
    let E_param : ℝ → ℝ → ℝ := fun s δ =>
      ∫ x in Metric.closedBall (0 : Vec3) (-s), J 0 (mkSpacetimePt4 (s - δ) x)
    let Bulk_param : ℝ → ℝ := fun δ =>
      ∫ s in t₁..t, α_fn s *
        (sliceCurvUFluxSq4 g4 U j (s - δ) +
          ∑ m ∈ Finset.range j, sliceCurvUFluxSq4 g4 U m (s - δ))
    let Bnd_param : ℝ → ℝ := fun δ =>
      ∫ s in t₁..t, (-s) ^ 2 * ∫ om : Metric.sphere (0 : Vec3) 1,
        (J 0 (mkSpacetimePt4 (s - δ) ((-s) • (om : Vec3))) +
          ∑ i : Fin 3, (om : Vec3) i *
            J (spatialIdx4 i) (mkSpacetimePt4 (s - δ) ((-s) • (om : Vec3))))
        ∂sphereMeasure3
    have hfor_pos_δ : ∀ δ ∈ Ioc (0 : ℝ) δ_max,
        E_param t δ ≤ E_param t₁ δ + Bulk_param δ - Bnd_param δ := fun δ hδ =>
      shifted_sliceCurvUFlux_step_le dev hR hΛ W A htip_tend0 hoff_tip_lat j hCj_nn hC_low
        hdiv_vac hlow_pt ht.1 (by linarith [ht.2, hr_pos]) hδ.1
        (le_trans hδ.2 (min_le_right _ _))
    have hE_cont_δ : ∀ s ∈ Icc t₁ t, ContinuousOn (E_param s) (Icc 0 δ_max) := by
      intro s hs
      have hτ_pos : 0 < -s := by linarith [hs.2, ht.2, hr_pos]
      have heq_E : ∀ δ ∈ Icc 0 δ_max,
          E_param s δ = (-s) ^ 3 * ∫ y in Metric.closedBall (0 : Vec3) 1,
            J 0 (mkSpacetimePt4 (s - δ) ((-s) • y)) := fun δ _ =>
        setIntegral_closedBall_smul hτ_pos _
      refine ContinuousOn.congr ?_ heq_E
      let g_δ : ℝ × Vec3 → SpacetimePt4 := fun p => mkSpacetimePt4 (s - p.1) ((-s) • p.2)
      have hgδ_c : Continuous g_δ := by
        have h1 : g_δ = fun p : ℝ × Vec3 =>
            (s - p.1) • basisE4 0 + ∑ k : Fin 3, (-s * p.2 k) • basisE4 (spatialIdx4 k) := by
          ext p μ; dsimp only [g_δ]; rw [mkSpacetimePt4_eq_basis_sum]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [h1]
        exact ((continuous_const.sub continuous_fst).smul continuous_const).add
          (continuous_finsetSum _ fun k _ =>
            ((continuous_const.mul
              (((EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).continuous).comp continuous_snd)).smul
              continuous_const))
      have hgδ_m : MapsTo g_δ (Icc 0 δ_max ×ˢ Metric.closedBall (0 : Vec3) 1)
          (semiClosedCone4 A.a) := by
        rintro ⟨δ, y⟩ ⟨hδ, hy⟩
        have hδ_a4 : δ ≤ A.a / 4 := le_trans hδ.2 (min_le_right _ _)
        simp only [Metric.mem_closedBall, dist_zero_right] at hy
        refine ⟨by dsimp only [g_δ]; rw [mkSpacetimePt4_zero]; dsimp only [t₁] at hs; linarith [hs.1, hδ_a4, A.ha_pos],
          by dsimp only [g_δ]; rw [mkSpacetimePt4_zero]; linarith [hs.2, ht.2, hr_pos, hδ.1], ?_⟩
        dsimp only [g_δ]
        rw [spatialPart4_mkSpacetimePt4, mkSpacetimePt4_zero, norm_smul,
          Real.norm_of_nonneg hτ_pos.le]
        have h1 : -s * ‖y‖ ≤ -s * 1 := mul_le_mul_of_nonneg_left hy hτ_pos.le
        linarith only [h1, hδ.1]
      exact continuousOn_const.mul
        (continuousOn_setIntegral_closedBall (isCompact_Icc : IsCompact (Icc 0 δ_max)) 0 1
          ((hJ_reg 0).1.comp hgδ_c.continuousOn hgδ_m))
    have hBulk_cont_δ : ContinuousOn Bulk_param (Icc 0 δ_max) := by
      dsimp only [Bulk_param]
      refine continuousOn_intervalIntegral_compact
        (K := Icc (0 : ℝ) δ_max) isCompact_Icc ht.1
        (F := fun p : ℝ × ℝ => α_fn p.2 *
          (sliceCurvUFluxSq4 g4 U j (p.2 - p.1) +
            ∑ m ∈ Finset.range j, sliceCurvUFluxSq4 g4 U m (p.2 - p.1))) ?_
      have hsh2_m : MapsTo (fun p : ℝ × ℝ => p.2 - p.1) (Icc 0 δ_max ×ˢ Icc t₁ t)
          (Icc (t₁ - δ_max) t) := by
        rintro ⟨δ, s⟩ ⟨hδ, hs⟩
        exact ⟨by linarith [hs.1, hδ.2], by linarith [hs.2, hδ.1]⟩
      have ht1dm : -A.a < t₁ - δ_max := by
        have h1 : δ_max ≤ A.a / 4 := min_le_right _ _
        dsimp only [t₁]; linarith [h1, A.ha_pos]
      have ht0 : t < 0 := by linarith [ht.2, hr_pos]
      have hα_p : ContinuousOn (fun p : ℝ × ℝ => α_fn p.2) (Icc 0 δ_max ×ˢ Icc t₁ t) :=
        (hα_cont.mono (fun s hs => ⟨hs.1, le_trans hs.2 ht.2⟩)).comp continuousOn_snd
          (fun _ hp => hp.2)
      refine hα_p.mul ?_
      refine ((hflux_cont_j (t₁ - δ_max) t ht1dm (by linarith [ht.1, hδm_pos]) ht0).comp
        (continuousOn_snd.sub continuousOn_fst) hsh2_m).add ?_
      exact continuousOn_finsetSum _ fun m _ =>
        (((hreg_all m).2.2.2.2.2.1 (t₁ - δ_max) t ht1dm (by linarith [ht.1, hδm_pos]) ht0).comp
          (continuousOn_snd.sub continuousOn_fst) hsh2_m)
    have hBnd_cont_δ : ContinuousOn Bnd_param (Icc 0 δ_max) := by
      dsimp only [Bnd_param]
      refine continuousOn_intervalIntegral_compact
        (K := Icc (0 : ℝ) δ_max) isCompact_Icc ht.1
        (F := fun p : ℝ × ℝ => (-p.2) ^ 2 * ∫ om : Metric.sphere (0 : Vec3) 1,
          (J 0 (mkSpacetimePt4 (p.2 - p.1) ((-p.2) • (om : Vec3))) +
            ∑ i : Fin 3, (om : Vec3) i *
              J (spatialIdx4 i) (mkSpacetimePt4 (p.2 - p.1) ((-p.2) • (om : Vec3))))
          ∂sphereMeasure3) ?_
      refine ((continuousOn_snd.neg).pow 2).mul ?_
      let K_ds : Set (ℝ × ℝ) := Icc 0 δ_max ×ˢ Icc t₁ t
      have hKds_cpt : IsCompact K_ds :=
        (isCompact_Icc : IsCompact (Icc 0 δ_max)).prod (isCompact_Icc : IsCompact (Icc t₁ t))
      let G_sph : (ℝ × ℝ) × Metric.sphere (0 : Vec3) 1 → ℝ := fun p =>
        J 0 (mkSpacetimePt4 (p.1.2 - p.1.1) ((-p.1.2) • (p.2 : Vec3))) +
          ∑ i : Fin 3, (p.2 : Vec3) i *
            J (spatialIdx4 i) (mkSpacetimePt4 (p.1.2 - p.1.1) ((-p.1.2) • (p.2 : Vec3)))
      have hpt_g : Continuous (fun p : (ℝ × ℝ) × Metric.sphere (0 : Vec3) 1 =>
          mkSpacetimePt4 (p.1.2 - p.1.1) ((-p.1.2) • (p.2 : Vec3))) := by
        have h1 : (fun p : (ℝ × ℝ) × Metric.sphere (0 : Vec3) 1 =>
            mkSpacetimePt4 (p.1.2 - p.1.1) ((-p.1.2) • (p.2 : Vec3))) =
            fun p => (p.1.2 - p.1.1) • basisE4 0 +
              ∑ k : Fin 3, (-p.1.2 * (p.2 : Vec3) k) • basisE4 (spatialIdx4 k) := by
          ext p μ; rw [mkSpacetimePt4_eq_basis_sum]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [h1]
        exact (((continuous_snd.comp continuous_fst).sub
            (continuous_fst.comp continuous_fst)).smul continuous_const).add
          (continuous_finsetSum _ fun k _ =>
            ((((continuous_snd.comp continuous_fst).neg.mul
              (((EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).continuous).comp
                (continuous_subtype_val.comp continuous_snd))).smul continuous_const)))
      have hpt_gm : MapsTo (fun p : (ℝ × ℝ) × Metric.sphere (0 : Vec3) 1 =>
          mkSpacetimePt4 (p.1.2 - p.1.1) ((-p.1.2) • (p.2 : Vec3)))
          (K_ds ×ˢ (Set.univ : Set (Metric.sphere (0 : Vec3) 1)))
          (semiClosedCone4 A.a) := by
        rintro ⟨⟨δ, s⟩, om⟩ ⟨⟨hδ, hs⟩, _⟩
        have hτ_pos : 0 < -s := by linarith [hs.2, ht.2, hr_pos]
        have hδ_a4 : δ ≤ A.a / 4 := le_trans hδ.2 (min_le_right _ _)
        refine ⟨by rw [mkSpacetimePt4_zero]; dsimp only [t₁] at hs; linarith [hs.1, hδ_a4, A.ha_pos],
          by rw [mkSpacetimePt4_zero]; linarith [hs.2, ht.2, hr_pos, hδ.1], ?_⟩
        rw [spatialPart4_mkSpacetimePt4, mkSpacetimePt4_zero, norm_smul,
          Real.norm_of_nonneg hτ_pos.le]
        have hom1 : ‖(om : Vec3)‖ = 1 := by simp
        rw [hom1, mul_one]; linarith only [hδ.1]
      have hGsph_c : ContinuousOn G_sph
          (K_ds ×ˢ (Set.univ : Set (Metric.sphere (0 : Vec3) 1))) := by
        refine ((hJ_reg 0).1.comp hpt_g.continuousOn hpt_gm).add
          (continuousOn_finsetSum _ fun i _ => ?_)
        exact ((((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous).comp
          (continuous_subtype_val.comp continuous_snd)).continuousOn).mul
          ((hJ_reg (spatialIdx4 i)).1.comp hpt_g.continuousOn hpt_gm)
      exact continuousOn_integral_sphereMeasure3 hKds_cpt (F := G_sph) hGsph_c
    let δ_seq : ℕ → ℝ := fun n => δ_max / ((n : ℝ) + 2)
    have hδ_tend : Filter.Tendsto δ_seq Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [δ_seq, div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul h1
    have hδ_in_Ioc : ∀ n : ℕ, δ_seq n ∈ Ioc (0 : ℝ) δ_max := fun n => by
      have hden : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨div_pos hδm_pos (by positivity), div_le_self hδm_pos.le hden⟩
    have hδ_in_Icc : ∀ n : ℕ, δ_seq n ∈ Icc (0 : ℝ) δ_max :=
      fun n => Ioc_subset_Icc_self (hδ_in_Ioc n)
    have h0_mem : (0 : ℝ) ∈ Icc 0 δ_max := ⟨le_rfl, hδm_pos.le⟩
    have ht_lhs : Filter.Tendsto (fun n => E_param t (δ_seq n))
        Filter.atTop (nhds (E_param t 0)) :=
      ((hE_cont_δ t ⟨ht.1, le_rfl⟩).continuousWithinAt h0_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ_tend
          (Eventually.of_forall hδ_in_Icc))
    have ht_rhs : Filter.Tendsto
        (fun n => E_param t₁ (δ_seq n) + Bulk_param (δ_seq n) - Bnd_param (δ_seq n))
        Filter.atTop (nhds (E_param t₁ 0 + Bulk_param 0 - Bnd_param 0)) := by
      have hc_rhs : ContinuousOn (fun δ => E_param t₁ δ + Bulk_param δ - Bnd_param δ)
          (Icc 0 δ_max) :=
        ((hE_cont_δ t₁ ⟨le_rfl, ht.1⟩).add hBulk_cont_δ).sub hBnd_cont_δ
      exact (hc_rhs.continuousWithinAt h0_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ_tend
          (Eventually.of_forall hδ_in_Icc))
    have hlim_le : E_param t 0 ≤ E_param t₁ 0 + Bulk_param 0 - Bnd_param 0 :=
      le_of_tendsto_of_tendsto ht_lhs ht_rhs
        (Eventually.of_forall fun n => hfor_pos_δ (δ_seq n) (hδ_in_Ioc n))
    have hE0_t : E_param t 0 = sliceCurvUFluxSq4 g4 U j t := by
      dsimp only [E_param, J]; simp only [sub_zero]; rfl
    have hE0_t1 : E_param t₁ 0 = sliceCurvUFluxSq4 g4 U j t₁ := by
      dsimp only [E_param, J]; simp only [sub_zero]; rfl
    have hBulk0 : Bulk_param 0 = ∫ s in t₁..t, α_fn s *
        (sliceCurvUFluxSq4 g4 U j s + ∑ m ∈ Finset.range j, sliceCurvUFluxSq4 g4 U m s) := by
      dsimp only [Bulk_param]; simp only [sub_zero]
    have hBnd0_nn : 0 ≤ Bnd_param 0 := by
      dsimp only [Bnd_param]; simp only [sub_zero]
      refine intervalIntegral.integral_nonneg ht.1 fun s hs => ?_
      refine mul_nonneg (sq_nonneg _) (integral_nonneg fun om => ?_)
      have hs_in : s ∈ Ioo (-A.a) (0 : ℝ) :=
        ⟨by linarith [ht₁_gt, hs.1], by linarith [hs.2, ht.2, hr_pos]⟩
      have hout := hlat_out s hs_in om
      dsimp only [J]
      have hfactor :
          Real.sqrt (- (g4 (mkSpacetimePt4 s ((-s) • (om : Vec3)))).det) *
              rankedCurvCurrent4 g4 U j (mkSpacetimePt4 s ((-s) • (om : Vec3))) 0 +
            ∑ i : Fin 3, (om : Vec3) i *
              (Real.sqrt (- (g4 (mkSpacetimePt4 s ((-s) • (om : Vec3)))).det) *
                rankedCurvCurrent4 g4 U j (mkSpacetimePt4 s ((-s) • (om : Vec3)))
                  (spatialIdx4 i)) =
          Real.sqrt (- (g4 (mkSpacetimePt4 s ((-s) • (om : Vec3)))).det) *
            (rankedCurvCurrent4 g4 U j (mkSpacetimePt4 s ((-s) • (om : Vec3))) 0 +
              ∑ i : Fin 3, (om : Vec3) i *
                rankedCurvCurrent4 g4 U j (mkSpacetimePt4 s ((-s) • (om : Vec3)))
                  (spatialIdx4 i)) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hfactor]
      exact hout
    rw [hE0_t, hE0_t1, hBulk0] at hlim_le
    linarith only [hlim_le, hBnd0_nn]
  let Z_fn : ℝ → ℝ := fun s => sliceCurvUFluxSq4 g4 U j s + (j : ℝ) * M_sub + 1
  have hZ_cont : ContinuousOn Z_fn (Icc t₁ (-r)) :=
    ((hflux_cont_j t₁ (-r) ht₁_gt (by dsimp only [t₁, r]; linarith [ht_goal.1])
      (by linarith [hr_pos])).add continuousOn_const).add continuousOn_const
  have hZ_gron : ∀ t ∈ Icc t₁ (-r), Z_fn t ≤ M₀ + ∫ s in t₁..t, α_fn s * Z_fn s := by
    intro t ht
    have h1 := hint_ineq t ht
    have hi_sub : IntervalIntegrable
        (fun s => α_fn s *
          (sliceCurvUFluxSq4 g4 U j s + ∑ m ∈ Finset.range j, sliceCurvUFluxSq4 g4 U m s))
        volume t₁ t := by
      have hc : ContinuousOn
          (fun s => α_fn s *
            (sliceCurvUFluxSq4 g4 U j s + ∑ m ∈ Finset.range j, sliceCurvUFluxSq4 g4 U m s))
          (Icc t₁ (-r)) :=
        hα_cont.mul ((hflux_cont_j t₁ (-r) ht₁_gt (by dsimp only [t₁, r]; linarith [ht_goal.1])
          (by linarith [hr_pos])).add
          (continuousOn_finsetSum _ fun m _ =>
            (hreg_all m).2.2.2.2.2.1 t₁ (-r) ht₁_gt
              (by dsimp only [t₁, r]; linarith [ht_goal.1]) (by linarith [hr_pos])))
      exact (hc.mono (by rw [Set.uIcc_of_le ht.1]; exact fun s hs => ⟨hs.1, le_trans hs.2 ht.2⟩)).intervalIntegrable
    have hi_Z : IntervalIntegrable (fun s => α_fn s * Z_fn s) volume t₁ t :=
      (((hα_cont.mul hZ_cont).mono
        (by rw [Set.uIcc_of_le ht.1]; exact fun s hs => ⟨hs.1, le_trans hs.2 ht.2⟩)).intervalIntegrable)
    have hint_mono :
        (∫ s in t₁..t, α_fn s *
          (sliceCurvUFluxSq4 g4 U j s + ∑ m ∈ Finset.range j, sliceCurvUFluxSq4 g4 U m s)) ≤
        ∫ s in t₁..t, α_fn s * Z_fn s := by
      refine intervalIntegral.integral_mono_on ht.1 hi_sub hi_Z fun s hs => ?_
      have hs_Ico : s ∈ Ico (-A.a / 2) (0 : ℝ) :=
        ⟨hs.1, by linarith [hs.2, ht.2, hr_pos]⟩
      have hsum_m : (∑ m ∈ Finset.range j, sliceCurvUFluxSq4 g4 U m s) ≤ (j : ℝ) * M_sub := by
        calc ∑ m ∈ Finset.range j, sliceCurvUFluxSq4 g4 U m s
            ≤ ∑ _m ∈ Finset.range j, M_sub :=
              Finset.sum_le_sum fun m hm => hsub_flux m (Finset.mem_range.mp hm) s hs_Ico
          _ = (j : ℝ) * M_sub := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ (hα_nn s ⟨hs.1, le_trans hs.2 ht.2⟩)
      dsimp only [Z_fn]
      linarith only [hsum_m]
    dsimp only [Z_fn, M₀]
    linarith only [h1, hint_mono, hinit_le]
  have hgron_end := integral_gronwall_const_le
    (by dsimp only [t₁, r]; linarith [ht_goal.1] : t₁ ≤ -r) hZ_cont hα_cont hα_nn hZ_gron
  have hα_int_le : (∫ s in t₁..(-r), α_fn s) ≤
      K_bulk * (100 * (max R 1) ^ ((3999 : ℝ) / 10000)) := by
    dsimp only [α_fn]
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hKb_nn
    have hfull_c : ContinuousOn (fun s : ℝ => (-s) ^ (-(6001 : ℝ) / 10000)) (Icc (-R) (-r)) := by
      refine (continuousOn_id.neg).rpow_const fun s hs => Or.inl ?_
      exact ne_of_gt (by dsimp; linarith [hs.2, hr_pos])
    have hi_left : IntervalIntegrable (fun s : ℝ => (-s) ^ (-(6001 : ℝ) / 10000))
        volume (-R) t₁ :=
      (hfull_c.mono (by
        rw [Set.uIcc_of_le ht₁_ge_R]
        exact fun s hs => ⟨hs.1, le_trans hs.2 (by dsimp only [t₁, r]; linarith [ht_goal.1])⟩)).intervalIntegrable
    have hi_right : IntervalIntegrable (fun s : ℝ => (-s) ^ (-(6001 : ℝ) / 10000))
        volume t₁ (-r) :=
      (hfull_c.mono (by
        rw [Set.uIcc_of_le (by dsimp only [t₁, r]; linarith [ht_goal.1] : t₁ ≤ -r)]
        exact fun s hs => ⟨le_trans ht₁_ge_R hs.1, hs.2⟩)).intervalIntegrable
    have hleft_nn : 0 ≤ ∫ s in (-R)..t₁, (-s) ^ (-(6001 : ℝ) / 10000) :=
      intervalIntegral.integral_nonneg ht₁_ge_R fun s hs =>
        Real.rpow_nonneg (by linarith [hs.2, ht₁_lt0]) _
    have htot_eq := intervalIntegral.integral_add_adjacent_intervals hi_left hi_right
    have hrpow_tot := neg_time_rpow_integral_le (R := R) (t := -r)
      (β := -(6001 : ℝ) / 10000) hR
      (le_trans ht₁_ge_R (by dsimp only [t₁, r]; linarith [ht_goal.1]))
      (by linarith [hr_pos]) (by norm_num)
    have hmax_exp : max (-(6001 : ℝ) / 10000 + 1) 0 = (3999 : ℝ) / 10000 := by norm_num
    have hmin_exp : min 0 (-(6001 : ℝ) / 10000 + 1) = 0 := by norm_num
    rw [hmax_exp, hmin_exp, Real.rpow_zero, mul_one] at hrpow_tot
    linarith only [htot_eq, hleft_nn, hrpow_tot]
  have hZ_end : Z_fn (-r) ≤ M_j :=
    le_trans hgron_end (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hα_int_le) hM₀_nn)
  rw [ht_goal_eq] at hZ_end
  dsimp only [Z_fn] at hZ_end
  have hsub_nn : 0 ≤ (j : ℝ) * M_sub + 1 :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg j) hM_sub) zero_le_one
  linarith only [hZ_end, hsub_nn]

/-! ### 4A.3. `G_U` Spatial Segment Calculus and Slice Sobolev Inequality -/

/-- Strict Euclidean convexity of `Metric.closedBall (0 : Vec3) τ`: for any two distinct points
`p, q ∈ closedBall 0 τ` (`0 < τ`) and any interior parameter `θ ∈ (0, 1)`,
`‖(1 - θ) • p + θ • q‖ < τ`. -/
private lemma strict_convex_closedBall_vec3 {τ : ℝ} (hτ : 0 < τ)
    {p q : Vec3} (hp : p ∈ Metric.closedBall (0 : Vec3) τ)
    (hq : q ∈ Metric.closedBall (0 : Vec3) τ) (hpq : q ≠ p)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ‖(1 - θ) • p + θ • q‖ < τ := by
  have hp_sq : ‖p‖ ^ 2 ≤ τ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by simpa only [Metric.mem_closedBall, dist_zero_right] using hp) 2
  have hq_sq : ‖q‖ ^ 2 ≤ τ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by simpa only [Metric.mem_closedBall, dist_zero_right] using hq) 2
  have hdiff_pos : 0 < ‖q - p‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpq))
  have hid : ‖(1 - θ) • p + θ • q‖ ^ 2 =
      (1 - θ) * ‖p‖ ^ 2 + θ * ‖q‖ ^ 2 - θ * (1 - θ) * ‖q - p‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, Real.norm_eq_abs, sq_abs, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hlt_sq : ‖(1 - θ) • p + θ • q‖ ^ 2 < τ ^ 2 := by
    have h1 : 0 < θ * (1 - θ) * ‖q - p‖ ^ 2 :=
      mul_pos (mul_pos hθ.1 (sub_pos.mpr hθ.2)) hdiff_pos
    have h2 : (1 - θ) * ‖p‖ ^ 2 + θ * ‖q‖ ^ 2 ≤ (1 - θ) * τ ^ 2 + θ * τ ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hp_sq (sub_pos.mpr hθ.2).le)
        (mul_le_mul_of_nonneg_left hq_sq hθ.1.le)
    linarith
  by_contra hge
  have hsq_ge := pow_le_pow_left₀ hτ.le (not_lt.mp hge) 2
  linarith only [hlt_sq, hsq_ge]

set_option maxHeartbeats 400000 in
/-- **1-Step Spatial Segment Bound for `curvUNorm4` on Constant-`t` Slices**:
Because open segments between distinct points of `closedBall 0 (-t)` lie strictly inside
`ball 0 (-t)`, differentiating `curvUNormSq4 g4 U k` on `Ioo 0 1` (`fullOpenCone4 A.a`) where
`U` is `C^∞` and `|∇U|_{G_U} ≤ (8 * Λ * A.a)⁻¹` gives a global segment inequality up to the
closed boundary `‖x‖ = -t`. -/
lemma curvUNorm4_segment_le {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4)
    {y_tip : Vec3}
    (htip_tend0 : Filter.Tendsto (fun s => patchPos4 A.Z (s, y_tip))
      (nhdsWithin (patchStopTime R A.𝒟_open A.Z y_tip)
        (Iio (patchStopTime R A.𝒟_open A.Z y_tip)))
      (nhds (0 : SpacetimePt4)))
    (hoff_tip_lat : ∀ y ∈ Metric.ball (0 : Vec3) A.a, y ≠ y_tip →
      (patchStopTime R A.𝒟_open A.Z y, y) ∈ A.𝒟_open ∧
      patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y) ∈ shrinkingCone4 R ∧
      ‖spatialPart4 (patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y))‖ =
        -(patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y)) 0)
    (k : ℕ) {t : ℝ} (ht : t ∈ Ico (-A.a / 2) (0 : ℝ))
    {p q : Vec3} (hp : p ∈ Metric.closedBall (0 : Vec3) (-t))
    (hq : q ∈ Metric.closedBall (0 : Vec3) (-t)) :
    let g4 := dev.pullbackMetric Φ
    let U := patchNormalVec4 R A.a A.𝒟_open A.Z y_tip
    let B_t := A.C_boot * (R / (-t)) ^ ((1 : ℝ) / 10000)
    let H_U := (8 * Λ * A.a)⁻¹
    curvUNorm4 g4 U k (mkSpacetimePt4 t p) ≤
      curvUNorm4 g4 U k (mkSpacetimePt4 t q) +
        (4 * Λ ^ 2 * B_t) * ‖q - p‖ * ∫ θ in (0 : ℝ)..1,
          (curvUNorm4 g4 U (k + 1) (mkSpacetimePt4 t ((1 - θ) • p + θ • q)) +
            (2 * (k : ℝ) + 8) * H_U *
              curvUNorm4 g4 U k (mkSpacetimePt4 t ((1 - θ) • p + θ • q))) := by
  intro g4 U B_t H_U
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hτ_pos : 0 < -t := neg_pos.mpr ht.2
  have ht_gt_a : -A.a < t := by linarith [ht.1, A.ha_pos]
  obtain ⟨_, _, _, _, _, _, _, hframe_reg, hframe_pt, hU_deform⟩ :=
    patchSemiInv4_and_normalVec_props dev hR hΛ W A htip_tend0 hoff_tip_lat
  obtain ⟨hU_adm, _, hvac, hg4_cd, _, _, _⟩ :=
    windowAdmOpen4_props dev W.toShrinkingVacuumEndWindow4
  obtain ⟨⟨hsemi_cone, hsemi_adm⟩, ⟨hSk_cont, hSk_cd, hfk_cont⟩, _, hpt_coerc, _, _, _⟩ :=
    curvU_regularity_and_flux_bounds dev hR hΛ W A htip_tend0 hoff_tip_lat k
  have hfk1_cont :=
    (curvU_regularity_and_flux_bounds dev hR hΛ W A htip_tend0 hoff_tip_lat (k + 1)).2.1.2.2
  by_cases hpq : q = p
  · subst hpq
    simp only [sub_self, norm_zero, mul_zero, zero_mul, add_zero, le_rfl]
  · let seg : ℝ → Vec3 := fun θ => (1 - θ) • p + θ • q
    have hseg_cont : Continuous seg :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hseg_mem : ∀ θ ∈ Icc (0 : ℝ) 1, seg θ ∈ Metric.closedBall (0 : Vec3) (-t) := fun θ hθ =>
      convex_closedBall (0 : Vec3) (-t) hp hq (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
    let pt4 : ℝ → SpacetimePt4 := fun θ => mkSpacetimePt4 t (seg θ)
    have hpt4_semi : ∀ θ ∈ Icc (0 : ℝ) 1, pt4 θ ∈ semiClosedCone4 A.a := fun θ hθ => by
      have hx_le : ‖seg θ‖ ≤ -t := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hseg_mem θ hθ
      exact ⟨by simpa only [pt4, mkSpacetimePt4_zero] using ht_gt_a,
        by simpa only [pt4, mkSpacetimePt4_zero] using ht.2,
        by simpa only [pt4, spatialPart4_mkSpacetimePt4, mkSpacetimePt4_zero] using hx_le⟩
    have hpt4_full : ∀ θ ∈ Ioo (0 : ℝ) 1, pt4 θ ∈ fullOpenCone4 A.a := fun θ hθ => by
      have hx_lt : ‖seg θ‖ < -t := strict_convex_closedBall_vec3 hτ_pos hp hq hpq hθ
      exact ⟨by simpa only [pt4, mkSpacetimePt4_zero] using ht_gt_a,
        by simpa only [pt4, mkSpacetimePt4_zero] using ht.2,
        by simpa only [pt4, spatialPart4_mkSpacetimePt4, mkSpacetimePt4_zero] using hx_lt⟩
    have hpt4_deriv : ∀ θ : ℝ,
        HasDerivAt pt4 (∑ i : Fin 3, (q i - p i) • basisE4 (spatialIdx4 i)) θ := by
      intro θ
      have hfn : pt4 = fun u : ℝ =>
          t • basisE4 0 + ∑ i : Fin 3, ((1 - u) * p i + u * q i) • basisE4 (spatialIdx4 i) := by
        ext u μ
        rw [show pt4 u = mkSpacetimePt4 t (seg u) from rfl, mkSpacetimePt4_eq_basis_sum]
        simp only [seg, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hfn]
      have hsum : HasDerivAt
          (fun u : ℝ => ∑ i : Fin 3, ((1 - u) * p i + u * q i) • basisE4 (spatialIdx4 i))
          (∑ i : Fin 3, (q i - p i) • basisE4 (spatialIdx4 i)) θ := by
        refine HasDerivAt.fun_sum fun i _ => ?_
        have h1 : HasDerivAt (fun u : ℝ => (1 - u) * p i) (-1 * p i) θ :=
          ((hasDerivAt_id θ).const_sub (1 : ℝ)).mul_const (p i)
        have h2 : HasDerivAt (fun u : ℝ => u * q i) (1 * q i) θ :=
          (hasDerivAt_id θ).mul_const (q i)
        have h3 := h1.add h2
        have hd_eq : -1 * p i + 1 * q i = q i - p i := by ring
        rw [hd_eq] at h3
        exact h3.smul_const (basisE4 (spatialIdx4 i))
      have htot := (hasDerivAt_const θ (t • basisE4 0)).add hsum
      rw [zero_add] at htot
      exact htot
    let g_int : ℝ → ℝ := fun θ =>
      curvUNorm4 g4 U (k + 1) (pt4 θ) + (2 * (k : ℝ) + 8) * H_U * curvUNorm4 g4 U k (pt4 θ)
    have hg_cont : ContinuousOn g_int (Icc (0 : ℝ) 1) := by
      have hpt_c : Continuous pt4 := (continuous_mkSpacetimePt4_slice t).comp hseg_cont
      exact (hfk1_cont.comp hpt_c.continuousOn hpt4_semi).add
        (continuousOn_const.mul (hfk_cont.comp hpt_c.continuousOn hpt4_semi))
    let v_dir : Fin 4 → ℝ := fun μ =>
      if hμ : μ = 0 then 0 else q ⟨μ.val - 1, by omega⟩ - p ⟨μ.val - 1, by omega⟩
    have hv_norm : ∀ θ ∈ Ioo (0 : ℝ) 1,
        Real.sqrt (dotProduct v_dir
          ((unitObserverMetric4 g4 (pt4 θ) (U (pt4 θ))).mulVec v_dir)) ≤
        (4 * Λ ^ 2 * B_t) * ‖q - p‖ := by
      intro θ hθ
      have hθ_cc : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2.le⟩
      have hsemi := hpt4_semi θ hθ_cc
      have hcone := hsemi_cone hsemi
      obtain ⟨horth, hb1, hb_le, _⟩ := hframe_pt (pt4 θ) hsemi
      have hb_pos : 0 < - dotProduct (patchNormalFrame4 R A.a A.𝒟_open A.Z y_tip 0 (pt4 θ))
          ((g4 (pt4 θ)).mulVec (admObserverVec4 g4 (pt4 θ))) :=
        lt_of_lt_of_le zero_lt_one hb1
      have hcoord := (orthonormal_frame_coord_bounds dev hΛ W.toShrinkingVacuumEndWindow4
        hcone horth hb_pos).2.2.1 v_dir
      have hv_sum : (∑ μ : Fin 4, (v_dir μ) ^ 2) = ‖q - p‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp only [Fin.sum_univ_four, Fin.sum_univ_three, v_dir, PiLp.sub_apply,
          Real.norm_eq_abs, sq_abs]
        norm_num
      have hb_Bt : - dotProduct (U (pt4 θ)) ((g4 (pt4 θ)).mulVec (admObserverVec4 g4 (pt4 θ))) ≤
          B_t := by
        have ht0 : (pt4 θ) 0 = t := mkSpacetimePt4_zero t (seg θ)
        simpa only [B_t, ht0] using hb_le
      have hBt_pos : 0 < B_t := lt_of_lt_of_le hb_pos hb_Bt
      have h12_le_16 : 12 * Λ ^ 3 ≤ 16 * Λ ^ 4 := by
        nlinarith [hΛ, pow_nonneg hΛ_pos.le 3]
      have hquad_le : dotProduct v_dir
          ((unitObserverMetric4 g4 (pt4 θ) (U (pt4 θ))).mulVec v_dir) ≤
          ((4 * Λ ^ 2 * B_t) * ‖q - p‖) ^ 2 := by
        have h1 := hcoord.1
        rw [hv_sum] at h1
        let b_pt := - dotProduct (U (pt4 θ)) ((g4 (pt4 θ)).mulVec (admObserverVec4 g4 (pt4 θ)))
        have hb2 : b_pt ^ 2 ≤ B_t ^ 2 := pow_le_pow_left₀ hb_pos.le hb_Bt 2
        calc dotProduct v_dir ((unitObserverMetric4 g4 (pt4 θ) (U (pt4 θ))).mulVec v_dir)
            ≤ 12 * Λ ^ 3 * b_pt ^ 2 * ‖q - p‖ ^ 2 := h1
          _ ≤ 16 * Λ ^ 4 * B_t ^ 2 * ‖q - p‖ ^ 2 := by
              have hm1 : 12 * Λ ^ 3 * b_pt ^ 2 ≤ 16 * Λ ^ 4 * B_t ^ 2 :=
                mul_le_mul h12_le_16 hb2 (sq_nonneg _) (by positivity)
              exact mul_le_mul_of_nonneg_right hm1 (sq_nonneg _)
          _ = ((4 * Λ ^ 2 * B_t) * ‖q - p‖) ^ 2 := by ring
      have hrhs_nn : 0 ≤ (4 * Λ ^ 2 * B_t) * ‖q - p‖ :=
        mul_nonneg (by positivity) (norm_nonneg _)
      rw [← Real.sqrt_sq hrhs_nn]
      exact Real.sqrt_le_sqrt hquad_le
    -- Derivative bound on `Ioo 0 1`.
    have hS_deriv : ∀ θ ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun u => curvUNormSq4 g4 U k (pt4 u))
          (∑ i : Fin 3, (q i - p i) * pderivE4 (spatialIdx4 i) (curvUNormSq4 g4 U k) (pt4 θ)) θ ∧
        |∑ i : Fin 3, (q i - p i) * pderivE4 (spatialIdx4 i) (curvUNormSq4 g4 U k) (pt4 θ)| ≤
          2 * (4 * Λ ^ 2 * B_t) * ‖q - p‖ * curvUNorm4 g4 U k (pt4 θ) * g_int θ := by
      intro θ hθ
      have hfull := hpt4_full θ hθ
      have hsemi := fullOpenCone4_subset_semiClosedCone4 A.a hfull
      have hadm := hsemi_adm hsemi
      have hS_diff : DifferentiableAt ℝ (curvUNormSq4 g4 U k) (pt4 θ) :=
        ((hSk_cd.contDiffAt ((isOpen_fullOpenCone4 A.a).mem_nhds hfull)).differentiableAt (by simp))
      have hcomp : HasDerivAt (fun u => curvUNormSq4 g4 U k (pt4 u))
          (fderiv ℝ (curvUNormSq4 g4 U k) (pt4 θ)
            (∑ i : Fin 3, (q i - p i) • basisE4 (spatialIdx4 i))) θ :=
        hS_diff.hasFDerivAt.comp_hasDerivAt θ (hpt4_deriv θ)
      have hfd_eq : fderiv ℝ (curvUNormSq4 g4 U k) (pt4 θ)
            (∑ i : Fin 3, (q i - p i) • basisE4 (spatialIdx4 i)) =
          ∑ i : Fin 3, (q i - p i) * pderivE4 (spatialIdx4 i) (curvUNormSq4 g4 U k) (pt4 θ) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; rfl
      rw [hfd_eq] at hcomp
      refine ⟨hcomp, ?_⟩
      have hU_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun x0 => U x0 μ) (pt4 θ) := fun μ =>
        (((hframe_reg 0 μ).2.contDiffAt
          ((isOpen_fullOpenCone4 A.a).mem_nhds hfull)).differentiableAt (by simp))
      have hFk_cd : ∀ I : Fin ((k + 2) + 2) → Fin 4,
          ContDiffOn ℝ 1 (fun x0 => iteratedCovRiemannGen4 g4 k x0 I)
            (windowAdmOpen4 W.toShrinkingVacuumEndWindow4) :=
        contDiffOn_iteratedCovRiemannGen4 hU_adm hvac.lorentzian k 1
          (fun a b => (hg4_cd a b).of_le (by simp))
      have hFk_diff : ∀ I : Fin ((k + 2) + 2) → Fin 4,
          DifferentiableAt ℝ (fun x0 => iteratedCovRiemannGen4 g4 k x0 I) (pt4 θ) :=
        fun I => ((hFk_cd I).contDiffAt (hU_adm.mem_nhds hadm)).differentiableAt one_ne_zero
      have hU_unit := (hpt_coerc (pt4 θ) hsemi).1
      have hdir := directional_pderiv_genObserverNormSq4_le hU_adm
        (fun a b => (hg4_cd a b).of_le (by simp))
        hvac.lorentzian hadm hU_diff hU_unit hFk_diff v_dir
      have hv_sum_eq :
          (∑ lam : Fin 4, v_dir lam * pderivE4 lam (curvUNormSq4 g4 U k) (pt4 θ)) =
            ∑ i : Fin 3, (q i - p i) * pderivE4 (spatialIdx4 i) (curvUNormSq4 g4 U k) (pt4 θ) := by
        simp only [Fin.sum_univ_four, Fin.sum_univ_three, v_dir, spatialIdx4, ↓reduceDIte]
        norm_num
      change |∑ lam : Fin 4, v_dir lam * pderivE4 lam (curvUNormSq4 g4 U k) (pt4 θ)| ≤ _ at hdir
      rw [hv_sum_eq] at hdir
      have hd' :
          |∑ i : Fin 3, (q i - p i) * pderivE4 (spatialIdx4 i) (curvUNormSq4 g4 U k) (pt4 θ)| ≤
            2 * Real.sqrt (dotProduct v_dir
                ((unitObserverMetric4 g4 (pt4 θ) (U (pt4 θ))).mulVec v_dir)) *
              curvUNorm4 g4 U (k + 1) (pt4 θ) * curvUNorm4 g4 U k (pt4 θ) +
            (4 * (((k + 2) + 2 : ℕ) : ℝ)) * Real.sqrt (dotProduct v_dir
                ((unitObserverMetric4 g4 (pt4 θ) (U (pt4 θ))).mulVec v_dir)) *
              unitObserverDeformationNorm4 g4 U (pt4 θ) * (curvUNorm4 g4 U k (pt4 θ)) ^ 2 := by
        simpa only [curvUNorm4, iteratedCovRiemannGen4_succ] using hdir
      have hvn := hv_norm θ hθ
      have hdef_le := hU_deform (pt4 θ) hfull
      have hfk_nn : 0 ≤ curvUNorm4 g4 U k (pt4 θ) := genObserverNorm4_nonneg _ _ _ _
      have hfk1_nn : 0 ≤ curvUNorm4 g4 U (k + 1) (pt4 θ) := genObserverNorm4_nonneg _ _ _ _
      have hBt_nn : 0 ≤ B_t :=
        mul_nonneg (le_trans zero_le_one A.hC_boot)
          (Real.rpow_nonneg (div_nonneg hR.le hτ_pos.le) _)
      have ht1 : 2 * Real.sqrt (dotProduct v_dir
            ((unitObserverMetric4 g4 (pt4 θ) (U (pt4 θ))).mulVec v_dir)) *
          curvUNorm4 g4 U (k + 1) (pt4 θ) * curvUNorm4 g4 U k (pt4 θ) ≤
          2 * ((4 * Λ ^ 2 * B_t) * ‖q - p‖) *
            curvUNorm4 g4 U (k + 1) (pt4 θ) * curvUNorm4 g4 U k (pt4 θ) := by
        have hm := mul_le_mul_of_nonneg_right hvn (mul_nonneg hfk1_nn hfk_nn)
        linarith only [hm]
      have ht2 : (4 * (((k + 2) + 2 : ℕ) : ℝ)) * Real.sqrt (dotProduct v_dir
            ((unitObserverMetric4 g4 (pt4 θ) (U (pt4 θ))).mulVec v_dir)) *
          unitObserverDeformationNorm4 g4 U (pt4 θ) * (curvUNorm4 g4 U k (pt4 θ)) ^ 2 ≤
          (4 * ((k : ℝ) + 4)) * ((4 * Λ ^ 2 * B_t) * ‖q - p‖) * H_U *
            (curvUNorm4 g4 U k (pt4 θ)) ^ 2 := by
        have hp1 : Real.sqrt (dotProduct v_dir
              ((unitObserverMetric4 g4 (pt4 θ) (U (pt4 θ))).mulVec v_dir)) *
            unitObserverDeformationNorm4 g4 U (pt4 θ) ≤
            ((4 * Λ ^ 2 * B_t) * ‖q - p‖) * H_U :=
          mul_le_mul hvn hdef_le (Real.sqrt_nonneg _)
            (mul_nonneg (mul_nonneg (by positivity) hBt_nn) (norm_nonneg _))
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp1 (by positivity : 0 ≤ 4 * ((k : ℝ) + 4)))
          (sq_nonneg (curvUNorm4 g4 U k (pt4 θ)))
        have hcast : (4 * (((k + 2) + 2 : ℕ) : ℝ)) = 4 * ((k : ℝ) + 4) := by push_cast; ring
        rw [hcast]; linarith only [hm]
      have hcomb := le_trans hd' (add_le_add ht1 ht2)
      dsimp only [g_int]
      linarith [hcomb, (by ring :
        2 * ((4 * Λ ^ 2 * B_t) * ‖q - p‖) * curvUNorm4 g4 U (k + 1) (pt4 θ) *
            curvUNorm4 g4 U k (pt4 θ) +
          (4 * ((k : ℝ) + 4)) * ((4 * Λ ^ 2 * B_t) * ‖q - p‖) * H_U *
            (curvUNorm4 g4 U k (pt4 θ)) ^ 2 =
        2 * (4 * Λ ^ 2 * B_t) * ‖q - p‖ * curvUNorm4 g4 U k (pt4 θ) *
          (curvUNorm4 g4 U (k + 1) (pt4 θ) +
            (2 * (k : ℝ) + 8) * H_U * curvUNorm4 g4 U k (pt4 θ)))]
    -- Regularize with `ε > 0` and apply `monotoneOn_of_hasDerivWithinAt_nonneg` on `[0, 1]`.
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let clamp01 : ℝ → ℝ := fun u => max 0 (min u 1)
    have hclamp_cont : Continuous clamp01 :=
      continuous_const.max (continuous_id.min continuous_const)
    have hclamp_mem : ∀ u : ℝ, clamp01 u ∈ Icc (0 : ℝ) 1 := fun u =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    have hclamp_id : ∀ u ∈ Icc (0 : ℝ) 1, clamp01 u = u := fun u hu => by
      dsimp only [clamp01]; rw [min_eq_left hu.2, max_eq_right hu.1]
    let g_ext : ℝ → ℝ := fun u => g_int (clamp01 u)
    have hg_ext_cont : Continuous g_ext := hg_cont.comp_continuous hclamp_cont hclamp_mem
    let ψ : ℝ → ℝ := fun θ => Real.sqrt (curvUNormSq4 g4 U k (pt4 θ) + ε ^ 2)
    let K_seg : ℝ := (4 * Λ ^ 2 * B_t) * ‖q - p‖
    have hKseg_nn : 0 ≤ K_seg := by
      dsimp only [K_seg, B_t]
      exact mul_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (le_trans zero_le_one A.hC_boot)
          (Real.rpow_nonneg (div_nonneg hR.le hτ_pos.le) _))) (norm_nonneg _)
    let Φ_ant : ℝ → ℝ := fun θ => ψ θ + K_seg * ∫ u in (0 : ℝ)..θ, g_ext u
    have hψ_cont : ContinuousOn ψ (Icc (0 : ℝ) 1) := by
      have hpt_c : Continuous pt4 := (continuous_mkSpacetimePt4_slice t).comp hseg_cont
      exact ((hSk_cont.comp hpt_c.continuousOn hpt4_semi).add continuousOn_const).sqrt
    have hI_deriv : ∀ θ : ℝ, HasDerivAt (fun v => ∫ u in (0 : ℝ)..v, g_ext u) (g_ext θ) θ :=
      fun θ => intervalIntegral.integral_hasDerivAt_right (hg_ext_cont.intervalIntegrable 0 θ)
        (hg_ext_cont.stronglyMeasurableAtFilter volume (nhds θ)) hg_ext_cont.continuousAt
    have hΦ_cont : ContinuousOn Φ_ant (Icc (0 : ℝ) 1) :=
      hψ_cont.add (continuousOn_const.mul
        ((continuous_iff_continuousAt.mpr fun θ => (hI_deriv θ).continuousAt).continuousOn))
    have hΦ_mono : MonotoneOn Φ_ant (Icc (0 : ℝ) 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun θ =>
          (∑ i : Fin 3, (q i - p i) * pderivE4 (spatialIdx4 i) (curvUNormSq4 g4 U k) (pt4 θ)) /
            (2 * ψ θ) + K_seg * g_ext θ)
        (convex_Icc 0 1) hΦ_cont ?_ ?_
      · rw [interior_Icc]
        intro θ hθ
        obtain ⟨hdS, _⟩ := hS_deriv θ hθ
        have hS_nn := (hpt_coerc (pt4 θ) (hpt4_semi θ ⟨hθ.1.le, hθ.2.le⟩)).2.1
        have hpos : 0 < curvUNormSq4 g4 U k (pt4 θ) + ε ^ 2 := by positivity
        have hdψ : HasDerivAt ψ
            ((∑ i : Fin 3, (q i - p i) *
              pderivE4 (spatialIdx4 i) (curvUNormSq4 g4 U k) (pt4 θ)) / (2 * ψ θ)) θ :=
          (hdS.add_const (ε ^ 2)).sqrt hpos.ne'
        exact (hdψ.add ((hI_deriv θ).const_mul K_seg)).hasDerivWithinAt
      · rw [interior_Icc]
        intro θ hθ
        have hθ_cc : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2.le⟩
        obtain ⟨_, hbd⟩ := hS_deriv θ hθ
        have hS_nn := (hpt_coerc (pt4 θ) (hpt4_semi θ hθ_cc)).2.1
        have hψ_pos : 0 < ψ θ := Real.sqrt_pos.mpr (by positivity)
        have hf_le_ψ : curvUNorm4 g4 U k (pt4 θ) ≤ ψ θ := by
          change Real.sqrt (curvUNormSq4 g4 U k (pt4 θ)) ≤ ψ θ
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
        have hg_nn : 0 ≤ g_int θ := by
          dsimp only [g_int, H_U]
          exact add_nonneg (genObserverNorm4_nonneg _ _ _ _)
            (mul_nonneg (mul_nonneg (by positivity)
              (inv_nonneg.mpr (mul_nonneg (mul_nonneg (by norm_num) hΛ_pos.le) A.ha_pos.le)))
              (genObserverNorm4_nonneg _ _ _ _))
        have hneg_ge : -(2 * K_seg * ψ θ * g_int θ) ≤
            ∑ i : Fin 3, (q i - p i) *
              pderivE4 (spatialIdx4 i) (curvUNormSq4 g4 U k) (pt4 θ) := by
          have h1 := neg_le_of_abs_le hbd
          have h2 : 2 * K_seg * curvUNorm4 g4 U k (pt4 θ) * g_int θ ≤
              2 * K_seg * ψ θ * g_int θ := by
            have hm := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hf_le_ψ (by positivity : 0 ≤ 2 * K_seg)) hg_nn
            linarith only [hm]
          dsimp only [K_seg] at h2 ⊢
          linarith only [h1, h2]
        have hdiv_ge : -(K_seg * g_int θ) ≤
            (∑ i : Fin 3, (q i - p i) *
              pderivE4 (spatialIdx4 i) (curvUNormSq4 g4 U k) (pt4 θ)) / (2 * ψ θ) := by
          rw [le_div_iff₀ (by positivity : 0 < 2 * ψ θ)]
          linarith only [hneg_ge]
        dsimp only [g_ext]
        rw [hclamp_id θ hθ_cc]
        linarith only [hdiv_ge]
    have h01 : Φ_ant 0 ≤ Φ_ant 1 :=
      hΦ_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    have hpt0 : pt4 0 = mkSpacetimePt4 t p := by
      dsimp only [pt4, seg]; simp only [sub_zero, one_smul, zero_smul, add_zero]
    have hpt1 : pt4 1 = mkSpacetimePt4 t q := by
      dsimp only [pt4, seg]; simp only [sub_self, zero_smul, one_smul, zero_add]
    have hψ0_ge : curvUNorm4 g4 U k (mkSpacetimePt4 t p) ≤ ψ 0 := by
      dsimp only [ψ]; rw [hpt0]
      change Real.sqrt (curvUNormSq4 g4 U k (mkSpacetimePt4 t p)) ≤ _
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
    have hψ1_le : ψ 1 ≤ curvUNorm4 g4 U k (mkSpacetimePt4 t q) + ε := by
      dsimp only [ψ]; rw [hpt1]
      have hS_nn := (hpt_coerc (mkSpacetimePt4 t q) (by rw [← hpt1]; exact hpt4_semi 1 ⟨zero_le_one, le_rfl⟩)).2.1
      have hsq_eq := (hpt_coerc (mkSpacetimePt4 t q) (by rw [← hpt1]; exact hpt4_semi 1 ⟨zero_le_one, le_rfl⟩)).2.2.1
      have hrhs_nn : 0 ≤ curvUNorm4 g4 U k (mkSpacetimePt4 t q) + ε :=
        add_nonneg (genObserverNorm4_nonneg _ _ _ _) hε.le
      rw [← Real.sqrt_sq hrhs_nn]
      refine Real.sqrt_le_sqrt ?_
      have hprod_nn : 0 ≤ 2 * curvUNorm4 g4 U k (mkSpacetimePt4 t q) * ε :=
        mul_nonneg (mul_nonneg (by norm_num) (genObserverNorm4_nonneg _ _ _ _)) hε.le
      linarith [hsq_eq, hprod_nn]
    have hint0 : (∫ u in (0 : ℝ)..0, g_ext u) = 0 := intervalIntegral.integral_same
    have hint1 : (∫ u in (0 : ℝ)..1, g_ext u) = ∫ u in (0 : ℝ)..1, g_int u := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      dsimp only [g_ext]; rw [hclamp_id u hu]
    dsimp only [Φ_ant] at h01
    rw [hint0, mul_zero, add_zero, hint1] at h01
    dsimp only [K_seg] at h01
    linarith only [h01, hψ0_ge, hψ1_le]

set_option maxHeartbeats 400000 in
/-- **2-Step `G_U` Sobolev Slice Inequality (`sliceCurvUMax4_sobolev_le`)**:
For every rank `i : ℕ`, there exists `C_sob ≥ 0` such that for all `t ∈ [-A.a / 2, 0)`,
`sliceCurvUMax4 g4 U i t ≤
   C_sob * (-t) ^ (-151 / 100) *
     (sliceCurvUFlux4 g4 U i t + sliceCurvUFlux4 g4 U (i + 1) t + sliceCurvUFlux4 g4 U (i + 2) t)`. -/
theorem sliceCurvUMax4_sobolev_le {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4)
    {y_tip : Vec3}
    (htip_tend0 : Filter.Tendsto (fun s => patchPos4 A.Z (s, y_tip))
      (nhdsWithin (patchStopTime R A.𝒟_open A.Z y_tip)
        (Iio (patchStopTime R A.𝒟_open A.Z y_tip)))
      (nhds (0 : SpacetimePt4)))
    (hoff_tip_lat : ∀ y ∈ Metric.ball (0 : Vec3) A.a, y ≠ y_tip →
      (patchStopTime R A.𝒟_open A.Z y, y) ∈ A.𝒟_open ∧
      patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y) ∈ shrinkingCone4 R ∧
      ‖spatialPart4 (patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y))‖ =
        -(patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y)) 0)
    (i : ℕ) :
    let g4 := dev.pullbackMetric Φ
    let U := patchNormalVec4 R A.a A.𝒟_open A.Z y_tip
    ∃ C_sob : ℝ, 0 ≤ C_sob ∧
      ∀ t ∈ Ico (-A.a / 2) (0 : ℝ),
        sliceCurvUMax4 g4 U i t ≤
          C_sob * (-t) ^ (-(151 : ℝ) / 100) *
            (sliceCurvUFlux4 g4 U i t + sliceCurvUFlux4 g4 U (i + 1) t +
              sliceCurvUFlux4 g4 U (i + 2) t) := by
  intro g4 U
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hreg_all := fun k : ℕ =>
    curvU_regularity_and_flux_bounds dev hR hΛ W A htip_tend0 hoff_tip_lat k
  let H_U : ℝ := (8 * Λ * A.a)⁻¹
  have hHU_pos : 0 < H_U := inv_pos.mpr (mul_pos (mul_pos (by norm_num) hΛ_pos) A.ha_pos)
  let c₀ : ℝ := 2 * (i : ℝ) + 8
  let c₁ : ℝ := 2 * ((i + 1 : ℕ) : ℝ) + 8
  have hc₀_nn : 0 ≤ c₀ := by dsimp only [c₀]; positivity
  have hc₁_nn : 0 ≤ c₁ := by dsimp only [c₁]; positivity
  let B_const : ℝ := A.C_boot * (max R 1) ^ ((1 : ℝ) / 10000)
  have hBc_ge1 : 1 ≤ B_const := by
    dsimp only [B_const]
    have hr1 : 1 ≤ (max R 1) ^ ((1 : ℝ) / 10000) :=
      Real.one_le_rpow (le_max_right R 1) (by norm_num)
    exact one_le_mul_of_one_le_of_one_le A.hC_boot hr1
  let P_poly : ℝ := 1 + (c₁ + c₀) * H_U + c₀ ^ 2 * H_U ^ 2
  have hP_ge1 : 1 ≤ P_poly := by
    dsimp only [P_poly]
    have h1 : 0 ≤ (c₁ + c₀) * H_U + c₀ ^ 2 * H_U ^ 2 :=
      add_nonneg (mul_nonneg (add_nonneg hc₁_nn hc₀_nn) hHU_pos.le)
        (mul_nonneg (sq_nonneg c₀) (sq_nonneg H_U))
    linarith only [h1]
  let C_sob : ℝ :=
    (5000 / Real.sqrt unitClosedBallVol3) * Λ ^ 5 * B_const ^ 3 * P_poly
  have hCsob_nn : 0 ≤ C_sob := by
    dsimp only [C_sob]
    have hV1 : 0 < Real.sqrt unitClosedBallVol3 := Real.sqrt_pos.mpr unitClosedBallVol3_pos
    exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hV1.le)
      (pow_nonneg hΛ_pos.le 5)) (pow_nonneg (le_trans zero_le_one hBc_ge1) 3))
      (le_trans zero_le_one hP_ge1)
  refine ⟨C_sob, hCsob_nn, ?_⟩
  intro t ht
  let τ : ℝ := -t
  have hτ_pos : 0 < τ := neg_pos.mpr ht.2
  have hτ_le1 : τ ≤ 1 := by dsimp only [τ]; linarith [ht.1, A.ha_le_1]
  have ht_in_Ioo : t ∈ Ioo (-A.a) (0 : ℝ) :=
    ⟨by linarith [ht.1, A.ha_pos], ht.2⟩
  let B_t : ℝ := A.C_boot * (R / τ) ^ ((1 : ℝ) / 10000)
  have hBt_ge1 : 1 ≤ B_t := by
    dsimp only [B_t]
    have hdiv_ge1 : 1 ≤ R / τ := (one_le_div hτ_pos).mpr (by dsimp only [τ]; linarith [ht.1, A.ha_le_R])
    have hrp1 : 1 ≤ (R / τ) ^ ((1 : ℝ) / 10000) := Real.one_le_rpow hdiv_ge1 (by norm_num)
    exact one_le_mul_of_one_le_of_one_le A.hC_boot hrp1
  have hBt_le : B_t ≤ B_const * τ ^ (-(1 : ℝ) / 10000) := by
    dsimp only [B_t, B_const]
    have hinv_rp : (τ ^ ((1 : ℝ) / 10000))⁻¹ = τ ^ (-(1 : ℝ) / 10000) := by
      rw [(Real.rpow_neg hτ_pos.le ((1 : ℝ) / 10000)).symm]; congr 1; ring
    rw [Real.div_rpow hR.le hτ_pos.le, div_eq_mul_inv, hinv_rp, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hR.le (le_max_left R 1) (by norm_num))
        (Real.rpow_nonneg hτ_pos.le _))
      (le_trans zero_le_one A.hC_boot)
  have hslice_semi : ∀ z ∈ Metric.closedBall (0 : Vec3) τ,
      mkSpacetimePt4 t z ∈ semiClosedCone4 A.a := fun z hz =>
    ⟨by simpa only [mkSpacetimePt4_zero] using ht_in_Ioo.1,
     by simpa only [mkSpacetimePt4_zero] using ht.2,
     by simpa only [spatialPart4_mkSpacetimePt4, mkSpacetimePt4_zero,
       Metric.mem_closedBall, dist_zero_right, τ] using hz⟩
  let f : ℕ → Vec3 → ℝ := fun k z => curvUNorm4 g4 U k (mkSpacetimePt4 t z)
  have hf_cont : ∀ k : ℕ, ContinuousOn (f k) (Metric.closedBall (0 : Vec3) τ) := fun k =>
    (hreg_all k).2.1.2.2.comp (continuous_mkSpacetimePt4_slice t).continuousOn hslice_semi
  have hf_nn : ∀ (k : ℕ) (z : Vec3), 0 ≤ f k z := fun _ _ => genObserverNorm4_nonneg _ _ _ _
  have hB0_ne : (Metric.closedBall (0 : Vec3) τ).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hτ_pos.le⟩
  unfold sliceCurvUMax4
  refine csSup_le (hB0_ne.image _) ?_
  rintro _ ⟨x₀, hx₀, rfl⟩
  let c := (1 - τ / (2 * τ)) • x₀
  let R_s := τ / 2
  have hR_s_pos : 0 < R_s := half_pos hτ_pos
  obtain ⟨hx₀_B, hB_sub, hB_diam⟩ := shifted_interior_closedBall_props hτ_pos hτ_pos le_rfl hx₀
  let B := Metric.closedBall c R_s
  have hB_cpt : IsCompact B := isCompact_closedBall c R_s
  let V := (volume : Measure Vec3).real B
  have hV_eq : V = (τ / 2) ^ 3 * unitClosedBallVol3 := closedBall_vol3_eq c hR_s_pos.le
  have hV_pos : 0 < V := by rw [hV_eq]; exact mul_pos (pow_pos hR_s_pos 3) unitClosedBallVol3_pos
  have hinv_sqrtV_le : (Real.sqrt V)⁻¹ ≤
      (4 / Real.sqrt unitClosedBallVol3) * τ ^ (-(3 : ℝ) / 2) := by
    have hV1_pos : 0 < unitClosedBallVol3 := unitClosedBallVol3_pos
    have hrtV_eq : Real.sqrt V =
        (τ * Real.sqrt τ) / (2 * Real.sqrt 2) * Real.sqrt unitClosedBallVol3 := by
      rw [hV_eq, Real.sqrt_mul (pow_nonneg hR_s_pos.le 3)]
      have h1 : (τ / 2) ^ 3 = (τ / 2) ^ 2 * (τ / 2) := by ring
      rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR_s_pos.le, Real.sqrt_div hτ_pos.le 2]
      dsimp only [R_s]
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    have hτ_inv : (τ * Real.sqrt τ)⁻¹ = τ ^ (-(3 : ℝ) / 2) := by
      have hprod : τ * Real.sqrt τ = τ ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow]
        nth_rw 1 [← Real.rpow_one τ]
        rw [← Real.rpow_add hτ_pos]
        norm_num
      rw [hprod, (Real.rpow_neg hτ_pos.le ((3 : ℝ) / 2)).symm]
      congr 1; ring
    rw [hrtV_eq]
    have hrt2_le : 2 * Real.sqrt (2 : ℝ) ≤ 4 := by
      have h2 : Real.sqrt (2 : ℝ) ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith only [h2]
    have hrew : ((τ * Real.sqrt τ) / (2 * Real.sqrt 2) * Real.sqrt unitClosedBallVol3)⁻¹ =
        ((2 * Real.sqrt 2) / Real.sqrt unitClosedBallVol3) * (τ * Real.sqrt τ)⁻¹ := by
      field_simp [(Real.sqrt_pos.mpr hV1_pos).ne', hτ_pos.ne', (Real.sqrt_pos.mpr hτ_pos).ne',
        (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    rw [hrew, hτ_inv]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hrt2_le (Real.sqrt_nonneg _))
      (Real.rpow_nonneg hτ_pos.le _)
  -- `L²(B)` and `L¹(B)` comparison against `sliceCurvUFlux4 g4 U k t`.
  have hf_l2_le : ∀ k : ℕ,
      Real.sqrt (∫ z in B, (f k z) ^ 2) ≤ (3 * Λ * B_t) * sliceCurvUFlux4 g4 U k t := by
    intro k
    obtain ⟨⟨hsemi_cone, _⟩, _, hJ_reg, hpt_coerc, _, _, hflux_nn⟩ := hreg_all k
    have hint_full : IntegrableOn
        (fun z : Vec3 => curvUFluxDensity4 g4 U k (mkSpacetimePt4 t z))
        (Metric.closedBall (0 : Vec3) τ) volume :=
      ((hJ_reg 0).1.comp (continuous_mkSpacetimePt4_slice t).continuousOn
        hslice_semi).integrableOn_compact (isCompact_closedBall 0 τ)
    have hm1 := setIntegral_mono_on
      (f := fun z : Vec3 => (f k z) ^ 2)
      ((((hf_cont k).mono hB_sub).pow 2).integrableOn_compact hB_cpt)
      ((hint_full.mono_set hB_sub).const_mul ((3 * Λ * B_t) ^ 2))
      measurableSet_closedBall fun z hz => by
        have hz0 := hB_sub hz
        have hq_s := hslice_semi z hz0
        have hq_c := hsemi_cone hq_s
        have hd_low := (sliceSpatialDensity4_bounds dev hΛ W.toShrinkingVacuumEndWindow4 hq_c).1
        have hc_k := hpt_coerc _ hq_s
        have hBq_eq : A.C_boot * (R / (-(mkSpacetimePt4 t z) 0)) ^ ((1 : ℝ) / 10000) = B_t := by
          dsimp only [B_t, τ]; rw [mkSpacetimePt4_zero]
        have hlow_k := hc_k.2.2.2.1
        rw [hBq_eq] at hlow_k
        dsimp only [f]
        rw [hc_k.2.2.1]
        have h1 : Λ⁻¹ ^ 2 * curvUNormSq4 g4 U k (mkSpacetimePt4 t z) ≤
            sliceSpatialDensity4 g4 (mkSpacetimePt4 t z) *
              curvUNormSq4 g4 U k (mkSpacetimePt4 t z) :=
          mul_le_mul_of_nonneg_right hd_low hc_k.2.1
        have h2 := mul_le_mul_of_nonneg_left h1
          (inv_nonneg.mpr (by linarith only [hBt_ge1] : 0 ≤ 8 * B_t))
        have h3 : ((8 * B_t)⁻¹ * Λ⁻¹ ^ 2) * curvUNormSq4 g4 U k (mkSpacetimePt4 t z) ≤
            curvUFluxDensity4 g4 U k (mkSpacetimePt4 t z) := by
          linarith [h2, hlow_k]
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 8 * Λ ^ 2 * B_t)
        have hsim : (8 * Λ ^ 2 * B_t) *
            (((8 * B_t)⁻¹ * Λ⁻¹ ^ 2) * curvUNormSq4 g4 U k (mkSpacetimePt4 t z)) =
            curvUNormSq4 g4 U k (mkSpacetimePt4 t z) := by
          field_simp [hΛ_pos.ne', (lt_of_lt_of_le zero_lt_one hBt_ge1).ne']
        rw [hsim] at h4
        have h8_le_9 : 8 * Λ ^ 2 * B_t ≤ (3 * Λ * B_t) ^ 2 := by
          have hdiff : (3 * Λ * B_t) ^ 2 - 8 * Λ ^ 2 * B_t =
              Λ ^ 2 * B_t * (9 * (B_t - 1) + 1) := by ring
          have hbt0 : 0 ≤ B_t := le_trans zero_le_one hBt_ge1
          have hbt1 : 0 ≤ B_t - 1 := sub_nonneg.mpr hBt_ge1
          exact sub_nonneg.mp (by rw [hdiff]; positivity)
        exact le_trans h4 (mul_le_mul_of_nonneg_right h8_le_9 hc_k.2.2.2.2.2)
    rw [MeasureTheory.integral_const_mul] at hm1
    have hm2 : (∫ z in B, curvUFluxDensity4 g4 U k (mkSpacetimePt4 t z)) ≤
        sliceCurvUFluxSq4 g4 U k t := by
      unfold sliceCurvUFluxSq4
      exact setIntegral_mono_set hint_full
        (ae_restrict_of_forall_mem measurableSet_closedBall fun z hz =>
          (hpt_coerc _ (hslice_semi z hz)).2.2.2.2.2)
        (Eventually.of_forall hB_sub)
    have hfl_nn : 0 ≤ sliceCurvUFluxSq4 g4 U k t := (hflux_nn t ht_in_Ioo).1
    have hsq_le : (∫ z in B, (f k z) ^ 2) ≤ ((3 * Λ * B_t) * sliceCurvUFlux4 g4 U k t) ^ 2 := by
      calc (∫ z in B, (f k z) ^ 2)
          ≤ (3 * Λ * B_t) ^ 2 * sliceCurvUFluxSq4 g4 U k t :=
            le_trans hm1 (mul_le_mul_of_nonneg_left hm2 (sq_nonneg _))
        _ = ((3 * Λ * B_t) * sliceCurvUFlux4 g4 U k t) ^ 2 := by
            unfold sliceCurvUFlux4; rw [mul_pow (3 * Λ * B_t), Real.sq_sqrt hfl_nn]
    have hrhs_nn : 0 ≤ (3 * Λ * B_t) * sliceCurvUFlux4 g4 U k t :=
      mul_nonneg (mul_nonneg (by positivity) (le_trans zero_le_one hBt_ge1))
        (by unfold sliceCurvUFlux4; exact Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt hsq_le
  have hf_avg_le : ∀ k : ℕ,
      V⁻¹ * (∫ z in B, f k z) ≤
        (12 / Real.sqrt unitClosedBallVol3) * Λ * B_t * τ ^ (-(3 : ℝ) / 2) *
          sliceCurvUFlux4 g4 U k t := by
    intro k
    have hcs := closedBall_l1_le_sqrt_vol_mul_l2 c hR_s_pos.le ((hf_cont k).mono hB_sub)
    have hm := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hV_pos.le)
    have hV_simp : V⁻¹ * Real.sqrt V = (Real.sqrt V)⁻¹ := by
      have hrt_pos : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV_pos
      nth_rw 1 [← Real.sq_sqrt hV_pos.le]
      field_simp [hrt_pos.ne']
    have h1 : V⁻¹ * (∫ z in B, f k z) ≤ (Real.sqrt V)⁻¹ * Real.sqrt (∫ z in B, (f k z) ^ 2) := by
      calc V⁻¹ * (∫ z in B, f k z)
          ≤ V⁻¹ * (Real.sqrt V * Real.sqrt (∫ z in B, (f k z) ^ 2)) := hm
        _ = (V⁻¹ * Real.sqrt V) * Real.sqrt (∫ z in B, (f k z) ^ 2) := by ring
        _ = (Real.sqrt V)⁻¹ * Real.sqrt (∫ z in B, (f k z) ^ 2) := by rw [hV_simp]
    have h2 := mul_le_mul hinv_sqrtV_le (hf_l2_le k) (Real.sqrt_nonneg _)
      (mul_nonneg (div_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (Real.rpow_nonneg hτ_pos.le _))
    calc V⁻¹ * (∫ z in B, f k z)
        ≤ ((4 / Real.sqrt unitClosedBallVol3) * τ ^ (-(3 : ℝ) / 2)) *
            ((3 * Λ * B_t) * sliceCurvUFlux4 g4 U k t) := le_trans h1 h2
      _ = (12 / Real.sqrt unitClosedBallVol3) * Λ * B_t * τ ^ (-(3 : ℝ) / 2) *
            sliceCurvUFlux4 g4 U k t := by ring
  -- Apply `two_step_segment_closedBall_avg_le` on `B` with `K = (4 * Λ ^ 2 * B_t) * τ`.
  let K_step : ℝ := (4 * Λ ^ 2 * B_t) * τ
  have hKstep_nn : 0 ≤ K_step :=
    mul_nonneg (mul_nonneg (by positivity) (le_trans zero_le_one hBt_ge1)) hτ_pos.le
  let g_fn : Vec3 → ℝ := fun z => f (i + 1) z + c₀ * H_U * f i z
  obtain ⟨G_fn, hG_def⟩ : ∃ fn : Vec3 → ℝ, fn = fun z =>
      (f (i + 2) z + c₁ * H_U * f (i + 1) z) +
        c₀ * H_U * (f (i + 1) z + c₀ * H_U * f i z) := ⟨_, rfl⟩
  have hg_cont : ContinuousOn g_fn B :=
    ((hf_cont (i + 1)).mono hB_sub).add (continuousOn_const.mul ((hf_cont i).mono hB_sub))
  have hG_cont : ContinuousOn G_fn B := by
    rw [hG_def]
    exact (((hf_cont (i + 2)).mono hB_sub).add
      (continuousOn_const.mul ((hf_cont (i + 1)).mono hB_sub))).add
      (continuousOn_const.mul (((hf_cont (i + 1)).mono hB_sub).add
        (continuousOn_const.mul ((hf_cont i).mono hB_sub))))
  have hg_nn : ∀ z : Vec3, 0 ≤ g_fn z := fun z =>
    add_nonneg (hf_nn (i + 1) z) (mul_nonneg (mul_nonneg hc₀_nn hHU_pos.le) (hf_nn i z))
  have hG_nn : ∀ z : Vec3, 0 ≤ G_fn z := fun z => by
    rw [hG_def]
    exact add_nonneg
      (add_nonneg (hf_nn (i + 2) z) (mul_nonneg (mul_nonneg hc₁_nn hHU_pos.le) (hf_nn (i + 1) z)))
      (mul_nonneg (mul_nonneg hc₀_nn hHU_pos.le)
        (add_nonneg (hf_nn (i + 1) z) (mul_nonneg (mul_nonneg hc₀_nn hHU_pos.le) (hf_nn i z))))
  have hstep1 : ∀ y ∈ B,
      f i x₀ ≤ f i y + K_step * ∫ θ in (0 : ℝ)..1, g_fn ((1 - θ) • x₀ + θ • y) := by
    intro y hy
    have hseg := curvUNorm4_segment_le dev hR hΛ W A htip_tend0 hoff_tip_lat i ht hx₀ (hB_sub hy)
    have hdiam := hB_diam x₀ hx₀_B y hy
    have hint_nn : 0 ≤ ∫ θ in (0 : ℝ)..1, g_fn ((1 - θ) • x₀ + θ • y) :=
      intervalIntegral.integral_nonneg zero_le_one fun θ _ => hg_nn _
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdiam
        (mul_nonneg (by positivity) (le_trans zero_le_one hBt_ge1) : 0 ≤ 4 * Λ ^ 2 * B_t))
      hint_nn
    dsimp only [f, g_fn, c₀, H_U, B_t, K_step, τ] at hseg hm ⊢
    linarith only [hseg, hm]
  have hstep2 : ∀ z₁ ∈ B, ∀ w ∈ B,
      g_fn z₁ ≤ g_fn w + K_step * ∫ φ in (0 : ℝ)..1, G_fn ((1 - φ) • z₁ + φ • w) := by
    intro z₁ hz₁ w hw
    have hdiam := hB_diam z₁ hz₁ w hw
    have hs_a := curvUNorm4_segment_le dev hR hΛ W A htip_tend0 hoff_tip_lat
      (i + 1) ht (hB_sub hz₁) (hB_sub hw)
    have hs_b := curvUNorm4_segment_le dev hR hΛ W A htip_tend0 hoff_tip_lat
      i ht (hB_sub hz₁) (hB_sub hw)
    let I_a : ℝ := ∫ φ in (0 : ℝ)..1,
      (f (i + 2) ((1 - φ) • z₁ + φ • w) + c₁ * H_U * f (i + 1) ((1 - φ) • z₁ + φ • w))
    let I_b : ℝ := ∫ φ in (0 : ℝ)..1,
      (f (i + 1) ((1 - φ) • z₁ + φ • w) + c₀ * H_U * f i ((1 - φ) • z₁ + φ • w))
    have hIa_nn : 0 ≤ I_a := intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
      add_nonneg (hf_nn _ _) (mul_nonneg (mul_nonneg hc₁_nn hHU_pos.le) (hf_nn _ _))
    have hIb_nn : 0 ≤ I_b := intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
      add_nonneg (hf_nn _ _) (mul_nonneg (mul_nonneg hc₀_nn hHU_pos.le) (hf_nn _ _))
    have h4B_nn : 0 ≤ 4 * Λ ^ 2 * B_t :=
      mul_nonneg (by positivity) (le_trans zero_le_one hBt_ge1)
    have hs_a' : f (i + 1) z₁ ≤ f (i + 1) w + K_step * I_a := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiam h4B_nn) hIa_nn
      dsimp only [f, I_a, c₁, H_U, B_t, K_step, τ] at hs_a hm ⊢
      linarith only [hs_a, hm]
    have hs_b' : f i z₁ ≤ f i w + K_step * I_b := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiam h4B_nn) hIb_nn
      dsimp only [f, I_b, c₀, H_U, B_t, K_step, τ] at hs_b hm ⊢
      linarith only [hs_b, hm]
    have hseg_c : Continuous (fun φ : ℝ => (1 - φ) • z₁ + φ • w) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hseg_m : ∀ φ ∈ Icc (0 : ℝ) 1, (1 - φ) • z₁ + φ • w ∈ B := fun φ hφ =>
      convex_closedBall c R_s hz₁ hw (sub_nonneg.mpr hφ.2) hφ.1 (by ring)
    have hi_a : IntervalIntegrable
        (fun φ => f (i + 2) ((1 - φ) • z₁ + φ • w) + c₁ * H_U * f (i + 1) ((1 - φ) • z₁ + φ • w))
        volume 0 1 :=
      ((((((hf_cont (i + 2)).mono hB_sub).add
        (continuousOn_const.mul ((hf_cont (i + 1)).mono hB_sub)))).comp
        hseg_c.continuousOn hseg_m).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
    have hi_b : IntervalIntegrable
        (fun φ => f (i + 1) ((1 - φ) • z₁ + φ • w) + c₀ * H_U * f i ((1 - φ) • z₁ + φ • w))
        volume 0 1 :=
      ((((((hf_cont (i + 1)).mono hB_sub).add
        (continuousOn_const.mul ((hf_cont i).mono hB_sub)))).comp
        hseg_c.continuousOn hseg_m).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
    have hI_comb : I_a + (c₀ * H_U) * I_b =
        ∫ φ in (0 : ℝ)..1, G_fn ((1 - φ) • z₁ + φ • w) := by
      dsimp only [I_a, I_b]
      have hint_eq : (∫ φ in (0 : ℝ)..1, G_fn ((1 - φ) • z₁ + φ • w)) =
          ∫ φ in (0 : ℝ)..1,
            ((f (i + 2) ((1 - φ) • z₁ + φ • w) +
                c₁ * H_U * f (i + 1) ((1 - φ) • z₁ + φ • w)) +
              (c₀ * H_U) * (f (i + 1) ((1 - φ) • z₁ + φ • w) +
                c₀ * H_U * f i ((1 - φ) • z₁ + φ • w))) :=
        intervalIntegral.integral_congr fun φ _ => by rw [hG_def]
      rw [hint_eq, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hi_a (hi_b.const_mul _)]
    have hm_b := mul_le_mul_of_nonneg_left hs_b' (mul_nonneg hc₀_nn hHU_pos.le)
    have hsum_ab := add_le_add hs_a' hm_b
    have hrw_rhs : (f (i + 1) w + K_step * I_a) + (c₀ * H_U) * (f i w + K_step * I_b) =
        (f (i + 1) w + c₀ * H_U * f i w) + K_step * (I_a + (c₀ * H_U) * I_b) := by ring
    rw [hrw_rhs, hI_comb] at hsum_ab
    exact hsum_ab
  have hcomb_dh := two_step_segment_closedBall_avg_le hR_s_pos hKstep_nn
    hx₀_B ((hf_cont i).mono hB_sub) hg_cont hG_cont (fun z _ => hG_nn z) hstep1 hstep2
  -- Bound the three terms in `hcomb_dh`.
  let z₀ := sliceCurvUFlux4 g4 U i t
  let z₁_fl := sliceCurvUFlux4 g4 U (i + 1) t
  let z₂ := sliceCurvUFlux4 g4 U (i + 2) t
  let Z_sum := z₀ + z₁_fl + z₂
  have hz0_nn : 0 ≤ z₀ := Real.sqrt_nonneg _
  have hz1_nn : 0 ≤ z₁_fl := Real.sqrt_nonneg _
  have hz2_nn : 0 ≤ z₂ := Real.sqrt_nonneg _
  have hZ_nn : 0 ≤ Z_sum := add_nonneg (add_nonneg hz0_nn hz1_nn) hz2_nn
  have hG_l2_le : Real.sqrt (∫ z in B, (G_fn z) ^ 2) ≤
      6 * Λ * B_t * P_poly * Z_sum := by
    have hpw : ∀ z ∈ B,
        (G_fn z) ^ 2 ≤ 3 * (((f (i + 2) z) ^ 2 +
          ((c₁ + c₀) * H_U) ^ 2 * (f (i + 1) z) ^ 2) +
          (c₀ ^ 2 * H_U ^ 2) ^ 2 * (f i z) ^ 2) := by
      intro z _
      have hG_eq : G_fn z =
          f (i + 2) z + ((c₁ + c₀) * H_U) * f (i + 1) z + (c₀ ^ 2 * H_U ^ 2) * f i z := by
        rw [hG_def]; ring
      have hdiff : 3 * (((f (i + 2) z) ^ 2 +
            ((c₁ + c₀) * H_U) ^ 2 * (f (i + 1) z) ^ 2) +
            (c₀ ^ 2 * H_U ^ 2) ^ 2 * (f i z) ^ 2) -
          (f (i + 2) z + ((c₁ + c₀) * H_U) * f (i + 1) z + (c₀ ^ 2 * H_U ^ 2) * f i z) ^ 2 =
          (f (i + 2) z - ((c₁ + c₀) * H_U) * f (i + 1) z) ^ 2 +
            (f (i + 2) z - (c₀ ^ 2 * H_U ^ 2) * f i z) ^ 2 +
            (((c₁ + c₀) * H_U) * f (i + 1) z - (c₀ ^ 2 * H_U ^ 2) * f i z) ^ 2 := by ring
      rw [hG_eq]
      exact sub_nonneg.mp (by rw [hdiff]; positivity)
    have hi2 : IntegrableOn (fun z => (f (i + 2) z) ^ 2) B volume :=
      (((hf_cont (i + 2)).mono hB_sub).pow 2).integrableOn_compact hB_cpt
    have hi1 : IntegrableOn (fun z => (f (i + 1) z) ^ 2) B volume :=
      (((hf_cont (i + 1)).mono hB_sub).pow 2).integrableOn_compact hB_cpt
    have hi0 : IntegrableOn (fun z => (f i z) ^ 2) B volume :=
      (((hf_cont i).mono hB_sub).pow 2).integrableOn_compact hB_cpt
    have hi_rhs : IntegrableOn
        (fun z => 3 * (((f (i + 2) z) ^ 2 + ((c₁ + c₀) * H_U) ^ 2 * (f (i + 1) z) ^ 2) +
          (c₀ ^ 2 * H_U ^ 2) ^ 2 * (f i z) ^ 2)) B volume :=
      (((hi2.add (hi1.const_mul (((c₁ + c₀) * H_U) ^ 2))).add
        (hi0.const_mul ((c₀ ^ 2 * H_U ^ 2) ^ 2))).const_mul 3)
    have hm := setIntegral_mono_on (μ := volume)
      (f := fun z => (G_fn z) ^ 2)
      (g := fun z => 3 * (((f (i + 2) z) ^ 2 + ((c₁ + c₀) * H_U) ^ 2 * (f (i + 1) z) ^ 2) +
        (c₀ ^ 2 * H_U ^ 2) ^ 2 * (f i z) ^ 2))
      ((hG_cont.pow 2).integrableOn_compact hB_cpt)
      hi_rhs measurableSet_closedBall hpw
    have hadd1 : (∫ z in B, (((f (i + 2) z) ^ 2 + ((c₁ + c₀) * H_U) ^ 2 * (f (i + 1) z) ^ 2) +
          (c₀ ^ 2 * H_U ^ 2) ^ 2 * (f i z) ^ 2)) =
        (∫ z in B, ((f (i + 2) z) ^ 2 + ((c₁ + c₀) * H_U) ^ 2 * (f (i + 1) z) ^ 2)) +
          ∫ z in B, (c₀ ^ 2 * H_U ^ 2) ^ 2 * (f i z) ^ 2 :=
      MeasureTheory.integral_add (μ := volume.restrict B)
        (hi2.add (hi1.const_mul (((c₁ + c₀) * H_U) ^ 2)))
        (hi0.const_mul ((c₀ ^ 2 * H_U ^ 2) ^ 2))
    have hadd2 : (∫ z in B, ((f (i + 2) z) ^ 2 + ((c₁ + c₀) * H_U) ^ 2 * (f (i + 1) z) ^ 2)) =
        (∫ z in B, (f (i + 2) z) ^ 2) + ∫ z in B, ((c₁ + c₀) * H_U) ^ 2 * (f (i + 1) z) ^ 2 :=
      MeasureTheory.integral_add (μ := volume.restrict B)
        hi2 (hi1.const_mul (((c₁ + c₀) * H_U) ^ 2))
    rw [MeasureTheory.integral_const_mul, hadd1, hadd2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hm
    have hsq_k : ∀ k : ℕ, (∫ z in B, (f k z) ^ 2) ≤ ((3 * Λ * B_t) * sliceCurvUFlux4 g4 U k t) ^ 2 := by
      intro k
      have hk_le := hf_l2_le k
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hk_le 2
      rwa [Real.sq_sqrt (setIntegral_nonneg measurableSet_closedBall fun z _ => sq_nonneg _)] at h1
    have hsq2 := hsq_k (i + 2)
    have hsq1 := hsq_k (i + 1)
    have hsq0 := hsq_k i
    have htot_sq : (∫ z in B, (G_fn z) ^ 2) ≤ (6 * Λ * B_t * P_poly * Z_sum) ^ 2 := by
      have hm1 := mul_le_mul_of_nonneg_left hsq1 (sq_nonneg ((c₁ + c₀) * H_U))
      have hm0 := mul_le_mul_of_nonneg_left hsq0 (sq_nonneg (c₀ ^ 2 * H_U ^ 2))
      have hsum3 : 3 * ((3 * Λ * B_t * z₂) ^ 2 +
          ((c₁ + c₀) * H_U) ^ 2 * (3 * Λ * B_t * z₁_fl) ^ 2 +
          (c₀ ^ 2 * H_U ^ 2) ^ 2 * (3 * Λ * B_t * z₀) ^ 2) ≤
          4 * (3 * Λ * B_t) ^ 2 * (z₂ + (c₁ + c₀) * H_U * z₁_fl + c₀ ^ 2 * H_U ^ 2 * z₀) ^ 2 := by
        have hcross : z₂ ^ 2 + ((c₁ + c₀) * H_U * z₁_fl) ^ 2 + (c₀ ^ 2 * H_U ^ 2 * z₀) ^ 2 ≤
            (z₂ + (c₁ + c₀) * H_U * z₁_fl + c₀ ^ 2 * H_U ^ 2 * z₀) ^ 2 := by
          have hdiff : (z₂ + (c₁ + c₀) * H_U * z₁_fl + c₀ ^ 2 * H_U ^ 2 * z₀) ^ 2 -
              (z₂ ^ 2 + ((c₁ + c₀) * H_U * z₁_fl) ^ 2 + (c₀ ^ 2 * H_U ^ 2 * z₀) ^ 2) =
              2 * (z₂ * ((c₁ + c₀) * H_U * z₁_fl) + z₂ * (c₀ ^ 2 * H_U ^ 2 * z₀) +
                ((c₁ + c₀) * H_U * z₁_fl) * (c₀ ^ 2 * H_U ^ 2 * z₀)) := by ring
          exact sub_nonneg.mp (by rw [hdiff]; positivity)
        have h3_le_4 : 3 * (3 * Λ * B_t) ^ 2 ≤ 4 * (3 * Λ * B_t) ^ 2 :=
          mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
        have hrew : 3 * ((3 * Λ * B_t * z₂) ^ 2 +
            ((c₁ + c₀) * H_U) ^ 2 * (3 * Λ * B_t * z₁_fl) ^ 2 +
            (c₀ ^ 2 * H_U ^ 2) ^ 2 * (3 * Λ * B_t * z₀) ^ 2) =
            (3 * (3 * Λ * B_t) ^ 2) *
              (z₂ ^ 2 + ((c₁ + c₀) * H_U * z₁_fl) ^ 2 + (c₀ ^ 2 * H_U ^ 2 * z₀) ^ 2) := by ring
        rw [hrew]
        exact mul_le_mul h3_le_4 hcross (by positivity) (by positivity)
      have hlin_P : z₂ + (c₁ + c₀) * H_U * z₁_fl + c₀ ^ 2 * H_U ^ 2 * z₀ ≤ P_poly * Z_sum := by
        have hdiff : P_poly * Z_sum - (z₂ + (c₁ + c₀) * H_U * z₁_fl + c₀ ^ 2 * H_U ^ 2 * z₀) =
            (z₀ + z₁_fl) + (c₁ + c₀) * H_U * (z₀ + z₂) + c₀ ^ 2 * H_U ^ 2 * (z₁_fl + z₂) := by
          dsimp only [P_poly, Z_sum]; ring
        exact sub_nonneg.mp (by rw [hdiff]; positivity)
      have hsq_P : (z₂ + (c₁ + c₀) * H_U * z₁_fl + c₀ ^ 2 * H_U ^ 2 * z₀) ^ 2 ≤
          (P_poly * Z_sum) ^ 2 :=
        pow_le_pow_left₀
          (add_nonneg (add_nonneg hz2_nn
            (mul_nonneg (mul_nonneg (add_nonneg hc₁_nn hc₀_nn) hHU_pos.le) hz1_nn))
            (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hz0_nn))
          hlin_P 2
      have h4_eq : 4 * (3 * Λ * B_t) ^ 2 * (P_poly * Z_sum) ^ 2 =
          (6 * Λ * B_t * P_poly * Z_sum) ^ 2 := by ring
      have hstep_a : (∫ z in B, (G_fn z) ^ 2) ≤
          3 * ((3 * Λ * B_t * z₂) ^ 2 +
            ((c₁ + c₀) * H_U) ^ 2 * (3 * Λ * B_t * z₁_fl) ^ 2 +
            (c₀ ^ 2 * H_U ^ 2) ^ 2 * (3 * Λ * B_t * z₀) ^ 2) := by
        dsimp only [z₂, z₁_fl, z₀]
        linarith only [hm, hsq2, hm1, hm0]
      exact le_trans hstep_a (le_trans hsum3
        (by rw [← h4_eq]; exact mul_le_mul_of_nonneg_left hsq_P (by positivity)))
    have hrhs_nn : 0 ≤ 6 * Λ * B_t * P_poly * Z_sum :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (le_trans zero_le_one hBt_ge1))
        (le_trans zero_le_one hP_ge1)) hZ_nn
    rw [← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt htot_sq
  have hg_avg_le : V⁻¹ * (∫ w in B, g_fn w) ≤
      (12 / Real.sqrt unitClosedBallVol3) * Λ * B_t * τ ^ (-(3 : ℝ) / 2) *
        (P_poly * Z_sum) := by
    have hi_g1 : IntegrableOn (f (i + 1)) B volume :=
      ((hf_cont (i + 1)).mono hB_sub).integrableOn_compact hB_cpt
    have hi_g0 : IntegrableOn (f i) B volume :=
      ((hf_cont i).mono hB_sub).integrableOn_compact hB_cpt
    dsimp only [g_fn]
    rw [MeasureTheory.integral_add hi_g1 (hi_g0.const_mul _),
      MeasureTheory.integral_const_mul, mul_add, ← mul_assoc (V⁻¹) (c₀ * H_U)]
    have h1 := hf_avg_le (i + 1)
    have h0 := mul_le_mul_of_nonneg_left (hf_avg_le i) (mul_nonneg hc₀_nn hHU_pos.le)
    have hlin : z₁_fl + (c₀ * H_U) * z₀ ≤ P_poly * Z_sum := by
      have hdiff : P_poly * Z_sum - (z₁_fl + (c₀ * H_U) * z₀) =
          (z₀ + z₂) + c₁ * H_U * (z₀ + z₁_fl + z₂) + c₀ * H_U * (z₁_fl + z₂) +
            c₀ ^ 2 * H_U ^ 2 * (z₀ + z₁_fl + z₂) := by
        dsimp only [P_poly, Z_sum]; ring
      exact sub_nonneg.mp (by rw [hdiff]; positivity)
    have hK_c : 0 ≤ (12 / Real.sqrt unitClosedBallVol3) * Λ * B_t * τ ^ (-(3 : ℝ) / 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg
        (div_nonneg (by norm_num) (Real.sqrt_nonneg _)) hΛ_pos.le)
        (le_trans zero_le_one hBt_ge1)) (Real.rpow_nonneg hτ_pos.le _)
    have hrew : V⁻¹ * (∫ x in B, f (i + 1) x) + V⁻¹ * (c₀ * H_U) * (∫ x in B, f i x) =
        V⁻¹ * (∫ x in B, f (i + 1) x) + (c₀ * H_U) * (V⁻¹ * ∫ x in B, f i x) := by ring
    rw [hrew]
    calc V⁻¹ * (∫ x in B, f (i + 1) x) + (c₀ * H_U) * (V⁻¹ * ∫ x in B, f i x)
        ≤ (12 / Real.sqrt unitClosedBallVol3) * Λ * B_t * τ ^ (-(3 : ℝ) / 2) *
            (z₁_fl + (c₀ * H_U) * z₀) := by
          dsimp only [z₁_fl, z₀]; linarith only [h1, h0]
      _ ≤ (12 / Real.sqrt unitClosedBallVol3) * Λ * B_t * τ ^ (-(3 : ℝ) / 2) *
            (P_poly * Z_sum) := mul_le_mul_of_nonneg_left hlin hK_c
  -- Combine all 3 terms using `0 < τ ≤ 1`, `1 ≤ B_t ≤ B_const * τ ^ (-1 / 10000)`, `2 ≤ Λ`.
  let K_V : ℝ := (1 / Real.sqrt unitClosedBallVol3)
  have hKV_pos : 0 < K_V := div_pos one_pos (Real.sqrt_pos.mpr unitClosedBallVol3_pos)
  have hΛ15 : Λ ≤ Λ ^ 5 := le_self_pow₀ (by linarith only [hΛ]) (by norm_num)
  have hΛ35 : Λ ^ 3 ≤ Λ ^ 5 := pow_le_pow_right₀ (by linarith only [hΛ]) (by norm_num)
  have hBt13 : B_t ≤ B_t ^ 3 := le_self_pow₀ hBt_ge1 (by norm_num)
  have hBt23 : B_t ^ 2 ≤ B_t ^ 3 := pow_le_pow_right₀ hBt_ge1 (by norm_num)
  have hτ1 : τ * τ ^ (-(3 : ℝ) / 2) ≤ τ ^ (-(3 : ℝ) / 2) :=
    mul_le_of_le_one_left (Real.rpow_nonneg hτ_pos.le _) hτ_le1
  have hτ2 : τ ^ 2 * τ ^ (-(3 : ℝ) / 2) ≤ τ ^ (-(3 : ℝ) / 2) :=
    mul_le_of_le_one_left (Real.rpow_nonneg hτ_pos.le _) (pow_le_one₀ hτ_pos.le hτ_le1)
  have hterm1 : V⁻¹ * (∫ y in B, f i y) ≤
      12 * K_V * Λ ^ 5 * B_t ^ 3 * P_poly * τ ^ (-(3 : ℝ) / 2) * Z_sum := by
    have h0 := hf_avg_le i
    have hz0_le : z₀ ≤ P_poly * Z_sum := by
      have hdiff : P_poly * Z_sum - z₀ =
          (P_poly - 1) * z₀ + P_poly * (z₁_fl + z₂) := by
        dsimp only [Z_sum]; ring
      have hp1 : 0 ≤ P_poly - 1 := sub_nonneg.mpr hP_ge1
      have hp0 : 0 ≤ P_poly := le_trans zero_le_one hP_ge1
      exact sub_nonneg.mp (by rw [hdiff]; positivity)
    have hm1 : Λ * B_t ≤ Λ ^ 5 * B_t ^ 3 :=
      mul_le_mul hΛ15 hBt13 (le_trans zero_le_one hBt_ge1) (pow_nonneg hΛ_pos.le 5)
    have hm2 := mul_le_mul
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ 12 * K_V))
        (Real.rpow_nonneg hτ_pos.le (-(3 : ℝ) / 2)))
      hz0_le hz0_nn (by positivity)
    dsimp only [K_V, z₀] at hm2 ⊢
    linarith [h0, hm2, (by ring :
      12 * (1 / Real.sqrt unitClosedBallVol3) * (Λ * B_t) * τ ^ (-(3 : ℝ) / 2) *
          sliceCurvUFlux4 g4 U i t =
        (12 / Real.sqrt unitClosedBallVol3) * Λ * B_t * τ ^ (-(3 : ℝ) / 2) *
          sliceCurvUFlux4 g4 U i t),
      (by ring :
      12 * (1 / Real.sqrt unitClosedBallVol3) * (Λ ^ 5 * B_t ^ 3) * τ ^ (-(3 : ℝ) / 2) *
          (P_poly * Z_sum) =
        12 * (1 / Real.sqrt unitClosedBallVol3) * Λ ^ 5 * B_t ^ 3 * P_poly *
          τ ^ (-(3 : ℝ) / 2) * Z_sum)]
  have hterm2 : K_step * (V⁻¹ * ∫ w in B, g_fn w) ≤
      48 * K_V * Λ ^ 5 * B_t ^ 3 * P_poly * τ ^ (-(3 : ℝ) / 2) * Z_sum := by
    have hm_g := mul_le_mul_of_nonneg_left hg_avg_le hKstep_nn
    have hrew : K_step * ((12 / Real.sqrt unitClosedBallVol3) * Λ * B_t * τ ^ (-(3 : ℝ) / 2) *
          (P_poly * Z_sum)) =
        48 * K_V * (Λ ^ 3 * B_t ^ 2) * (τ * τ ^ (-(3 : ℝ) / 2)) * (P_poly * Z_sum) := by
      dsimp only [K_step, K_V]; ring
    rw [hrew] at hm_g
    have hm1 : Λ ^ 3 * B_t ^ 2 ≤ Λ ^ 5 * B_t ^ 3 :=
      mul_le_mul hΛ35 hBt23 (sq_nonneg _) (pow_nonneg hΛ_pos.le 5)
    have hm2 : (Λ ^ 3 * B_t ^ 2) * (τ * τ ^ (-(3 : ℝ) / 2)) ≤
        (Λ ^ 5 * B_t ^ 3) * τ ^ (-(3 : ℝ) / 2) :=
      mul_le_mul hm1 hτ1 (mul_nonneg hτ_pos.le (Real.rpow_nonneg hτ_pos.le _))
        (mul_nonneg (pow_nonneg hΛ_pos.le 5) (pow_nonneg (le_trans zero_le_one hBt_ge1) 3))
    have hm3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm2 (by positivity : 0 ≤ 48 * K_V))
      (mul_nonneg (le_trans zero_le_one hP_ge1) hZ_nn)
    linarith [hm_g, hm3, (by ring :
      48 * K_V * ((Λ ^ 3 * B_t ^ 2) * (τ * τ ^ (-(3 : ℝ) / 2))) * (P_poly * Z_sum) =
        48 * K_V * (Λ ^ 3 * B_t ^ 2) * (τ * τ ^ (-(3 : ℝ) / 2)) * (P_poly * Z_sum)),
      (by ring :
      48 * K_V * ((Λ ^ 5 * B_t ^ 3) * τ ^ (-(3 : ℝ) / 2)) * (P_poly * Z_sum) =
        48 * K_V * Λ ^ 5 * B_t ^ 3 * P_poly * τ ^ (-(3 : ℝ) / 2) * Z_sum)]
  have hterm3 : K_step ^ 2 * (12 * (Real.sqrt V)⁻¹ * Real.sqrt (∫ z in B, (G_fn z) ^ 2)) ≤
      4608 * K_V * Λ ^ 5 * B_t ^ 3 * P_poly * τ ^ (-(3 : ℝ) / 2) * Z_sum := by
    have hprod_v := mul_le_mul hinv_sqrtV_le hG_l2_le (Real.sqrt_nonneg _)
      (mul_nonneg (div_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (Real.rpow_nonneg hτ_pos.le _))
    have hm_k := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hprod_v (by norm_num : (0 : ℝ) ≤ 12))
      (sq_nonneg K_step)
    have hrew : K_step ^ 2 * (12 * (((4 / Real.sqrt unitClosedBallVol3) * τ ^ (-(3 : ℝ) / 2)) *
          (6 * Λ * B_t * P_poly * Z_sum))) =
        4608 * K_V * Λ ^ 5 * B_t ^ 3 * P_poly * (τ ^ 2 * τ ^ (-(3 : ℝ) / 2)) * Z_sum := by
      dsimp only [K_step, K_V]; ring
    rw [hrew] at hm_k
    have hm2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hτ2
        (mul_nonneg (mul_nonneg (mul_nonneg (by positivity : 0 ≤ 4608 * K_V)
          (pow_nonneg hΛ_pos.le 5)) (pow_nonneg (le_trans zero_le_one hBt_ge1) 3))
          (le_trans zero_le_one hP_ge1)))
      hZ_nn
    rw [← mul_assoc (12 : ℝ)] at hm_k
    exact le_trans hm_k hm2
  have hsum_3 : f i x₀ ≤
      5000 * K_V * Λ ^ 5 * B_t ^ 3 * P_poly * τ ^ (-(3 : ℝ) / 2) * Z_sum := by
    have h4668 : 12 + 48 + 4608 ≤ (5000 : ℝ) := by norm_num
    have hcommon_nn : 0 ≤ K_V * Λ ^ 5 * B_t ^ 3 * P_poly * τ ^ (-(3 : ℝ) / 2) * Z_sum :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hKV_pos.le
        (pow_nonneg hΛ_pos.le 5)) (pow_nonneg (le_trans zero_le_one hBt_ge1) 3))
        (le_trans zero_le_one hP_ge1)) (Real.rpow_nonneg hτ_pos.le _)) hZ_nn
    have hm := mul_le_mul_of_nonneg_right h4668 hcommon_nn
    linarith [hcomb_dh, hterm1, hterm2, hterm3, hm]
  -- Replace `B_t ^ 3 * τ ^ (-3 / 2)` by `B_const ^ 3 * τ ^ (-151 / 100)`.
  have hBt_τ : B_t ^ 3 * τ ^ (-(3 : ℝ) / 2) ≤ B_const ^ 3 * τ ^ (-(151 : ℝ) / 100) := by
    have hBt3 : B_t ^ 3 ≤ B_const ^ 3 * τ ^ (-(3 : ℝ) / 10000) := by
      have hp3 := pow_le_pow_left₀ (le_trans zero_le_one hBt_ge1) hBt_le 3
      rw [mul_pow B_const] at hp3
      have hrp3 : (τ ^ (-(1 : ℝ) / 10000)) ^ 3 = τ ^ (-(3 : ℝ) / 10000) := by
        calc (τ ^ (-(1 : ℝ) / 10000)) ^ 3
            = (τ ^ (-(1 : ℝ) / 10000)) ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast _ 3).symm
          _ = τ ^ ((-(1 : ℝ) / 10000) * (3 : ℕ)) := (Real.rpow_mul hτ_pos.le _ _).symm
          _ = τ ^ (-(3 : ℝ) / 10000) := by congr 1; push_cast; ring
      rwa [hrp3] at hp3
    calc B_t ^ 3 * τ ^ (-(3 : ℝ) / 2)
        ≤ (B_const ^ 3 * τ ^ (-(3 : ℝ) / 10000)) * τ ^ (-(3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hBt3 (Real.rpow_nonneg hτ_pos.le _)
      _ = B_const ^ 3 * (τ ^ (-(3 : ℝ) / 10000) * τ ^ (-(3 : ℝ) / 2)) := by ring
      _ ≤ B_const ^ 3 * τ ^ (-(151 : ℝ) / 100) := by
          rw [← Real.rpow_add hτ_pos]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ_le1 (by norm_num))
            (pow_nonneg (le_trans zero_le_one hBc_ge1) 3)
  have hfin := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hBt_τ
      (mul_nonneg (mul_nonneg (by positivity : 0 ≤ 5000 * K_V) (pow_nonneg hΛ_pos.le 5))
        (le_trans zero_le_one hP_ge1)))
    hZ_nn
  have hl_eq : 5000 * K_V * Λ ^ 5 * P_poly * (B_t ^ 3 * τ ^ (-(3 : ℝ) / 2)) * Z_sum =
      5000 * K_V * Λ ^ 5 * B_t ^ 3 * P_poly * τ ^ (-(3 : ℝ) / 2) * Z_sum := by ring
  have hr_eq : 5000 * K_V * Λ ^ 5 * P_poly * (B_const ^ 3 * τ ^ (-(151 : ℝ) / 100)) * Z_sum =
      C_sob * (-t) ^ (-(151 : ℝ) / 100) *
        (sliceCurvUFlux4 g4 U i t + sliceCurvUFlux4 g4 U (i + 1) t +
          sliceCurvUFlux4 g4 U (i + 2) t) := by
    dsimp only [C_sob, K_V, τ, Z_sum, z₀, z₁_fl, z₂]; ring
  rw [hl_eq, hr_eq] at hfin
  exact le_trans hsum_3 hfin

/-! ### 4A.4. Geodesic Descent Along `U` and All-Order Cone-Wide Curvature Boundedness -/

set_option maxHeartbeats 400000 in
/-- **Unified Geodesic-Ray Antitone Descent Along `U` (`curvUNorm4_geodesic_descent_of_rpow`)**:
Along every normal geodesic ray `τ ↦ q(τ) = patchPos4 A.Z (τ, y)` entering `{q 0 > -A.a / 2}` at
`τ₁ ∈ (0, s_q)`, `d(q(τ) 0)/dτ = U(q(τ)) 0 ≥ Λ⁻¹` and `U(q(τ))ᵀ G_U U(q(τ)) = 1`. Consequently,
for any `β ≠ 1` and any power bound `curvUNorm4 g4 U (i + 1) r ≤ C_next * (-r 0) ^ (-β)` on
`{r ∈ semiClosedCone4 A.a | -A.a / 2 ≤ r 0}`, the regularized combination
`e^{-(2 i + 8) H_U (τ - τ₁)} √(S_i(q(τ)) + ε²) + ((Λ * C_next) / (1 - β)) (-q(τ) 0) ^ (1 - β)`
is antitone on `[τ₁, s_q]`, lowering exponent `β = 151 / 100` to `(-q 0) ^ (-60 / 100)` and
lowering exponent `β = 60 / 100` to `O(1)` uniformly across `semiClosedCone4 A.a`. -/
lemma curvUNorm4_geodesic_descent_of_rpow {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4)
    {y_tip : Vec3}
    (htip_tend0 : Filter.Tendsto (fun s => patchPos4 A.Z (s, y_tip))
      (nhdsWithin (patchStopTime R A.𝒟_open A.Z y_tip)
        (Iio (patchStopTime R A.𝒟_open A.Z y_tip)))
      (nhds (0 : SpacetimePt4)))
    (hoff_tip_lat : ∀ y ∈ Metric.ball (0 : Vec3) A.a, y ≠ y_tip →
      (patchStopTime R A.𝒟_open A.Z y, y) ∈ A.𝒟_open ∧
      patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y) ∈ shrinkingCone4 R ∧
      ‖spatialPart4 (patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y))‖ =
        -(patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y)) 0)
    (i : ℕ) {β C_next M_slab : ℝ} (hβ_ne : 1 - β ≠ 0) (hC_next : 0 ≤ C_next)
    (hM_slab_nn : 0 ≤ M_slab)
    (hslab_i : ∀ q ∈ semiClosedCone4 A.a, q 0 ≤ -A.a / 2 →
      curvUNorm4 (dev.pullbackMetric Φ) (patchNormalVec4 R A.a A.𝒟_open A.Z y_tip) i q ≤ M_slab)
    (hnext_bd : ∀ q ∈ semiClosedCone4 A.a, -A.a / 2 ≤ q 0 →
      curvUNorm4 (dev.pullbackMetric Φ) (patchNormalVec4 R A.a A.𝒟_open A.Z y_tip) (i + 1) q ≤
        C_next * (-q 0) ^ (-β)) :
    let g4 := dev.pullbackMetric Φ
    let U := patchNormalVec4 R A.a A.𝒟_open A.Z y_tip
    ∀ q ∈ semiClosedCone4 A.a, -A.a / 2 < q 0 →
      curvUNorm4 g4 U i q ≤
        Real.exp ((2 * (i : ℝ) + 8) / 8) *
          (M_slab + ((Λ * C_next) / (1 - β)) *
            ((A.a / 2) ^ (1 - β) - (-q 0) ^ (1 - β))) := by
  intro g4 U q hq hq_gt
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hZ_adm : ∀ p ∈ A.𝒟_open, state20Pos (A.Z p) ∈ windowAdmOpen4 W.toShrinkingVacuumEndWindow4 :=
    fun p hp => (A.hZ_star p hp).2.1
  obtain ⟨hpos_cd, _, _, _, _, _, _, _, hinit0⟩ :=
    patch_smoothness_and_initial dev W.toShrinkingVacuumEndWindow4 A.a A.h𝒟_open A.hZ_cd
      A.hZ_zero hZ_adm
  obtain ⟨hbasic, _, hint_ball, _, _, _⟩ :=
    patchStopTime_props_and_open_domain dev hΛ W A
  obtain ⟨hsemi_sub_D, hsemi_bij, hbij_inv_semi, hleft_semi, hright_semi, _, _,
      hframe_reg, hframe_pt, hU_deform⟩ :=
    patchSemiInv4_and_normalVec_props dev hR hΛ W A htip_tend0 hoff_tip_lat
  obtain ⟨hU_adm, _, hvac, hg4_cd, _, _, _⟩ :=
    windowAdmOpen4_props dev W.toShrinkingVacuumEndWindow4
  obtain ⟨⟨_, hsemi_adm⟩, ⟨hSi_cont, hSi_cd, _⟩, _, hpt_coerc_i, _, _, _⟩ :=
    curvU_regularity_and_flux_bounds dev hR hΛ W A htip_tend0 hoff_tip_lat i
  let E_semi := patchSemiInv4 R A.a A.𝒟_open A.Z y_tip
  let p_q := E_semi q
  have hp_semi : p_q ∈ patchSemiDomain R A.a A.𝒟_open A.Z y_tip :=
    hbij_inv_semi.mapsTo hq
  have hEp_q : patchPos4 A.Z p_q = q := hright_semi q hq
  let s_q := p_q.1
  let y_q := p_q.2
  have hs_pos : 0 < s_q := hp_semi.1
  have hy_ball : y_q ∈ Metric.ball (0 : Vec3) A.a := hp_semi.2.1
  have hy_cb : y_q ∈ Metric.closedBall (0 : Vec3) A.a := Metric.ball_subset_closedBall hy_ball
  have hy_adm := A.hball_Y y_q hy_cb
  have hs_le_L : s_q ≤ patchStopTime R A.𝒟_open A.Z y_q :=
    hp_semi.2.2.elim le_of_lt (fun h => le_of_eq h.1)
  have hs_le_Λa : s_q ≤ Λ * A.a := le_trans hs_le_L (hbasic y_q hy_cb).2.2.2.2
  -- Verify `Icc 0 s_q` lies in `A.𝒟_open`.
  have hseg_D : ∀ τ ∈ Icc 0 s_q, (τ, y_q) ∈ A.𝒟_open := by
    intro τ hτ
    have hp_D : (s_q, y_q) ∈ A.𝒟_open := hsemi_sub_D hp_semi
    have hθ : τ / s_q ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hτ.1 hs_pos.le, (div_le_one hs_pos).mpr hτ.2⟩
    have hst := (A.hZ_star (s_q, y_q) hp_D).2.2 (τ / s_q) hθ
    have hmul : (τ / s_q) * s_q = τ := div_mul_cancel₀ τ hs_pos.ne'
    simpa only [hmul] using hst
  obtain ⟨hU0_pos, hcomp_d, _, _⟩ :=
    patch_time_strictMono_on_open dev W.toShrinkingVacuumEndWindow4 A.h𝒟_open A.hZ_cd
      A.hZ_zero hZ_adm A.hZ_ode A.hZ_orth hy_adm hs_pos.le hseg_D
  let γ : ℝ → SpacetimePt4 := fun τ => patchPos4 A.Z (τ, y_q)
  have hγ_cont : ContinuousOn γ (Icc 0 s_q) :=
    hpos_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hseg_D
  have hγ0_t : (γ 0) 0 = -A.a := by
    dsimp only [γ]; rw [(hinit0 y_q hy_adm).1, mkSpacetimePt4_zero]
  have hγs_t : (γ s_q) 0 = q 0 := by
    dsimp only [γ, s_q, y_q]; rw [Prod.mk.eta, hEp_q]
  have hγt_cont : ContinuousOn (fun τ => (γ τ) 0) (Icc 0 s_q) :=
    (coordCLM4 0).continuous.comp_continuousOn hγ_cont
  have hγt_strictMono : StrictMonoOn (fun τ => (γ τ) 0) (Icc 0 s_q) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 s_q) hγt_cont ?_
    rw [interior_Icc]
    intro τ hτ
    have hτ_cc : τ ∈ Icc 0 s_q := ⟨hτ.1.le, hτ.2.le⟩
    rw [(hcomp_d τ hτ_cc 0).deriv]
    exact hU0_pos τ hτ_cc
  -- Intermediate value theorem gives `τ₁ ∈ Ioo 0 s_q` with `(γ τ₁) 0 = -A.a / 2`.
  have htarget_mem : -A.a / 2 ∈ Icc ((γ 0) 0) ((γ s_q) 0) := by
    rw [hγ0_t, hγs_t]
    exact ⟨by linarith [A.ha_pos], hq_gt.le⟩
  obtain ⟨τ₁, hτ₁_cc, hτ₁_eq⟩ := intermediate_value_Icc hs_pos.le hγt_cont htarget_mem
  change (γ τ₁) 0 = -A.a / 2 at hτ₁_eq
  have hτ₁_pos : 0 < τ₁ := by
    refine lt_of_le_of_ne hτ₁_cc.1 fun h0 => ?_
    rw [← h0, hγ0_t] at hτ₁_eq
    linarith [A.ha_pos, hτ₁_eq]
  have hτ₁_lt : τ₁ < s_q := by
    refine lt_of_le_of_ne hτ₁_cc.2 fun hs => ?_
    rw [hs, hγs_t] at hτ₁_eq
    linarith only [hq_gt, hτ₁_eq]
  -- Every `τ ∈ Ioo 0 s_q` maps into `fullOpenCone4 A.a` with `(τ, y_q) ∈ patchSemiDomain`.
  have hγ_full : ∀ τ ∈ Ioo 0 s_q, γ τ ∈ fullOpenCone4 A.a := fun τ hτ =>
    (hint_ball y_q hy_ball).2.2 τ ⟨hτ.1, lt_of_lt_of_le hτ.2 hs_le_L⟩
  have hγ_semi : ∀ τ ∈ Icc τ₁ s_q, γ τ ∈ semiClosedCone4 A.a := by
    intro τ hτ
    rcases eq_or_lt_of_le hτ.2 with rfl | hlt
    · dsimp only [γ, s_q, y_q]; rw [Prod.mk.eta, hEp_q]; exact hq
    · exact fullOpenCone4_subset_semiClosedCone4 A.a
        (hγ_full τ ⟨lt_of_lt_of_le hτ₁_pos hτ.1, hlt⟩)
  have hγ_t_range : ∀ τ ∈ Icc τ₁ s_q, -A.a / 2 ≤ (γ τ) 0 ∧ (γ τ) 0 ≤ q 0 := fun τ hτ =>
    ⟨by rw [← hτ₁_eq]; exact hγt_strictMono.monotoneOn hτ₁_cc ⟨le_trans hτ₁_pos.le hτ.1, hτ.2⟩ hτ.1,
     by rw [← hγs_t]; exact hγt_strictMono.monotoneOn ⟨le_trans hτ₁_pos.le hτ.1, hτ.2⟩ ⟨hs_pos.le, le_rfl⟩ hτ.2⟩
  have hU_on_ray : ∀ τ ∈ Ioo τ₁ s_q, U (γ τ) = patchFrame4 A.Z (τ, y_q) 0 := by
    intro τ hτ
    have hp_τ : (τ, y_q) ∈ patchSemiDomain R A.a A.𝒟_open A.Z y_tip :=
      ⟨lt_trans hτ₁_pos hτ.1, hy_ball, Or.inl (lt_of_lt_of_le hτ.2 hs_le_L)⟩
    dsimp only [U, patchNormalVec4, patchNormalFrame4, γ]
    rw [hleft_semi (τ, y_q) hp_τ]
  have hγ_deriv : ∀ τ ∈ Ioo τ₁ s_q,
      HasDerivAt γ (∑ μ : Fin 4, (U (γ τ) μ) • basisE4 μ) τ := by
    intro τ hτ
    have hτ_cc : τ ∈ Icc 0 s_q := ⟨(lt_trans hτ₁_pos hτ.1).le, hτ.2.le⟩
    have hfn : γ = fun r => ∑ μ : Fin 4, ((γ r) μ) • basisE4 μ := by
      ext r ν
      rw [piLp_sum_apply, Finset.sum_eq_single ν]
      · simp [basisE4]
      · intro μ _ hne; simp [basisE4, Ne.symm hne]
      · intro h; exact (h (Finset.mem_univ ν)).elim
    have hd : HasDerivAt (fun r => ∑ μ : Fin 4, ((γ r) μ) • basisE4 μ)
        (∑ μ : Fin 4, (patchFrame4 A.Z (τ, y_q) 0 μ) • basisE4 μ) τ :=
      HasDerivAt.fun_sum fun μ _ => (hcomp_d τ hτ_cc μ).smul_const (basisE4 μ)
    rw [← hfn, ← hU_on_ray τ hτ] at hd
    exact hd
  -- Regularize with `ε > 0` and differentiate `Ψ(τ)` on `Ioo τ₁ s_q`.
  let c_i : ℝ := 2 * (i : ℝ) + 8
  let H_U : ℝ := (8 * Λ * A.a)⁻¹
  have hcH_nn : 0 ≤ c_i * H_U :=
    mul_nonneg (by dsimp only [c_i]; positivity)
      (inv_nonneg.mpr (mul_nonneg (mul_nonneg (by norm_num) hΛ_pos.le) A.ha_pos.le))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let ε₀ : ℝ := Real.exp (-(c_i / 8)) * ε
  have hε₀_pos : 0 < ε₀ := mul_pos (Real.exp_pos _) hε
  let ψ : ℝ → ℝ := fun τ => Real.sqrt (curvUNormSq4 g4 U i (γ τ) + ε₀ ^ 2)
  let K_β : ℝ := (Λ * C_next) / (1 - β)
  let Ψ : ℝ → ℝ := fun τ =>
    Real.exp (-(c_i * H_U * (τ - τ₁))) * ψ τ + K_β * (-(γ τ) 0) ^ (1 - β)
  have hΨ_cont : ContinuousOn Ψ (Icc τ₁ s_q) := by
    have hexp_c : Continuous (fun τ => Real.exp (-(c_i * H_U * (τ - τ₁)))) :=
      Real.continuous_exp.comp ((continuous_const.mul (continuous_id.sub continuous_const)).neg)
    have hψ_c : ContinuousOn ψ (Icc τ₁ s_q) :=
      ((hSi_cont.comp (hγ_cont.mono (fun τ hτ => ⟨le_trans hτ₁_pos.le hτ.1, hτ.2⟩))
        hγ_semi).add continuousOn_const).sqrt
    have hrp_c : ContinuousOn (fun τ => (-(γ τ) 0) ^ (1 - β)) (Icc τ₁ s_q) := by
      refine ContinuousOn.rpow_const
        (ContinuousOn.neg (hγt_cont.mono (fun τ hτ => ⟨le_trans hτ₁_pos.le hτ.1, hτ.2⟩)))
        fun τ hτ => Or.inl ?_
      dsimp only
      have hle_q := (hγ_t_range τ hτ).2
      exact ne_of_gt (by linarith [hq.2.1, hle_q])
    exact (hexp_c.continuousOn.mul hψ_c).add (continuousOn_const.mul hrp_c)
  have hΨ_anti : AntitoneOn Ψ (Icc τ₁ s_q) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun τ =>
        Real.exp (-(c_i * H_U * (τ - τ₁))) *
          ((∑ μ : Fin 4, U (γ τ) μ * pderivE4 μ (curvUNormSq4 g4 U i) (γ τ)) / (2 * ψ τ) -
            c_i * H_U * ψ τ) -
        Λ * C_next * U (γ τ) 0 * (-(γ τ) 0) ^ (-β))
      (convex_Icc τ₁ s_q) hΨ_cont ?_ ?_
    · rw [interior_Icc]
      intro τ hτ
      have hτ_cc : τ ∈ Icc τ₁ s_q := ⟨hτ.1.le, hτ.2.le⟩
      have hτ_0s : τ ∈ Icc 0 s_q := ⟨(lt_trans hτ₁_pos hτ.1).le, hτ.2.le⟩
      have hfull : γ τ ∈ fullOpenCone4 A.a := hγ_full τ ⟨lt_trans hτ₁_pos hτ.1, hτ.2⟩
      have hsemi : γ τ ∈ semiClosedCone4 A.a := fullOpenCone4_subset_semiClosedCone4 A.a hfull
      have hS_diff : DifferentiableAt ℝ (curvUNormSq4 g4 U i) (γ τ) :=
        ((hSi_cd.contDiffAt ((isOpen_fullOpenCone4 A.a).mem_nhds hfull)).differentiableAt (by simp))
      have hdS : HasDerivAt (fun r => curvUNormSq4 g4 U i (γ r))
          (∑ μ : Fin 4, U (γ τ) μ * pderivE4 μ (curvUNormSq4 g4 U i) (γ τ)) τ := by
        have hc := hS_diff.hasFDerivAt.comp_hasDerivAt τ (hγ_deriv τ hτ)
        have hfd : fderiv ℝ (curvUNormSq4 g4 U i) (γ τ)
            (∑ μ : Fin 4, (U (γ τ) μ) • basisE4 μ) =
            ∑ μ : Fin 4, U (γ τ) μ * pderivE4 μ (curvUNormSq4 g4 U i) (γ τ) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun μ _ => by rw [map_smul, smul_eq_mul]; rfl
        rwa [hfd] at hc
      have hS_nn := (hpt_coerc_i (γ τ) hsemi).2.1
      have hdψ : HasDerivAt ψ
          ((∑ μ : Fin 4, U (γ τ) μ * pderivE4 μ (curvUNormSq4 g4 U i) (γ τ)) / (2 * ψ τ)) τ :=
        (hdS.add_const (ε₀ ^ 2)).sqrt
          ((by positivity : (0 : ℝ) < curvUNormSq4 g4 U i (γ τ) + ε₀ ^ 2).ne')
      have hdexp : HasDerivAt (fun r => Real.exp (-(c_i * H_U * (r - τ₁))))
          (Real.exp (-(c_i * H_U * (τ - τ₁))) * (-(c_i * H_U))) τ := by
        have hlin : HasDerivAt (fun r => -(c_i * H_U * (r - τ₁))) (-(c_i * H_U * 1)) τ :=
          (((hasDerivAt_id τ).sub_const τ₁).const_mul (c_i * H_U)).neg
        rw [mul_one] at hlin
        exact hlin.exp
      have hd1 : HasDerivAt (fun r => Real.exp (-(c_i * H_U * (r - τ₁))) * ψ r)
          (Real.exp (-(c_i * H_U * (τ - τ₁))) *
            ((∑ μ : Fin 4, U (γ τ) μ * pderivE4 μ (curvUNormSq4 g4 U i) (γ τ)) / (2 * ψ τ) -
              c_i * H_U * ψ τ)) τ := by
        convert hdexp.mul hdψ using 1
        ring
      have hgt0_pos : 0 < -(γ τ) 0 := by
        have hle_q := (hγ_t_range τ hτ_cc).2
        linarith [hq.2.1, hle_q]
      have hd_negt : HasDerivAt (fun r => -(γ r) 0) (- U (γ τ) 0) τ := by
        have h0 := (hcomp_d τ hτ_0s 0).neg
        rwa [← hU_on_ray τ hτ] at h0
      have hd_rp : HasDerivAt (fun r => K_β * (-(γ r) 0) ^ (1 - β))
          (-(Λ * C_next * U (γ τ) 0 * (-(γ τ) 0) ^ (-β))) τ := by
        convert (hd_negt.rpow_const (p := 1 - β) (Or.inl hgt0_pos.ne')).const_mul K_β using 1
        have hexp_sub : 1 - β - 1 = -β := by ring
        rw [hexp_sub]
        dsimp only [K_β]
        field_simp [hβ_ne]
      have htot := hd1.add hd_rp
      rw [← sub_eq_add_neg] at htot
      exact htot.hasDerivWithinAt
    · rw [interior_Icc]
      intro τ hτ
      have hτ_cc : τ ∈ Icc τ₁ s_q := ⟨hτ.1.le, hτ.2.le⟩
      have hfull : γ τ ∈ fullOpenCone4 A.a := hγ_full τ ⟨lt_trans hτ₁_pos hτ.1, hτ.2⟩
      have hsemi : γ τ ∈ semiClosedCone4 A.a := fullOpenCone4_subset_semiClosedCone4 A.a hfull
      have hadm := hsemi_adm hsemi
      have hU_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun x0 => U x0 μ) (γ τ) := fun μ =>
        (((hframe_reg 0 μ).2.contDiffAt
          ((isOpen_fullOpenCone4 A.a).mem_nhds hfull)).differentiableAt (by simp))
      have hFi_cd : ∀ I : Fin ((i + 2) + 2) → Fin 4,
          ContDiffOn ℝ 1 (fun x0 => iteratedCovRiemannGen4 g4 i x0 I)
            (windowAdmOpen4 W.toShrinkingVacuumEndWindow4) :=
        contDiffOn_iteratedCovRiemannGen4 hU_adm hvac.lorentzian i 1
          (fun a b => (hg4_cd a b).of_le (by simp))
      have hFi_diff : ∀ I : Fin ((i + 2) + 2) → Fin 4,
          DifferentiableAt ℝ (fun x0 => iteratedCovRiemannGen4 g4 i x0 I) (γ τ) :=
        fun I => ((hFi_cd I).contDiffAt (hU_adm.mem_nhds hadm)).differentiableAt one_ne_zero
      have hU_unit := (hpt_coerc_i (γ τ) hsemi).1
      have hdir := directional_pderiv_genObserverNormSq4_le hU_adm
        (fun a b => (hg4_cd a b).of_le (by simp))
        hvac.lorentzian hadm hU_diff hU_unit hFi_diff (U (γ τ))
      have hUU_one : Real.sqrt (dotProduct (U (γ τ))
          ((unitObserverMetric4 g4 (γ τ) (U (γ τ))).mulVec (U (γ τ)))) = 1 := by
        have hq_UU : dotProduct (U (γ τ))
            ((unitObserverMetric4 g4 (γ τ) (U (γ τ))).mulVec (U (γ τ))) = 1 := by
          unfold unitObserverMetric4 unitObserverCovec4
          have hexp : dotProduct (U (γ τ))
              ((Matrix.of fun α β => g4 (γ τ) α β +
                2 * ((g4 (γ τ)).mulVec (U (γ τ))) α *
                  ((g4 (γ τ)).mulVec (U (γ τ))) β).mulVec (U (γ τ))) =
              dotProduct (U (γ τ)) ((g4 (γ τ)).mulVec (U (γ τ))) +
                2 * (dotProduct (U (γ τ)) ((g4 (γ τ)).mulVec (U (γ τ)))) ^ 2 := by
            simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_four]
            ring
          change dotProduct (U (γ τ)) ((Matrix.of _).mulVec (U (γ τ))) = 1
          rw [hexp, hU_unit]
          norm_num
        rw [hq_UU, Real.sqrt_one]
      have hd' :
          |∑ μ : Fin 4, U (γ τ) μ * pderivE4 μ (curvUNormSq4 g4 U i) (γ τ)| ≤
            2 * curvUNorm4 g4 U (i + 1) (γ τ) * curvUNorm4 g4 U i (γ τ) +
            (2 * c_i) * H_U * (curvUNorm4 g4 U i (γ τ)) ^ 2 := by
        have h1 :
            |∑ μ : Fin 4, U (γ τ) μ * pderivE4 μ (curvUNormSq4 g4 U i) (γ τ)| ≤
              2 * 1 * curvUNorm4 g4 U (i + 1) (γ τ) * curvUNorm4 g4 U i (γ τ) +
              (4 * (((i + 2) + 2 : ℕ) : ℝ)) * 1 *
                unitObserverDeformationNorm4 g4 U (γ τ) * (curvUNorm4 g4 U i (γ τ)) ^ 2 := by
          have hd0 :
              |∑ μ : Fin 4, U (γ τ) μ * pderivE4 μ (curvUNormSq4 g4 U i) (γ τ)| ≤
                2 * Real.sqrt (dotProduct (U (γ τ))
                    ((unitObserverMetric4 g4 (γ τ) (U (γ τ))).mulVec (U (γ τ)))) *
                  curvUNorm4 g4 U (i + 1) (γ τ) * curvUNorm4 g4 U i (γ τ) +
                (4 * (((i + 2) + 2 : ℕ) : ℝ)) * Real.sqrt (dotProduct (U (γ τ))
                    ((unitObserverMetric4 g4 (γ τ) (U (γ τ))).mulVec (U (γ τ)))) *
                  unitObserverDeformationNorm4 g4 U (γ τ) * (curvUNorm4 g4 U i (γ τ)) ^ 2 := by
            change |∑ μ : Fin 4, U (γ τ) μ * pderivE4 μ (curvUNormSq4 g4 U i) (γ τ)| ≤ _ at hdir
            simpa only [curvUNorm4, iteratedCovRiemannGen4_succ] using hdir
          rwa [hUU_one] at hd0
        have hdef := hU_deform (γ τ) hfull
        have hcast : (4 * (((i + 2) + 2 : ℕ) : ℝ)) = 2 * c_i := by
          dsimp only [c_i]; push_cast; ring
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdef (by dsimp only [c_i]; positivity : 0 ≤ 2 * c_i))
          (sq_nonneg (curvUNorm4 g4 U i (γ τ)))
        rw [hcast] at h1
        linarith only [h1, hm]
      have hS_nn := (hpt_coerc_i (γ τ) hsemi).2.1
      have hψ_pos : 0 < ψ τ := Real.sqrt_pos.mpr (by positivity)
      have hfi_le_ψ : curvUNorm4 g4 U i (γ τ) ≤ ψ τ := by
        change Real.sqrt (curvUNormSq4 g4 U i (γ τ)) ≤ ψ τ
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε₀])
      have hfi1_nn : 0 ≤ curvUNorm4 g4 U (i + 1) (γ τ) := genObserverNorm4_nonneg _ _ _ _
      have hnum_le :
          (∑ μ : Fin 4, U (γ τ) μ * pderivE4 μ (curvUNormSq4 g4 U i) (γ τ)) ≤
            2 * ψ τ * (curvUNorm4 g4 U (i + 1) (γ τ) + c_i * H_U * ψ τ) := by
        have habs := le_trans (le_abs_self _) hd'
        have hm1 : 2 * curvUNorm4 g4 U (i + 1) (γ τ) * curvUNorm4 g4 U i (γ τ) ≤
            2 * curvUNorm4 g4 U (i + 1) (γ τ) * ψ τ :=
          mul_le_mul_of_nonneg_left hfi_le_ψ (by positivity)
        have hm2 : (2 * c_i) * H_U * (curvUNorm4 g4 U i (γ τ)) ^ 2 ≤
            (2 * c_i) * H_U * (ψ τ) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (genObserverNorm4_nonneg _ _ _ _) hfi_le_ψ 2)
            (by linarith only [hcH_nn])
        linarith [habs, hm1, hm2]
      have hbrack_le :
          (∑ μ : Fin 4, U (γ τ) μ * pderivE4 μ (curvUNormSq4 g4 U i) (γ τ)) / (2 * ψ τ) -
            c_i * H_U * ψ τ ≤ curvUNorm4 g4 U (i + 1) (γ τ) := by
        have hd_le : (∑ μ : Fin 4, U (γ τ) μ * pderivE4 μ (curvUNormSq4 g4 U i) (γ τ)) /
              (2 * ψ τ) ≤
            curvUNorm4 g4 U (i + 1) (γ τ) + c_i * H_U * ψ τ := by
          rw [div_le_iff₀ (by positivity : 0 < 2 * ψ τ)]
          linarith only [hnum_le]
        linarith only [hd_le]
      have hexp_le1 : Real.exp (-(c_i * H_U * (τ - τ₁))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have hnn : 0 ≤ c_i * H_U * (τ - τ₁) := mul_nonneg hcH_nn (sub_nonneg.mpr hτ.1.le)
          linarith only [hnn])
      have hnext_τ := hnext_bd (γ τ) hsemi (hγ_t_range τ hτ_cc).1
      have hU0_ge : Λ⁻¹ ≤ U (γ τ) 0 := (hframe_pt (γ τ) hsemi).2.2.2
      have hΛU0_ge1 : 1 ≤ Λ * U (γ τ) 0 := by
        calc (1 : ℝ) = Λ * Λ⁻¹ := (mul_inv_cancel₀ hΛ_pos.ne').symm
          _ ≤ Λ * U (γ τ) 0 := mul_le_mul_of_nonneg_left hU0_ge hΛ_pos.le
      have hgt0_pos : 0 < -(γ τ) 0 := by
        have hle_q := (hγ_t_range τ hτ_cc).2
        linarith [hq.2.1, hle_q]
      have hlhs1 :
          Real.exp (-(c_i * H_U * (τ - τ₁))) *
            ((∑ μ : Fin 4, U (γ τ) μ * pderivE4 μ (curvUNormSq4 g4 U i) (γ τ)) / (2 * ψ τ) -
              c_i * H_U * ψ τ) ≤ curvUNorm4 g4 U (i + 1) (γ τ) := by
        calc Real.exp (-(c_i * H_U * (τ - τ₁))) * _
            ≤ Real.exp (-(c_i * H_U * (τ - τ₁))) * curvUNorm4 g4 U (i + 1) (γ τ) :=
              mul_le_mul_of_nonneg_left hbrack_le (Real.exp_pos _).le
          _ ≤ 1 * curvUNorm4 g4 U (i + 1) (γ τ) :=
              mul_le_mul_of_nonneg_right hexp_le1 hfi1_nn
          _ = curvUNorm4 g4 U (i + 1) (γ τ) := one_mul _
      have hrhs1 : C_next * (-(γ τ) 0) ^ (-β) ≤
          Λ * C_next * U (γ τ) 0 * (-(γ τ) 0) ^ (-β) := by
        have hm := mul_le_mul_of_nonneg_right hΛU0_ge1
          (mul_nonneg hC_next (Real.rpow_nonneg hgt0_pos.le (-β)))
        linarith [hm, (by ring :
          (Λ * U (γ τ) 0) * (C_next * (-(γ τ) 0) ^ (-β)) =
            Λ * C_next * U (γ τ) 0 * (-(γ τ) 0) ^ (-β))]
      linarith only [hlhs1, hnext_τ, hrhs1]
  -- Evaluate `Ψ s_q ≤ Ψ τ₁` and unwrap the integrating factor `e^{c_i / 8}`.
  have hcomp_end : Ψ s_q ≤ Ψ τ₁ :=
    hΨ_anti ⟨le_rfl, hτ₁_lt.le⟩ ⟨hτ₁_lt.le, le_rfl⟩ hτ₁_lt.le
  dsimp only [Ψ] at hcomp_end
  have hγs_eq : γ s_q = q := by dsimp only [γ, s_q, y_q]; rw [Prod.mk.eta, hEp_q]
  rw [sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul, hτ₁_eq, hγs_eq] at hcomp_end
  have hrad_a2 : -(-A.a / 2) = A.a / 2 := by ring
  rw [hrad_a2] at hcomp_end
  have hψ_sq_ge : curvUNorm4 g4 U i q ≤ ψ s_q := by
    dsimp only [ψ]; rw [hγs_eq]
    change Real.sqrt (curvUNormSq4 g4 U i q) ≤ _
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε₀])
  have hψ_τ1_le : ψ τ₁ ≤ M_slab + ε₀ := by
    have hsemi1 := hγ_semi τ₁ ⟨le_rfl, hτ₁_lt.le⟩
    have hslab1 := hslab_i (γ τ₁) hsemi1 (by rw [hτ₁_eq])
    have hsq1 := (hpt_coerc_i (γ τ₁) hsemi1).2.2.1
    have hrhs_nn : 0 ≤ M_slab + ε₀ := add_nonneg hM_slab_nn hε₀_pos.le
    dsimp only [ψ]
    rw [← Real.sqrt_sq hrhs_nn]
    refine Real.sqrt_le_sqrt ?_
    have hS1_le : curvUNormSq4 g4 U i (γ τ₁) ≤ M_slab ^ 2 := by
      rw [← hsq1]; exact pow_le_pow_left₀ (genObserverNorm4_nonneg _ _ _ _) hslab1 2
    have hcross : 0 ≤ 2 * M_slab * ε₀ := mul_nonneg (mul_nonneg (by norm_num) hM_slab_nn) hε₀_pos.le
    linarith only [hS1_le, hcross]
  have hexp_bound : c_i * H_U * (s_q - τ₁) ≤ c_i / 8 := by
    have hlen : s_q - τ₁ ≤ Λ * A.a := by linarith only [hs_le_Λa, hτ₁_pos]
    have hm := mul_le_mul_of_nonneg_left hlen hcH_nn
    have hsim : c_i * H_U * (Λ * A.a) = c_i / 8 := by
      dsimp only [H_U]
      field_simp [hΛ_pos.ne', A.ha_pos.ne']
    rwa [hsim] at hm
  have hexp_ge : Real.exp (-(c_i / 8)) ≤ Real.exp (-(c_i * H_U * (s_q - τ₁))) :=
    Real.exp_le_exp.mpr (neg_le_neg hexp_bound)
  have h1 : Real.exp (-(c_i / 8)) * curvUNorm4 g4 U i q ≤
      M_slab + ε₀ + K_β * ((A.a / 2) ^ (1 - β) - (-q 0) ^ (1 - β)) := by
    have hm := mul_le_mul hexp_ge hψ_sq_ge (genObserverNorm4_nonneg _ _ _ _) (Real.exp_pos _).le
    linarith only [hm, hcomp_end, hψ_τ1_le]
  have hm_exp := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (c_i / 8)).le
  have hcancel_l : Real.exp (c_i / 8) * (Real.exp (-(c_i / 8)) * curvUNorm4 g4 U i q) =
      curvUNorm4 g4 U i q := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hcancel_ε : Real.exp (c_i / 8) * ε₀ = ε := by
    dsimp only [ε₀]
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [hcancel_l] at hm_exp
  dsimp only [c_i, K_β] at hm_exp hcancel_ε
  linarith [hm_exp, hcancel_ε]

set_option maxHeartbeats 400000 in
/-- **All-Order Cone-Wide `G_U` Curvature Boundedness and Parallel-Frame Curvature Bounds**:
By bootstrapping the integrated `G_U` flux Grönwall step (`sliceCurvUFlux_gronwall_step`),
the 2-step `G_U` slice Sobolev inequality (`sliceCurvUMax4_sobolev_le`), and geodesic descent
along `U` (`curvUNorm4_geodesic_descent_of_rpow`) across `(m + 3) / 2 ≤ m` (`m ≥ 2`), every
covariant derivative order `k : ℕ` satisfies `curvUNorm4 g4 U k q ≤ M_k < ∞` uniformly on
`semiClosedCone4 A.a`, and every parallel-frame curvature component on `patchSemiDomain` is
uniformly bounded by `M_k`. -/
theorem all_order_curvUNorm4_bounded {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4)
    {y_tip : Vec3}
    (htip_tend0 : Filter.Tendsto (fun s => patchPos4 A.Z (s, y_tip))
      (nhdsWithin (patchStopTime R A.𝒟_open A.Z y_tip)
        (Iio (patchStopTime R A.𝒟_open A.Z y_tip)))
      (nhds (0 : SpacetimePt4)))
    (hoff_tip_lat : ∀ y ∈ Metric.ball (0 : Vec3) A.a, y ≠ y_tip →
      (patchStopTime R A.𝒟_open A.Z y, y) ∈ A.𝒟_open ∧
      patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y) ∈ shrinkingCone4 R ∧
      ‖spatialPart4 (patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y))‖ =
        -(patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y)) 0)
    (k : ℕ) :
    let g4 := dev.pullbackMetric Φ
    let U := patchNormalVec4 R A.a A.𝒟_open A.Z y_tip
    ∃ M_k : ℝ, 0 ≤ M_k ∧
      (∀ q ∈ semiClosedCone4 A.a, curvUNorm4 g4 U k q ≤ M_k) ∧
      (∀ p ∈ patchSemiDomain R A.a A.𝒟_open A.Z y_tip,
        ∀ K : Fin ((k + 2) + 2) → Fin 4,
          |genFrameTransform4 (fun μ a => patchFrame4 A.Z p a μ)
            (iteratedCovRiemannGen4 g4 k (patchPos4 A.Z p)) K| ≤ M_k) := by
  intro g4 U
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  obtain ⟨hslab_all, ⟨C_base, hCb_nn, hbase_012⟩⟩ :=
    curvUNorm4_lower_slab_and_low_rank_bounds dev hR hΛ W A htip_tend0 hoff_tip_lat
  obtain ⟨hsemi_sub_D, hsemi_bij, _, hleft_semi, _, _, _, _, _, _⟩ :=
    patchSemiInv4_and_normalVec_props dev hR hΛ W A htip_tend0 hoff_tip_lat
  obtain ⟨_, hcone_sub, hvac, _, _, _, _⟩ :=
    windowAdmOpen4_props dev W.toShrinkingVacuumEndWindow4
  -- Step 1: Prove by induction on `m ≥ 2` that all `r ≤ m` satisfy `O((-q 0) ^ (-60 / 100))`.
  have hsub_all : ∀ m : ℕ, 2 ≤ m →
      ∃ C_m : ℝ, 0 ≤ C_m ∧
        ∀ r ≤ m, ∀ q ∈ semiClosedCone4 A.a,
          curvUNorm4 g4 U r q ≤ C_m * (-q 0) ^ (-(60 : ℝ) / 100) := by
    refine Nat.le_induction ?_ ?_
    · exact ⟨C_base, hCb_nn, hbase_012⟩
    · intro m hm_ge2 ⟨C_m, hCm_nn, hCm_bd⟩
      -- Inner induction on `n ≤ m + 4`: bound `sliceCurvUFluxSq4 g4 U j` for all `j ≤ n`.
      have hflux_upto : ∀ n : ℕ, n ≤ m + 4 →
          ∃ M_n : ℝ, 0 ≤ M_n ∧
            ∀ j ≤ n, ∀ t ∈ Ico (-A.a / 2) (0 : ℝ),
              sliceCurvUFluxSq4 g4 U j t ≤ M_n ∧
              sliceCurvUFlux4 g4 U j t ≤ Real.sqrt M_n := by
        intro n
        induction n with
        | zero =>
            intro _
            obtain ⟨M₀, hM₀_nn, h0_bd⟩ := sliceCurvUFlux_gronwall_step
              dev hR hΛ W A htip_tend0 hoff_tip_lat 0 hCm_nn le_rfl
              (fun r hr => hCm_bd r (by omega))
              (fun r hr => (Nat.not_lt_zero r hr).elim)
            refine ⟨M₀, hM₀_nn, fun j hj t ht => ?_⟩
            have hj0 : j = 0 := by omega
            subst hj0; exact h0_bd t ht
        | succ n ih =>
            intro hn_le
            obtain ⟨M_prev, hMprev_nn, hprev_bd⟩ := ih (by omega)
            obtain ⟨M_next, hMnext_nn, hnext_bd⟩ := sliceCurvUFlux_gronwall_step
              dev hR hΛ W A htip_tend0 hoff_tip_lat (n + 1) hCm_nn hMprev_nn
              (fun r hr => hCm_bd r (by omega))
              (fun r hr t ht => (hprev_bd r (by omega) t ht).1)
            refine ⟨max M_prev M_next, le_max_of_le_left hMprev_nn, fun j hj t ht => ?_⟩
            rcases Nat.of_le_succ hj with hle | rfl
            · exact ⟨le_trans (hprev_bd j hle t ht).1 (le_max_left _ _),
                le_trans (hprev_bd j hle t ht).2 (Real.sqrt_le_sqrt (le_max_left _ _))⟩
            · exact ⟨le_trans (hnext_bd t ht).1 (le_max_right _ _),
                le_trans (hnext_bd t ht).2 (Real.sqrt_le_sqrt (le_max_right _ _))⟩
      obtain ⟨M_top, hMtop_nn, htop_bd⟩ := hflux_upto (m + 4) le_rfl
      -- Apply `sliceCurvUMax4_sobolev_le` at rank `m + 2`.
      obtain ⟨C_sob, hCsob_nn, hsob⟩ :=
        sliceCurvUMax4_sobolev_le dev hR hΛ W A htip_tend0 hoff_tip_lat (m + 2)
      let C_m2 : ℝ := C_sob * (3 * Real.sqrt M_top)
      have hCm2_nn : 0 ≤ C_m2 := mul_nonneg hCsob_nn (by positivity)
      have hm2_pt : ∀ q ∈ semiClosedCone4 A.a, -A.a / 2 ≤ q 0 →
          curvUNorm4 g4 U (m + 2) q ≤ C_m2 * (-q 0) ^ (-(151 : ℝ) / 100) := by
        intro q hq hq_ge
        have ht_mem : q 0 ∈ Ico (-A.a / 2) (0 : ℝ) := ⟨hq_ge, hq.2.1⟩
        have hτ_pos : 0 < -q 0 := neg_pos.mpr hq.2.1
        have hx_mem : spatialPart4 q ∈ Metric.closedBall (0 : Vec3) (-q 0) := by
          simpa only [Metric.mem_closedBall, dist_zero_right] using hq.2.2
        have hq_eq : mkSpacetimePt4 (q 0) (spatialPart4 q) = q := by
          ext μ; fin_cases μ <;> rfl
        have hslice_semi : ∀ z ∈ Metric.closedBall (0 : Vec3) (-q 0),
            mkSpacetimePt4 (q 0) z ∈ semiClosedCone4 A.a := fun z hz =>
          ⟨by simpa only [mkSpacetimePt4_zero] using hq.1,
           by simpa only [mkSpacetimePt4_zero] using hq.2.1,
           by simpa only [spatialPart4_mkSpacetimePt4, mkSpacetimePt4_zero,
             Metric.mem_closedBall, dist_zero_right] using hz⟩
        have hf_cont : ContinuousOn
            (fun z : Vec3 => curvUNorm4 g4 U (m + 2) (mkSpacetimePt4 (q 0) z))
            (Metric.closedBall (0 : Vec3) (-q 0)) :=
          (curvU_regularity_and_flux_bounds dev hR hΛ W A htip_tend0 hoff_tip_lat
            (m + 2)).2.1.2.2.comp (continuous_mkSpacetimePt4_slice (q 0)).continuousOn hslice_semi
        have hbdd : BddAbove
            ((fun z : Vec3 => curvUNorm4 g4 U (m + 2) (mkSpacetimePt4 (q 0) z)) ''
              Metric.closedBall 0 (-q 0)) :=
          ((isCompact_closedBall 0 (-q 0)).image_of_continuousOn hf_cont).bddAbove
        have hle_sup : curvUNorm4 g4 U (m + 2) q ≤ sliceCurvUMax4 g4 U (m + 2) (q 0) := by
          rw [← hq_eq]
          exact le_csSup hbdd ⟨spatialPart4 q, hx_mem, rfl⟩
        have hsob_q := hsob (q 0) ht_mem
        have hf0 := (htop_bd (m + 2) (by omega) (q 0) ht_mem).2
        have hf1 := (htop_bd (m + 3) (by omega) (q 0) ht_mem).2
        have hf2 := (htop_bd (m + 4) (by omega) (q 0) ht_mem).2
        have hsum_fl : sliceCurvUFlux4 g4 U (m + 2) (q 0) +
            sliceCurvUFlux4 g4 U (m + 2 + 1) (q 0) +
            sliceCurvUFlux4 g4 U (m + 2 + 2) (q 0) ≤ 3 * Real.sqrt M_top := by
          have heq1 : m + 2 + 1 = m + 3 := by omega
          have heq2 : m + 2 + 2 = m + 4 := by omega
          rw [heq1, heq2]; linarith only [hf0, hf1, hf2]
        calc curvUNorm4 g4 U (m + 2) q
            ≤ C_sob * (-q 0) ^ (-(151 : ℝ) / 100) *
                (sliceCurvUFlux4 g4 U (m + 2) (q 0) +
                  sliceCurvUFlux4 g4 U (m + 2 + 1) (q 0) +
                  sliceCurvUFlux4 g4 U (m + 2 + 2) (q 0)) := le_trans hle_sup hsob_q
          _ ≤ C_sob * (-q 0) ^ (-(151 : ℝ) / 100) * (3 * Real.sqrt M_top) :=
              mul_le_mul_of_nonneg_left hsum_fl
                (mul_nonneg hCsob_nn (Real.rpow_nonneg hτ_pos.le _))
          _ = C_m2 * (-q 0) ^ (-(151 : ℝ) / 100) := by dsimp only [C_m2]; ring
      -- Geodesic descent (`β = 151 / 100`) lowers `m + 2` to `m + 1` with exponent `-60 / 100`.
      obtain ⟨M_slab1, hMslab1_nn, hslab1, _⟩ := hslab_all (m + 1)
      have hdesc1 := curvUNorm4_geodesic_descent_of_rpow
        dev hR hΛ W A htip_tend0 hoff_tip_lat (m + 1)
        (β := (151 : ℝ) / 100) (by norm_num) hCm2_nn hMslab1_nn hslab1
        (fun q hq hge => by simpa only [neg_div] using hm2_pt q hq hge)
      let C_m1 : ℝ := Real.exp ((2 * ((m + 1 : ℕ) : ℝ) + 8) / 8) *
        (M_slab1 + 2 * Λ * C_m2)
      have hCm1_nn : 0 ≤ C_m1 :=
        mul_nonneg (Real.exp_pos _).le
          (add_nonneg hMslab1_nn (mul_nonneg (mul_nonneg (by positivity) hΛ_pos.le) hCm2_nn))
      have hm1_bd : ∀ q ∈ semiClosedCone4 A.a,
          curvUNorm4 g4 U (m + 1) q ≤ C_m1 * (-q 0) ^ (-(60 : ℝ) / 100) := by
        intro q hq
        have hτ_pos : 0 < -q 0 := neg_pos.mpr hq.2.1
        have hτ_le1 : -q 0 ≤ 1 := by linarith [hq.1, A.ha_le_1]
        have h1_le_rp : (1 : ℝ) ≤ (-q 0) ^ (-(60 : ℝ) / 100) := by
          simpa only [Real.rpow_zero] using
            Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ_le1 (by norm_num : -(60 : ℝ) / 100 ≤ 0)
        rcases le_or_gt (q 0) (-A.a / 2) with hle | hgt
        · have hs := hslab1 q hq hle
          have hMs_le_C : M_slab1 ≤ C_m1 := by
            dsimp only [C_m1]
            have hexp1 : 1 ≤ Real.exp ((2 * ((m + 1 : ℕ) : ℝ) + 8) / 8) :=
              Real.one_le_exp (by positivity)
            have hextra : 0 ≤ 2 * Λ * C_m2 :=
              mul_nonneg (mul_nonneg (by norm_num) hΛ_pos.le) hCm2_nn
            nlinarith [hMslab1_nn, hextra, hexp1]
          calc curvUNorm4 g4 U (m + 1) q ≤ M_slab1 := hs
            _ ≤ C_m1 * 1 := by linarith only [hMs_le_C]
            _ ≤ C_m1 * (-q 0) ^ (-(60 : ℝ) / 100) :=
                mul_le_mul_of_nonneg_left h1_le_rp hCm1_nn
        · have hd := hdesc1 q hq hgt
          have hexp_51 : (-q 0) ^ (1 - (151 : ℝ) / 100) ≤ (-q 0) ^ (-(60 : ℝ) / 100) :=
            Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ_le1 (by norm_num)
          have ha2_nn : 0 ≤ (A.a / 2) ^ (1 - (151 : ℝ) / 100) :=
            Real.rpow_nonneg (half_pos A.ha_pos).le _
          have hterm_le : ((Λ * C_m2) / (1 - (151 : ℝ) / 100)) *
              ((A.a / 2) ^ (1 - (151 : ℝ) / 100) - (-q 0) ^ (1 - (151 : ℝ) / 100)) ≤
              (2 * Λ * C_m2) * (-q 0) ^ (-(60 : ℝ) / 100) := by
            have hrew : ((Λ * C_m2) / (1 - (151 : ℝ) / 100)) *
                ((A.a / 2) ^ (1 - (151 : ℝ) / 100) - (-q 0) ^ (1 - (151 : ℝ) / 100)) =
                ((100 : ℝ) / 51) * Λ * C_m2 * (-q 0) ^ (1 - (151 : ℝ) / 100) -
                  ((100 : ℝ) / 51) * Λ * C_m2 * (A.a / 2) ^ (1 - (151 : ℝ) / 100) := by ring
            rw [hrew]
            have hdrop : 0 ≤ ((100 : ℝ) / 51) * Λ * C_m2 * (A.a / 2) ^ (1 - (151 : ℝ) / 100) :=
              mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hΛ_pos.le) hCm2_nn) ha2_nn
            have h2 : ((100 : ℝ) / 51) * Λ * C_m2 ≤ 2 * Λ * C_m2 := by
              nlinarith [hΛ_pos, hCm2_nn]
            have hm := mul_le_mul h2 hexp_51 (Real.rpow_nonneg hτ_pos.le _)
              (mul_nonneg (mul_nonneg (by norm_num) hΛ_pos.le) hCm2_nn)
            linarith only [hdrop, hm]
          have hM1 : M_slab1 ≤ M_slab1 * (-q 0) ^ (-(60 : ℝ) / 100) := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left h1_le_rp hMslab1_nn
          have hsum_in : M_slab1 + ((Λ * C_m2) / (1 - (151 : ℝ) / 100)) *
              ((A.a / 2) ^ (1 - (151 : ℝ) / 100) - (-q 0) ^ (1 - (151 : ℝ) / 100)) ≤
              (M_slab1 + 2 * Λ * C_m2) * (-q 0) ^ (-(60 : ℝ) / 100) := by
            linarith [hM1, hterm_le]
          calc curvUNorm4 g4 U (m + 1) q
              ≤ Real.exp ((2 * ((m + 1 : ℕ) : ℝ) + 8) / 8) *
                  ((M_slab1 + 2 * Λ * C_m2) * (-q 0) ^ (-(60 : ℝ) / 100)) :=
                le_trans hd (mul_le_mul_of_nonneg_left hsum_in (Real.exp_pos _).le)
            _ = C_m1 * (-q 0) ^ (-(60 : ℝ) / 100) := by dsimp only [C_m1]; ring
      refine ⟨max C_m C_m1, le_max_of_le_left hCm_nn, fun r hr q hq => ?_⟩
      have hτ_pos : 0 < -q 0 := neg_pos.mpr hq.2.1
      rcases Nat.of_le_succ hr with hle | rfl
      · exact le_trans (hCm_bd r hle q hq)
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hτ_pos.le _))
      · exact le_trans (hm1_bd q hq)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hτ_pos.le _))
  -- Step 2: Obtain `O((-q 0) ^ (-60 / 100))` at rank `k + 1` and descend once (`β = 60 / 100`) to `O(1)`.
  obtain ⟨C_k1, hCk1_nn, hCk1_all⟩ := hsub_all (max 2 (k + 1)) (le_max_left _ _)
  have hk1_bd : ∀ q ∈ semiClosedCone4 A.a,
      curvUNorm4 g4 U (k + 1) q ≤ C_k1 * (-q 0) ^ (-(60 : ℝ) / 100) :=
    hCk1_all (k + 1) (le_max_right _ _)
  obtain ⟨M_slab_k, hMsk_nn, hslab_k, _⟩ := hslab_all k
  have hdesc_k := curvUNorm4_geodesic_descent_of_rpow
    dev hR hΛ W A htip_tend0 hoff_tip_lat k
    (β := (60 : ℝ) / 100) (by norm_num) hCk1_nn hMsk_nn hslab_k
    (fun q hq _ => by simpa only [neg_div] using hk1_bd q hq)
  let M_k : ℝ := Real.exp ((2 * (k : ℝ) + 8) / 8) *
    (M_slab_k + ((Λ * C_k1) / ((40 : ℝ) / 100)) * (A.a / 2) ^ ((40 : ℝ) / 100))
  have hMk_nn : 0 ≤ M_k := by
    dsimp only [M_k]
    exact mul_nonneg (Real.exp_pos _).le
      (add_nonneg hMsk_nn (mul_nonneg (div_nonneg (mul_nonneg hΛ_pos.le hCk1_nn) (by norm_num))
        (Real.rpow_nonneg (half_pos A.ha_pos).le _)))
  have hMk_cone : ∀ q ∈ semiClosedCone4 A.a, curvUNorm4 g4 U k q ≤ M_k := by
    intro q hq
    rcases le_or_gt (q 0) (-A.a / 2) with hle | hgt
    ·refine le_trans (hslab_k q hq hle) ?_
     dsimp only [M_k]
     have hexp1 : 1 ≤ Real.exp ((2 * (k : ℝ) + 8) / 8) := Real.one_le_exp (by positivity)
     have hextra : 0 ≤ ((Λ * C_k1) / ((40 : ℝ) / 100)) * (A.a / 2) ^ ((40 : ℝ) / 100) :=
       mul_nonneg (div_nonneg (mul_nonneg hΛ_pos.le hCk1_nn) (by norm_num))
         (Real.rpow_nonneg (half_pos A.ha_pos).le _)
     nlinarith [hMsk_nn, hexp1, hextra]
    · have hd := hdesc_k q hq hgt
      have h40 : 1 - (60 : ℝ) / 100 = (40 : ℝ) / 100 := by norm_num
      rw [h40] at hd
      have hpos_q : 0 ≤ (-q 0) ^ ((40 : ℝ) / 100) :=
        Real.rpow_nonneg (neg_pos.mpr hq.2.1).le _
      have hsub_le : (A.a / 2) ^ ((40 : ℝ) / 100) - (-q 0) ^ ((40 : ℝ) / 100) ≤
          (A.a / 2) ^ ((40 : ℝ) / 100) := by linarith only [hpos_q]
      have hcoef_nn : 0 ≤ (Λ * C_k1) / ((40 : ℝ) / 100) :=
        div_nonneg (mul_nonneg hΛ_pos.le hCk1_nn) (by norm_num)
      exact le_trans hd (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsub_le hcoef_nn))
        (Real.exp_pos _).le)
  refine ⟨M_k, hMk_nn, hMk_cone, ?_⟩
  intro p hp K
  have hq_semi : patchPos4 A.Z p ∈ semiClosedCone4 A.a := hsemi_bij.mapsTo hp
  have hp_D : p ∈ A.𝒟_open := hsemi_sub_D hp
  have hq_adm : patchPos4 A.Z p ∈ windowAdmOpen4 W.toShrinkingVacuumEndWindow4 :=
    hcone_sub ⟨by linarith [A.ha_le_R, hq_semi.1], hq_semi.2.1, hq_semi.2.2⟩
  have hfr_norm := (lorentzOrthonormalFrame_props hvac.lorentzian hq_adm
    (A.hZ_orth p hp_D)).2.2.2.2.2.2 (iteratedCovRiemannGen4 g4 k (patchPos4 A.Z p))
  have hU_eq : patchFrame4 A.Z p 0 = U (patchPos4 A.Z p) := by
    dsimp only [U, patchNormalVec4, patchNormalFrame4]
    rw [hleft_semi p hp]
  change genObserverNormSq4 g4 (patchPos4 A.Z p) (patchFrame4 A.Z p 0)
      (iteratedCovRiemannGen4 g4 k (patchPos4 A.Z p)) =
    ∑ K' : Fin ((k + 2) + 2) → Fin 4,
      (genFrameTransform4 (fun μ a => patchFrame4 A.Z p a μ)
        (iteratedCovRiemannGen4 g4 k (patchPos4 A.Z p)) K') ^ 2 at hfr_norm
  rw [hU_eq] at hfr_norm
  have hsingle :
      (genFrameTransform4 (fun μ a => patchFrame4 A.Z p a μ)
        (iteratedCovRiemannGen4 g4 k (patchPos4 A.Z p)) K) ^ 2 ≤ M_k ^ 2 := by
    have hs1 : (genFrameTransform4 (fun μ a => patchFrame4 A.Z p a μ)
        (iteratedCovRiemannGen4 g4 k (patchPos4 A.Z p)) K) ^ 2 ≤
        ∑ K' : Fin ((k + 2) + 2) → Fin 4,
          (genFrameTransform4 (fun μ a => patchFrame4 A.Z p a μ)
            (iteratedCovRiemannGen4 g4 k (patchPos4 A.Z p)) K') ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ K)
    rw [← hfr_norm] at hs1
    have hnorm_sq := ((curvU_regularity_and_flux_bounds dev hR hΛ W A htip_tend0 hoff_tip_lat
      k).2.2.2.1 (patchPos4 A.Z p) hq_semi).2.2.1
    change (curvUNorm4 g4 U k (patchPos4 A.Z p)) ^ 2 =
      genObserverNormSq4 g4 (patchPos4 A.Z p) (U (patchPos4 A.Z p))
        (iteratedCovRiemannGen4 g4 k (patchPos4 A.Z p)) at hnorm_sq
    rw [← hnorm_sq] at hs1
    exact le_trans hs1 (pow_le_pow_left₀ (genObserverNorm4_nonneg _ _ _ _)
      (hMk_cone (patchPos4 A.Z p) hq_semi) 2)
  exact abs_le_of_sq_le_sq hsingle hMk_nn


/-! ## Section 4B. All-Order Synchronous Metric Derivative Bounds and Continuous Jet Extension at the Tip -/

/-! ### 4B.1. Iterated Time/Spatial Partial Derivatives and Leibniz Split Operators on Open Domains -/

/-- Proper-time partial derivative `(∂_s f)(s, y) = deriv (fun τ => f (τ, y)) s` on `ℝ × Vec3`. -/
def pderivS (f : ℝ × Vec3 → ℝ) (p : ℝ × Vec3) : ℝ :=
  deriv (fun τ => f (τ, p.2)) p.1

/-- `i`-th spatial label partial derivative `(∂_{y^i} f)(s, y)` on `ℝ × Vec3`. -/
def pderivY3 (i : Fin 3) (f : ℝ × Vec3 → ℝ) (p : ℝ × Vec3) : ℝ :=
  fderiv ℝ (fun z => f (p.1, z)) p.2 (basisVec3 i)

lemma contDiffOn_pderivS_top {O : Set (ℝ × Vec3)} (hO : IsOpen O)
    {f : ℝ × Vec3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) :
    (∀ p ∈ O, HasDerivAt (fun τ => f (τ, p.2)) (pderivS f p) p.1) ∧
    (∀ p ∈ O, pderivS f p = fderiv ℝ f p ((1 : ℝ), (0 : Vec3))) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (pderivS f) O := by
  have hhd : ∀ p ∈ O, HasDerivAt (fun τ => f (τ, p.2))
      (fderiv ℝ f p ((1 : ℝ), (0 : Vec3))) p.1 := by
    intro p hp
    have hdiff : DifferentiableAt ℝ f p :=
      (hf.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
    exact hdiff.hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have heq : ∀ p ∈ O, pderivS f p = fderiv ℝ f p ((1 : ℝ), (0 : Vec3)) :=
    fun p hp => (hhd p hp).deriv
  refine ⟨fun p hp => by rw [heq p hp]; exact hhd p hp, heq,
    (contDiffOn_infty.mpr fun m => ?_).congr fun p hp => heq p hp⟩
  intro p hp
  have hf_at : ContDiffAt ℝ ((m + 1 : ℕ)) f p :=
    (hf.contDiffAt (hO.mem_nhds hp)).of_le (by simp)
  have hfd_at : ContDiffAt ℝ m (fderiv ℝ f) p :=
    hf_at.fderiv_right (m := (m : ℕ)) (by norm_num)
  let ev_s : ((ℝ × Vec3) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec3))
  exact (ev_s.contDiff.contDiffAt.comp p hfd_at).contDiffWithinAt

lemma contDiffOn_pderivY3_top {O : Set (ℝ × Vec3)} (hO : IsOpen O)
    {f : ℝ × Vec3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) (i : Fin 3) :
    (∀ p ∈ O, HasDerivAt (fun t : ℝ => f (p.1, p.2 + t • basisVec3 i)) (pderivY3 i f p) 0) ∧
    (∀ p ∈ O, pderivY3 i f p = fderiv ℝ f p ((0 : ℝ), basisVec3 i)) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (pderivY3 i f) O := by
  obtain ⟨heq, hcd⟩ := contDiffOn_spatial_fderiv3_top hO hf (basisVec3 i)
  refine ⟨?_, heq, hcd⟩
  intro p hp
  have hdiff : DifferentiableAt ℝ f (p.1, p.2) :=
    (hf.contDiffAt (hO.mem_nhds (by simpa using hp))).differentiableAt (by simp)
  have hfd : HasFDerivAt (fun z : Vec3 => f (p.1, z))
      ((fderiv ℝ f (p.1, p.2)).comp (ContinuousLinearMap.inr ℝ ℝ Vec3)) p.2 :=
    show HasFDerivAt (f ∘ Prod.mk p.1) _ p.2 from
      HasFDerivAt.comp p.2 hdiff.hasFDerivAt (hasFDerivAt_prodMk_right p.1 p.2)
  have hline := hasDerivAt_line_of_hasFDerivAt (v := basisVec3 i) hfd
  simpa only [Prod.mk.eta, pderivY3, heq p hp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply] using hline

lemma pderivS_congr_open {O : Set (ℝ × Vec3)} (hO : IsOpen O)
    {f g : ℝ × Vec3 → ℝ} (hfg : ∀ p ∈ O, f p = g p) :
    ∀ p ∈ O, pderivS f p = pderivS g p := by
  intro p hp
  have hmem : (fun τ : ℝ => (τ, p.2)) ⁻¹' O ∈ nhds p.1 :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hO.mem_nhds hp)
  have hev : (fun τ : ℝ => f (τ, p.2)) =ᶠ[nhds p.1] (fun τ : ℝ => g (τ, p.2)) := by
    filter_upwards [hmem] with τ hτ
    exact hfg (τ, p.2) hτ
  exact hev.deriv_eq

lemma pderivY3_congr_open {O : Set (ℝ × Vec3)} (hO : IsOpen O) (i : Fin 3)
    {f g : ℝ × Vec3 → ℝ} (hfg : ∀ p ∈ O, f p = g p) :
    ∀ p ∈ O, pderivY3 i f p = pderivY3 i g p := by
  intro p hp
  have hmem : (fun z : Vec3 => (p.1, z)) ⁻¹' O ∈ nhds p.2 :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hO.mem_nhds hp)
  have hev : (fun z : Vec3 => f (p.1, z)) =ᶠ[nhds p.2] (fun z : Vec3 => g (p.1, z)) := by
    filter_upwards [hmem] with z hz
    exact hfg (p.1, z) hz
  dsimp only [pderivY3]
  rw [hev.fderiv_eq]

lemma pderivS_pderivY3_comm {O : Set (ℝ × Vec3)} (hO : IsOpen O)
    {f : ℝ × Vec3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) (i : Fin 3) :
    (∀ p ∈ O, HasDerivAt (fun τ => pderivY3 i f (τ, p.2)) (pderivY3 i (pderivS f) p) p.1) ∧
    (∀ p ∈ O, pderivS (pderivY3 i f) p = pderivY3 i (pderivS f) p) := by
  have hhd : ∀ p ∈ O, HasDerivAt (fun τ => pderivY3 i f (τ, p.2))
      (pderivY3 i (pderivS f) p) p.1 := by
    intro p hp
    exact mixed_deriv_s_y3 hO (hf.of_le (by simp)) (v := basisVec3 i)
      (show (p.1, p.2) ∈ O by simpa using hp)
  exact ⟨hhd, fun p hp => (hhd p hp).deriv⟩

/-- Iterated spatial partial derivative applying the list `α = [i₁, ..., i_n]` in left-to-right
order: `iterSpatialDeriv3 (i :: α) f = iterSpatialDeriv3 α (pderivY3 i f)`. -/
def iterSpatialDeriv3 : List (Fin 3) → (ℝ × Vec3 → ℝ) → (ℝ × Vec3 → ℝ)
  | [], f => f
  | i :: α, f => iterSpatialDeriv3 α (pderivY3 i f)

/-- Iterated proper-time partial derivative `∂_s^m f`. -/
def iterTimeDeriv : ℕ → (ℝ × Vec3 → ℝ) → (ℝ × Vec3 → ℝ)
  | 0, f => f
  | m + 1, f => iterTimeDeriv m (pderivS f)

lemma iterSpatialDeriv3_append_singleton (α : List (Fin 3)) (k : Fin 3) (f : ℝ × Vec3 → ℝ) :
    iterSpatialDeriv3 (α ++ [k]) f = pderivY3 k (iterSpatialDeriv3 α f) := by
  induction α generalizing f with
  | nil => rfl
  | cons i α ih => exact ih (pderivY3 i f)

lemma iterTimeDeriv_succ_right (m : ℕ) (f : ℝ × Vec3 → ℝ) :
    iterTimeDeriv (m + 1) f = pderivS (iterTimeDeriv m f) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => exact ih (pderivS f)

lemma contDiffOn_iterSpatialDeriv3_top {O : Set (ℝ × Vec3)} (hO : IsOpen O)
    (α : List (Fin 3)) {f : ℝ × Vec3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) :
    ContDiffOn ℝ (⊤ : ℕ∞) (iterSpatialDeriv3 α f) O := by
  induction α generalizing f with
  | nil => exact hf
  | cons i α ih => exact ih (contDiffOn_pderivY3_top hO hf i).2.2

lemma contDiffOn_iterTimeDeriv_top {O : Set (ℝ × Vec3)} (hO : IsOpen O)
    (m : ℕ) {f : ℝ × Vec3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) :
    ContDiffOn ℝ (⊤ : ℕ∞) (iterTimeDeriv m f) O := by
  induction m generalizing f with
  | zero => exact hf
  | succ m ih => exact ih (contDiffOn_pderivS_top hO hf).2.2

lemma iterSpatialDeriv3_congr_open {O : Set (ℝ × Vec3)} (hO : IsOpen O)
    (α : List (Fin 3)) {f g : ℝ × Vec3 → ℝ} (hfg : ∀ p ∈ O, f p = g p) :
    ∀ p ∈ O, iterSpatialDeriv3 α f p = iterSpatialDeriv3 α g p := by
  induction α generalizing f g with
  | nil => exact hfg
  | cons i α ih => exact ih (pderivY3_congr_open hO i hfg)

lemma iterTimeDeriv_congr_open {O : Set (ℝ × Vec3)} (hO : IsOpen O)
    (m : ℕ) {f g : ℝ × Vec3 → ℝ} (hfg : ∀ p ∈ O, f p = g p) :
    ∀ p ∈ O, iterTimeDeriv m f p = iterTimeDeriv m g p := by
  induction m generalizing f g with
  | zero => exact hfg
  | succ m ih => exact ih (pderivS_congr_open hO hfg)

lemma pderivY3_add_open {O : Set (ℝ × Vec3)} (hO : IsOpen O) (i : Fin 3)
    {f g : ℝ × Vec3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g O) :
    ∀ p ∈ O, pderivY3 i (fun q => f q + g q) p = pderivY3 i f p + pderivY3 i g p := by
  intro p hp
  have hdf := (contDiffOn_pderivY3_top hO hf i).1 p hp
  have hdg := (contDiffOn_pderivY3_top hO hg i).1 p hp
  have hsum := (contDiffOn_pderivY3_top hO (hf.add hg) i).1 p hp
  exact hsum.unique (hdf.add hdg)

lemma pderivY3_const_mul_open {O : Set (ℝ × Vec3)} (hO : IsOpen O) (i : Fin 3) (c : ℝ)
    {f : ℝ × Vec3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) :
    ∀ p ∈ O, pderivY3 i (fun q => c * f q) p = c * pderivY3 i f p := by
  intro p hp
  have hdf := (contDiffOn_pderivY3_top hO hf i).1 p hp
  have hcm := (contDiffOn_pderivY3_top hO ((contDiffOn_const (c := c)).mul hf) i).1 p hp
  exact hcm.unique (hdf.const_mul c)

lemma pderivY3_mul_open {O : Set (ℝ × Vec3)} (hO : IsOpen O) (i : Fin 3)
    {f g : ℝ × Vec3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g O) :
    ∀ p ∈ O, pderivY3 i (fun q => f q * g q) p =
      f p * pderivY3 i g p + pderivY3 i f p * g p := by
  intro p hp
  have hdf := (contDiffOn_pderivY3_top hO hf i).1 p hp
  have hdg := (contDiffOn_pderivY3_top hO hg i).1 p hp
  have hmul := (contDiffOn_pderivY3_top hO (hf.mul hg) i).1 p hp
  have h1 := hdf.mul hdg
  simp only [zero_smul, add_zero] at h1
  rw [add_comm]
  exact hmul.unique h1

lemma iterSpatialDeriv3_add_open {O : Set (ℝ × Vec3)} (hO : IsOpen O)
    (α : List (Fin 3)) {f g : ℝ × Vec3 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g O) :
    ∀ p ∈ O, iterSpatialDeriv3 α (fun q => f q + g q) p =
      iterSpatialDeriv3 α f p + iterSpatialDeriv3 α g p := by
  induction α generalizing f g with
  | nil => intro _ _; rfl
  | cons i α ih =>
      intro p hp
      rw [iterSpatialDeriv3,
        iterSpatialDeriv3_congr_open hO α (pderivY3_add_open hO i hf hg) p hp]
      exact ih (contDiffOn_pderivY3_top hO hf i).2.2
        (contDiffOn_pderivY3_top hO hg i).2.2 p hp

lemma iterSpatialDeriv3_const_mul_open {O : Set (ℝ × Vec3)} (hO : IsOpen O)
    (α : List (Fin 3)) (c : ℝ) {f : ℝ × Vec3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) :
    ∀ p ∈ O, iterSpatialDeriv3 α (fun q => c * f q) p = c * iterSpatialDeriv3 α f p := by
  induction α generalizing f with
  | nil => intro _ _; rfl
  | cons i α ih =>
      intro p hp
      rw [iterSpatialDeriv3,
        iterSpatialDeriv3_congr_open hO α (pderivY3_const_mul_open hO i c hf) p hp]
      exact ih (contDiffOn_pderivY3_top hO hf i).2.2 p hp

lemma iterSpatialDeriv3_finset_sum_open {ι : Type*} (s : Finset ι)
    {O : Set (ℝ × Vec3)} (hO : IsOpen O) (α : List (Fin 3))
    {F : ι → ℝ × Vec3 → ℝ} (hF : ∀ x ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (F x) O) :
    ∀ p ∈ O, iterSpatialDeriv3 α (fun q => ∑ x ∈ s, F x q) p =
      ∑ x ∈ s, iterSpatialDeriv3 α (F x) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro p _
      simp only [Finset.sum_empty]
      have hzero : ∀ β : List (Fin 3), ∀ q : ℝ × Vec3,
          iterSpatialDeriv3 β (fun _ => (0 : ℝ)) q = 0 := by
        intro β
        induction β with
        | nil => intro _; rfl
        | cons j β ihβ =>
            intro q
            have hp0 : pderivY3 j (fun _ => (0 : ℝ)) = fun _ => (0 : ℝ) := by
              ext r; simp [pderivY3]
            rw [iterSpatialDeriv3, hp0]
            exact ihβ q
      exact hzero α p
  | @insert a s ha ih =>
      intro p hp
      have ha_cd : ContDiffOn ℝ (⊤ : ℕ∞) (F a) O := hF a (Finset.mem_insert_self a s)
      have hs_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => ∑ x ∈ s, F x q) O :=
        ContDiffOn.sum fun x hx => hF x (Finset.mem_insert_of_mem hx)
      have hins : ∀ q ∈ O, (∑ x ∈ insert a s, F x q) = F a q + ∑ x ∈ s, F x q :=
        fun q _ => Finset.sum_insert ha
      rw [iterSpatialDeriv3_congr_open hO α hins p hp,
        iterSpatialDeriv3_add_open hO α ha_cd hs_cd p hp,
        ih (fun x hx => hF x (Finset.mem_insert_of_mem hx)) p hp,
        Finset.sum_insert ha]

lemma pderivS_iterSpatialDeriv3_comm {O : Set (ℝ × Vec3)} (hO : IsOpen O)
    (α : List (Fin 3)) {f : ℝ × Vec3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) :
    (∀ p ∈ O, HasDerivAt (fun τ => iterSpatialDeriv3 α f (τ, p.2))
      (iterSpatialDeriv3 α (pderivS f) p) p.1) ∧
    (∀ p ∈ O, pderivS (iterSpatialDeriv3 α f) p = iterSpatialDeriv3 α (pderivS f) p) := by
  have heq : ∀ p ∈ O, pderivS (iterSpatialDeriv3 α f) p = iterSpatialDeriv3 α (pderivS f) p := by
    induction α generalizing f with
    | nil => intro _ _; rfl
    | cons i α ih =>
        intro p hp
        have h1 := ih (contDiffOn_pderivY3_top hO hf i).2.2 p hp
        have h2 := iterSpatialDeriv3_congr_open hO α
          (pderivS_pderivY3_comm hO hf i).2 p hp
        exact h1.trans h2
  refine ⟨fun p hp => ?_, heq⟩
  rw [← heq p hp]
  exact (contDiffOn_pderivS_top hO (contDiffOn_iterSpatialDeriv3_top hO α hf)).1 p hp

lemma iterTimeDeriv_iterSpatialDeriv3_comm {O : Set (ℝ × Vec3)} (hO : IsOpen O)
    (m : ℕ) (α : List (Fin 3)) {f : ℝ × Vec3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) :
    ∀ p ∈ O, iterTimeDeriv m (iterSpatialDeriv3 α f) p =
      iterSpatialDeriv3 α (iterTimeDeriv m f) p := by
  induction m generalizing f with
  | zero => intro _ _; rfl
  | succ m ih =>
      intro p hp
      rw [iterTimeDeriv,
        iterTimeDeriv_congr_open hO m (pderivS_iterSpatialDeriv3_comm hO α hf).2 p hp]
      exact ih (contDiffOn_pderivS_top hO hf).2.2 p hp

/-- Non-leading Leibniz multi-index splits of `α`, separating `([], α)` so every `(β, γ)` in
`restSplits α` satisfies `β.length ≤ α.length` and `γ.length < α.length`. -/
def restSplits : List (Fin 3) → List (List (Fin 3) × List (Fin 3))
  | [] => []
  | i :: α => ([i], α) :: (restSplits α).flatMap fun x => [(x.1, i :: x.2), (i :: x.1, x.2)]

/-- Full Leibniz multi-index splits `([], α) :: restSplits α`. -/
def allSplits (α : List (Fin 3)) : List (List (Fin 3) × List (Fin 3)) :=
  ([], α) :: restSplits α

lemma restSplits_lengths (α : List (Fin 3)) :
    ∀ x ∈ restSplits α, x.1.length ≤ α.length ∧ x.2.length < α.length := by
  induction α with
  | nil => intro x hx; cases hx
  | cons i α ih =>
      intro x hx
      simp only [restSplits, List.mem_cons, List.mem_flatMap] at hx
      rcases hx with rfl | ⟨y, hy, hmem⟩
      · simp
      · obtain ⟨h1, h2⟩ := ih y hy
        simp only [List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · simp only [List.length_cons]; omega
        · simp only [List.length_cons]; omega

lemma allSplits_lengths (α : List (Fin 3)) :
    ∀ x ∈ allSplits α, x.1.length ≤ α.length ∧ x.2.length ≤ α.length := by
  intro x hx
  simp only [allSplits, List.mem_cons] at hx
  rcases hx with rfl | hrest
  · simp
  · obtain ⟨h1, h2⟩ := restSplits_lengths α x hrest
    exact ⟨h1, h2.le⟩

lemma iterSpatialDeriv3_mul_restSplits_open {O : Set (ℝ × Vec3)} (hO : IsOpen O)
    (α : List (Fin 3)) {f g : ℝ × Vec3 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g O) :
    ∀ p ∈ O, iterSpatialDeriv3 α (fun q => f q * g q) p =
      f p * iterSpatialDeriv3 α g p +
        ((restSplits α).map fun x =>
          iterSpatialDeriv3 x.1 f p * iterSpatialDeriv3 x.2 g p).sum := by
  induction α generalizing f g with
  | nil => intro p _; simp [iterSpatialDeriv3, restSplits]
  | cons i α ih =>
      intro p hp
      have hdf : ContDiffOn ℝ (⊤ : ℕ∞) (pderivY3 i f) O :=
        (contDiffOn_pderivY3_top hO hf i).2.2
      have hdg : ContDiffOn ℝ (⊤ : ℕ∞) (pderivY3 i g) O :=
        (contDiffOn_pderivY3_top hO hg i).2.2
      rw [iterSpatialDeriv3,
        iterSpatialDeriv3_congr_open hO α (pderivY3_mul_open hO i hf hg) p hp,
        iterSpatialDeriv3_add_open hO α (hf.mul hdg) (hdf.mul hg) p hp,
        ih hf hdg p hp, ih hdf hg p hp]
      have hflat : ∀ L : List (List (Fin 3) × List (Fin 3)),
          ((L.flatMap fun x => [(x.1, i :: x.2), (i :: x.1, x.2)]).map fun z =>
              iterSpatialDeriv3 z.1 f p * iterSpatialDeriv3 z.2 g p).sum =
            (L.map fun x => iterSpatialDeriv3 x.1 f p *
              iterSpatialDeriv3 x.2 (pderivY3 i g) p).sum +
            (L.map fun x => iterSpatialDeriv3 x.1 (pderivY3 i f) p *
              iterSpatialDeriv3 x.2 g p).sum := by
        intro L
        induction L with
        | nil => simp
        | cons x L ihL =>
            simp only [List.flatMap_cons, List.map_append, List.sum_append,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
            rw [ihL]
            dsimp only [iterSpatialDeriv3]
            ring
      simp only [restSplits, List.map_cons, List.sum_cons, iterSpatialDeriv3]
      rw [hflat (restSplits α)]
      ring

lemma iterSpatialDeriv3_mul_allSplits_open {O : Set (ℝ × Vec3)} (hO : IsOpen O)
    (α : List (Fin 3)) {f g : ℝ × Vec3 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g O) :
    ∀ p ∈ O, iterSpatialDeriv3 α (fun q => f q * g q) p =
      ((allSplits α).map fun x =>
        iterSpatialDeriv3 x.1 f p * iterSpatialDeriv3 x.2 g p).sum := by
  intro p hp
  rw [iterSpatialDeriv3_mul_restSplits_open hO α hf hg p hp]
  simp [allSplits, iterSpatialDeriv3]

/-- 1D proper-time Leibniz splits of order `m`. -/
def timeSplits : ℕ → List (ℕ × ℕ)
  | 0 => [(0, 0)]
  | m + 1 => (timeSplits m).flatMap fun x => [(x.1, x.2 + 1), (x.1 + 1, x.2)]

lemma timeSplits_sum_eq (m : ℕ) :
    ∀ x ∈ timeSplits m, x.1 + x.2 = m := by
  induction m with
  | zero =>
      intro x hx
      simp only [timeSplits, List.mem_singleton] at hx
      subst hx; rfl
  | succ m ih =>
      intro x hx
      simp only [timeSplits, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with ⟨y, hy, rfl | rfl⟩
      · have h := ih y hy; omega
      · have h := ih y hy; omega

lemma pderivS_add_open {O : Set (ℝ × Vec3)} (hO : IsOpen O)
    {f g : ℝ × Vec3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g O) :
    ∀ p ∈ O, pderivS (fun q => f q + g q) p = pderivS f p + pderivS g p := by
  intro p hp
  have hdf := (contDiffOn_pderivS_top hO hf).1 p hp
  have hdg := (contDiffOn_pderivS_top hO hg).1 p hp
  have hsum := (contDiffOn_pderivS_top hO (hf.add hg)).1 p hp
  exact hsum.unique (hdf.add hdg)

lemma pderivS_const_mul_open {O : Set (ℝ × Vec3)} (hO : IsOpen O) (c : ℝ)
    {f : ℝ × Vec3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) :
    ∀ p ∈ O, pderivS (fun q => c * f q) p = c * pderivS f p := by
  intro p hp
  have hdf := (contDiffOn_pderivS_top hO hf).1 p hp
  have hcm := (contDiffOn_pderivS_top hO ((contDiffOn_const (c := c)).mul hf)).1 p hp
  exact hcm.unique (hdf.const_mul c)

lemma pderivS_mul_open {O : Set (ℝ × Vec3)} (hO : IsOpen O)
    {f g : ℝ × Vec3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g O) :
    ∀ p ∈ O, pderivS (fun q => f q * g q) p = f p * pderivS g p + pderivS f p * g p := by
  intro p hp
  have hdf := (contDiffOn_pderivS_top hO hf).1 p hp
  have hdg := (contDiffOn_pderivS_top hO hg).1 p hp
  have hmul := (contDiffOn_pderivS_top hO (hf.mul hg)).1 p hp
  rw [add_comm]
  exact hmul.unique (hdf.mul hdg)

lemma iterTimeDeriv_add_open {O : Set (ℝ × Vec3)} (hO : IsOpen O)
    (m : ℕ) {f g : ℝ × Vec3 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g O) :
    ∀ p ∈ O, iterTimeDeriv m (fun q => f q + g q) p =
      iterTimeDeriv m f p + iterTimeDeriv m g p := by
  induction m generalizing f g with
  | zero => intro _ _; rfl
  | succ m ih =>
      intro p hp
      rw [iterTimeDeriv,
        iterTimeDeriv_congr_open hO m (pderivS_add_open hO hf hg) p hp]
      exact ih (contDiffOn_pderivS_top hO hf).2.2
        (contDiffOn_pderivS_top hO hg).2.2 p hp

lemma iterTimeDeriv_finset_sum_open {ι : Type*} (s : Finset ι)
    {O : Set (ℝ × Vec3)} (hO : IsOpen O) (m : ℕ)
    {F : ι → ℝ × Vec3 → ℝ} (hF : ∀ x ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (F x) O) :
    ∀ p ∈ O, iterTimeDeriv m (fun q => ∑ x ∈ s, F x q) p =
      ∑ x ∈ s, iterTimeDeriv m (F x) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro p _
      simp only [Finset.sum_empty]
      have hzero : ∀ k : ℕ, ∀ q : ℝ × Vec3,
          iterTimeDeriv k (fun _ => (0 : ℝ)) q = 0 := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ihk =>
            intro q
            have hp0 : pderivS (fun _ => (0 : ℝ)) = fun _ => (0 : ℝ) := by
              ext r; simp [pderivS]
            rw [iterTimeDeriv, hp0]
            exact ihk q
      exact hzero m p
  | @insert a s ha ih =>
      intro p hp
      have ha_cd : ContDiffOn ℝ (⊤ : ℕ∞) (F a) O := hF a (Finset.mem_insert_self a s)
      have hs_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => ∑ x ∈ s, F x q) O :=
        ContDiffOn.sum fun x hx => hF x (Finset.mem_insert_of_mem hx)
      have hins : ∀ q ∈ O, (∑ x ∈ insert a s, F x q) = F a q + ∑ x ∈ s, F x q :=
        fun q _ => Finset.sum_insert ha
      rw [iterTimeDeriv_congr_open hO m hins p hp,
        iterTimeDeriv_add_open hO m ha_cd hs_cd p hp,
        ih (fun x hx => hF x (Finset.mem_insert_of_mem hx)) p hp,
        Finset.sum_insert ha]

lemma iterTimeDeriv_mul_timeSplits_open {O : Set (ℝ × Vec3)} (hO : IsOpen O)
    (m : ℕ) {f g : ℝ × Vec3 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g O) :
    ∀ p ∈ O, iterTimeDeriv m (fun q => f q * g q) p =
      ((timeSplits m).map fun x =>
        iterTimeDeriv x.1 f p * iterTimeDeriv x.2 g p).sum := by
  induction m generalizing f g with
  | zero => intro p _; simp [iterTimeDeriv, timeSplits]
  | succ m ih =>
      intro p hp
      have hdf : ContDiffOn ℝ (⊤ : ℕ∞) (pderivS f) O := (contDiffOn_pderivS_top hO hf).2.2
      have hdg : ContDiffOn ℝ (⊤ : ℕ∞) (pderivS g) O := (contDiffOn_pderivS_top hO hg).2.2
      rw [iterTimeDeriv,
        iterTimeDeriv_congr_open hO m (pderivS_mul_open hO hf hg) p hp,
        iterTimeDeriv_add_open hO m (hf.mul hdg) (hdf.mul hg) p hp,
        ih hf hdg p hp, ih hdf hg p hp]
      have hflat : ∀ L : List (ℕ × ℕ),
          ((L.flatMap fun x => [(x.1, x.2 + 1), (x.1 + 1, x.2)]).map fun z =>
              iterTimeDeriv z.1 f p * iterTimeDeriv z.2 g p).sum =
            (L.map fun x => iterTimeDeriv x.1 f p * iterTimeDeriv x.2 (pderivS g) p).sum +
            (L.map fun x => iterTimeDeriv x.1 (pderivS f) p * iterTimeDeriv x.2 g p).sum := by
        intro L
        induction L with
        | nil => simp
        | cons x L ihL =>
            simp only [List.flatMap_cons, List.map_append, List.sum_append,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
            rw [ihL]
            dsimp only [iterTimeDeriv]
            ring
      simp only [timeSplits]
      rw [hflat (timeSplits m)]

/-! ### 4B.2. Parallel-Frame Spatial Connection `patchFrameConn3` and Closed First-Order `(J, K, ω, F)` System -/

/-- Covariant spatial label derivative `(D_{y^i} e_a)^ρ` of the `a`-th parallel-transported frame
vector along `V_i = ∂_{y^i} E`. -/
def patchCovDerivFrame4 (g4 : Sym2Field4) (Z : ℝ × Vec3 → State20)
    (p : ℝ × Vec3) (i : Fin 3) (a : Fin 4) : Fin 4 → ℝ :=
  fun ρ =>
    pderivY3 i (fun q => patchFrame4 Z q a ρ) p +
      ∑ α : Fin 4, ∑ σ : Fin 4,
        christoffel4 g4 (patchPos4 Z p) ρ α σ *
          patchVarVec4 Z p i α * patchFrame4 Z p a σ

/-- Parallel-frame spatial connection coefficient
`ω_{i, a}^b(s, y) = η_{b b} g4(e_b, D_{y^i} e_a)` on `ℝ × Vec3`. -/
def patchFrameConn3 (g4 : Sym2Field4) (Z : ℝ × Vec3 → State20)
    (i : Fin 3) (a b : Fin 4) (p : ℝ × Vec3) : ℝ :=
  minkowskiMetric4 (patchPos4 Z p) b b *
    dotProduct (patchFrame4 Z p b)
      ((g4 (patchPos4 Z p)).mulVec (patchCovDerivFrame4 g4 Z p i a))

/-- Parallel-frame curvature component `F_{k, K}(s, y) = (∇^k Rm)(e_{K_0}, ..., e_{K_{k+3}})` at
`E(s, y)`. -/
def patchCurvFrameScalar4 (g4 : Sym2Field4) (Z : ℝ × Vec3 → State20)
    (k : ℕ) (K : Fin ((k + 2) + 2) → Fin 4) (p : ℝ × Vec3) : ℝ :=
  genFrameTransform4 (fun μ a => patchFrame4 Z p a μ)
    (iteratedCovRiemannGen4 g4 k (patchPos4 Z p)) K

lemma update_fin_cons_zero4 {r : ℕ} (a b : Fin 4) (J : Fin r → Fin 4) :
    Function.update (Fin.cons a J : Fin (r + 1) → Fin 4) 0 b =
      (Fin.cons b J : Fin (r + 1) → Fin 4) := by
  ext k
  refine Fin.cases ?_ ?_ k
  · simp
  · intro m; simp [Fin.succ_ne_zero]

lemma update_fin_cons_succ4 {r : ℕ} (a b : Fin 4) (J : Fin r → Fin 4) (m : Fin r) :
    Function.update (Fin.cons a J : Fin (r + 1) → Fin 4) m.succ b =
      (Fin.cons a (Function.update J m b) : Fin (r + 1) → Fin 4) := by
  ext k
  refine Fin.cases ?_ ?_ k
  · simp [(Fin.succ_ne_zero m).symm]
  · intro n
    by_cases h : n = m
    · subst h; simp
    · have hs : n.succ ≠ m.succ := fun h' => h (Fin.succ_injective _ h')
      simp [h, hs]

lemma genFrameTransform4_sub (Em : Fin 4 → Fin 4 → ℝ) {r : ℕ}
    (A B : GenTensorVal4 r) (K : Fin r → Fin 4) :
    genFrameTransform4 Em (fun I => A I - B I) K =
      genFrameTransform4 Em A K - genFrameTransform4 Em B K := by
  rw [genFrameTransform4_eq_sum_prod, genFrameTransform4_eq_sum_prod,
    genFrameTransform4_eq_sum_prod, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun I _ => by ring

/-- **Unified Parallel/General-Frame Differentiation Formula Along Any Spacetime Curve**:
Along any curve `t ↦ γ t ∈ U_dom` (`U_dom` open) with `HasDerivAt γ (∑ λ, X λ • basisE4 λ) t₀`
and frame `E_fr : ℝ → Fin 4 → Fin 4 → ℝ` (`E_fr t μ a` = `μ`-th coordinate of `e_a(t)`) satisfying
`d/dt (E_fr t μ a)|_{t₀} = (∑ b, Ω a b * E_fr t₀ μ b) - ∑ λ, ∑ ν, Γ^μ_{λ ν}(γ t₀) * X λ * E_fr t₀ ν a`,
every `C¹` covariant `(0, r)` tensor field `T : GenTensorField4 r` satisfies
`d/dt (genFrameTransform4 (E_fr t) (T (γ t)) K)|_{t₀} =
   (∑ λ, X λ * genFrameTransform4 (E_fr t₀) (fun J => covDerivGen4 g4 T (γ t₀) (Fin.cons λ J)) K) +
   (∑ m : Fin r, ∑ b : Fin 4,
     Ω (K m) b * genFrameTransform4 (E_fr t₀) (T (γ t₀)) (Function.update K m b))`. -/
lemma hasDerivAt_genFrameTransform4_along_curve
    {g4 : Sym2Field4} {U_dom : Set SpacetimePt4} (hU_dom : IsOpen U_dom)
    {γ : ℝ → SpacetimePt4} {t₀ : ℝ} (hγ0 : γ t₀ ∈ U_dom)
    {X : Fin 4 → ℝ} (hγ_d : HasDerivAt γ (∑ lam : Fin 4, (X lam) • basisE4 lam) t₀)
    {E_fr : ℝ → Fin 4 → Fin 4 → ℝ} {Ω : Fin 4 → Fin 4 → ℝ}
    (hE_d : ∀ μ a : Fin 4,
      HasDerivAt (fun t => E_fr t μ a)
        ((∑ b : Fin 4, Ω a b * E_fr t₀ μ b) -
          ∑ lam : Fin 4, ∑ ν : Fin 4,
            christoffel4 g4 (γ t₀) μ lam ν * X lam * E_fr t₀ ν a) t₀) :
    ∀ {r : ℕ} {T : GenTensorField4 r}
      (_hT_cd : ∀ I : Fin r → Fin 4, ContDiffOn ℝ 1 (fun q => T q I) U_dom)
      (K : Fin r → Fin 4),
      HasDerivAt (fun t => genFrameTransform4 (E_fr t) (T (γ t)) K)
        ((∑ lam : Fin 4, X lam *
            genFrameTransform4 (E_fr t₀)
              (fun J => covDerivGen4 g4 T (γ t₀) (Fin.cons lam J)) K) +
         (∑ m : Fin r, ∑ b : Fin 4,
            Ω (K m) b *
              genFrameTransform4 (E_fr t₀) (T (γ t₀)) (Function.update K m b))) t₀
  | 0, T, hT_cd, K => by
      have hK_eq : K = Fin.elim0 := Subsingleton.elim _ _
      subst hK_eq
      have hdiff : DifferentiableAt ℝ (fun q => T q Fin.elim0) (γ t₀) :=
        ((hT_cd Fin.elim0).contDiffAt (hU_dom.mem_nhds hγ0)).differentiableAt one_ne_zero
      have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt t₀ hγ_d
      have hval : fderiv ℝ (fun q => T q Fin.elim0) (γ t₀)
            (∑ lam : Fin 4, (X lam) • basisE4 lam) =
          ∑ lam : Fin 4, X lam * pderivE4 lam (fun q => T q Fin.elim0) (γ t₀) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun lam _ => by rw [map_smul, smul_eq_mul]; rfl
      rw [hval] at hcomp
      refine (show HasDerivAt (fun t => T (γ t) Fin.elim0) _ t₀ from hcomp).congr_deriv ?_
      simp only [genFrameTransform4, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [covDerivGen4_cons]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  | r + 1, T, hT_cd, K => by
      have hK_cons : Fin.cons (K 0) (Fin.tail K) = K := Fin.cons_self_tail K
      rw [← hK_cons]
      let a := K 0
      let J := Fin.tail K
      have hfn_eq : (fun t => genFrameTransform4 (E_fr t) (T (γ t)) (Fin.cons a J)) =
          fun t => ∑ α : Fin 4, E_fr t α a *
            genFrameTransform4 (E_fr t) (fun J' => T (γ t) (Fin.cons α J')) J := by
        ext t; exact genFrameTransform4_cons (E_fr t) (T (γ t)) a J
      rw [hfn_eq]
      have hsub_d : ∀ α : Fin 4,
          HasDerivAt (fun t => genFrameTransform4 (E_fr t) (fun J' => T (γ t) (Fin.cons α J')) J)
            ((∑ lam : Fin 4, X lam *
                genFrameTransform4 (E_fr t₀)
                  (fun J' => covDerivGen4 g4 (fun q J'' => T q (Fin.cons α J'')) (γ t₀)
                    (Fin.cons lam J')) J) +
             (∑ m : Fin r, ∑ b : Fin 4,
                Ω (J m) b *
                  genFrameTransform4 (E_fr t₀) (fun J' => T (γ t₀) (Fin.cons α J'))
                    (Function.update J m b))) t₀ :=
        fun α => hasDerivAt_genFrameTransform4_along_curve hU_dom hγ0 hγ_d hE_d
          (fun J' => hT_cd (Fin.cons α J')) J
      have hsum_d := HasDerivAt.fun_sum (u := Finset.univ) fun α _ =>
        (hE_d α a).mul (hsub_d α)
      refine hsum_d.congr_deriv ?_
      let Em := E_fr t₀
      let q := γ t₀
      let G_α : Fin 4 → ℝ := fun α =>
        genFrameTransform4 Em (fun J' => T q (Fin.cons α J')) J
      -- Split into `(dE * G_α)` and `(E * dG_α)`.
      have hsplit1 :
          (∑ α : Fin 4,
            (((∑ b : Fin 4, Ω a b * Em α b) -
              ∑ lam : Fin 4, ∑ ν : Fin 4, christoffel4 g4 q α lam ν * X lam * Em ν a) * G_α α +
             Em α a *
              ((∑ lam : Fin 4, X lam *
                  genFrameTransform4 Em
                    (fun J' => covDerivGen4 g4 (fun x J'' => T x (Fin.cons α J'')) q
                      (Fin.cons lam J')) J) +
               (∑ m : Fin r, ∑ b : Fin 4,
                  Ω (J m) b *
                    genFrameTransform4 Em (fun J' => T q (Fin.cons α J'))
                      (Function.update J m b))))) =
          ((∑ α : Fin 4, ∑ lam : Fin 4, Em α a * (X lam *
              genFrameTransform4 Em
                (fun J' => covDerivGen4 g4 (fun x J'' => T x (Fin.cons α J'')) q
                  (Fin.cons lam J')) J)) -
           (∑ α : Fin 4, ∑ lam : Fin 4, ∑ ν : Fin 4,
              christoffel4 g4 q α lam ν * X lam * Em ν a * G_α α)) +
          ((∑ α : Fin 4, ∑ b : Fin 4, Ω a b * Em α b * G_α α) +
           (∑ α : Fin 4, ∑ m : Fin r, ∑ b : Fin 4,
              Em α a * (Ω (J m) b *
                genFrameTransform4 Em (fun J' => T q (Fin.cons α J'))
                  (Function.update J m b)))) := by
        have hpt : ∀ α : Fin 4,
            (((∑ b : Fin 4, Ω a b * Em α b) -
              ∑ lam : Fin 4, ∑ ν : Fin 4, christoffel4 g4 q α lam ν * X lam * Em ν a) * G_α α +
             Em α a *
              ((∑ lam : Fin 4, X lam *
                  genFrameTransform4 Em
                    (fun J' => covDerivGen4 g4 (fun x J'' => T x (Fin.cons α J'')) q
                      (Fin.cons lam J')) J) +
               (∑ m : Fin r, ∑ b : Fin 4,
                  Ω (J m) b *
                    genFrameTransform4 Em (fun J' => T q (Fin.cons α J'))
                      (Function.update J m b)))) =
            ((∑ lam : Fin 4, Em α a * (X lam *
                genFrameTransform4 Em
                  (fun J' => covDerivGen4 g4 (fun x J'' => T x (Fin.cons α J'')) q
                    (Fin.cons lam J')) J)) -
             (∑ lam : Fin 4, ∑ ν : Fin 4,
                christoffel4 g4 q α lam ν * X lam * Em ν a * G_α α)) +
            ((∑ b : Fin 4, Ω a b * Em α b * G_α α) +
             (∑ m : Fin r, ∑ b : Fin 4,
                Em α a * (Ω (J m) b *
                  genFrameTransform4 Em (fun J' => T q (Fin.cons α J'))
                    (Function.update J m b)))) := by
          intro α
          simp only [sub_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
          ring
        simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hsplit1]
      -- Identify the `covDerivGen4` difference term.
      have hcov_part :
          (∑ α : Fin 4, ∑ lam : Fin 4, Em α a * (X lam *
              genFrameTransform4 Em
                (fun J' => covDerivGen4 g4 (fun x J'' => T x (Fin.cons α J'')) q
                  (Fin.cons lam J')) J)) -
          (∑ α : Fin 4, ∑ lam : Fin 4, ∑ ν : Fin 4,
              christoffel4 g4 q α lam ν * X lam * Em ν a * G_α α) =
          ∑ lam : Fin 4, X lam *
            genFrameTransform4 Em
              (fun I => covDerivGen4 g4 T q (Fin.cons lam I)) (Fin.cons a J) := by
        have h1 :
            (∑ α : Fin 4, ∑ lam : Fin 4, Em α a * (X lam *
                genFrameTransform4 Em
                  (fun J' => covDerivGen4 g4 (fun x J'' => T x (Fin.cons α J'')) q
                    (Fin.cons lam J')) J)) =
            ∑ lam : Fin 4, X lam * ∑ α : Fin 4, Em α a *
              genFrameTransform4 Em
                (fun J' => covDerivGen4 g4 (fun x J'' => T x (Fin.cons α J'')) q
                  (Fin.cons lam J')) J := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun lam _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun α _ => by ring
        have h2 :
            (∑ α : Fin 4, ∑ lam : Fin 4, ∑ ν : Fin 4,
                christoffel4 g4 q α lam ν * X lam * Em ν a * G_α α) =
            ∑ lam : Fin 4, X lam * ∑ α : Fin 4, Em α a *
              genFrameTransform4 Em
                (fun J' => ∑ κ : Fin 4, christoffel4 g4 q κ lam α * T q (Fin.cons κ J')) J := by
          calc (∑ α : Fin 4, ∑ lam : Fin 4, ∑ ν : Fin 4,
                  christoffel4 g4 q α lam ν * X lam * Em ν a * G_α α)
              = ∑ lam : Fin 4, ∑ α : Fin 4, ∑ ν : Fin 4,
                  christoffel4 g4 q α lam ν * X lam * Em ν a * G_α α := Finset.sum_comm
            _ = ∑ lam : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
                  christoffel4 g4 q α lam ν * X lam * Em ν a * G_α α :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ lam : Fin 4, X lam * ∑ α : Fin 4, Em α a *
                  (∑ κ : Fin 4, christoffel4 g4 q κ lam α * G_α κ) := by
                refine Finset.sum_congr rfl fun lam _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun α _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun κ _ => by ring
            _ = ∑ lam : Fin 4, X lam * ∑ α : Fin 4, Em α a *
                  genFrameTransform4 Em
                    (fun J' => ∑ κ : Fin 4, christoffel4 g4 q κ lam α * T q (Fin.cons κ J')) J := by
                refine Finset.sum_congr rfl fun lam _ => congrArg (X lam * ·) ?_
                refine Finset.sum_congr rfl fun α _ => congrArg (Em α a * ·) ?_
                rw [genFrameTransform4_finset_sum Finset.univ Em
                  (fun κ J' => christoffel4 g4 q κ lam α * T q (Fin.cons κ J')) J]
                refine Finset.sum_congr rfl fun κ _ => ?_
                exact (genFrameTransform4_smul Em (christoffel4 g4 q κ lam α)
                  (fun J' => T q (Fin.cons κ J')) J).symm
        rw [h1, h2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun lam _ => ?_
        rw [← mul_sub, genFrameTransform4_cons, ← Finset.sum_sub_distrib]
        refine congrArg (X lam * ·) (Finset.sum_congr rfl fun α _ => ?_)
        rw [← mul_sub]
        refine congrArg (Em α a * ·) ?_
        have hcd_eq :
            (fun J' : Fin r → Fin 4 => covDerivGen4 g4 T q (Fin.cons lam (Fin.cons α J'))) =
            fun J' : Fin r → Fin 4 =>
              covDerivGen4 g4 (fun x J'' => T x (Fin.cons α J'')) q (Fin.cons lam J') -
                ∑ κ : Fin 4, christoffel4 g4 q κ lam α * T q (Fin.cons κ J') := by
          ext J'
          rw [covDerivGen4_cons, covDerivGen4_cons, Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, update_fin_cons_zero4, update_fin_cons_succ4]
          ring
        rw [hcd_eq, genFrameTransform4_sub Em]
      -- Identify the `Ω` frame-rotation sum.
      have hΩ_part :
          (∑ α : Fin 4, ∑ b : Fin 4, Ω a b * Em α b * G_α α) +
          (∑ α : Fin 4, ∑ m : Fin r, ∑ b : Fin 4,
              Em α a * (Ω (J m) b *
                genFrameTransform4 Em (fun J' => T q (Fin.cons α J'))
                  (Function.update J m b))) =
          ∑ m : Fin (r + 1), ∑ b : Fin 4,
            Ω ((Fin.cons a J : Fin (r + 1) → Fin 4) m) b *
              genFrameTransform4 Em (T q)
                (Function.update (Fin.cons a J : Fin (r + 1) → Fin 4) m b) := by
        conv_rhs => rw [Fin.sum_univ_succ]
        refine congrArg₂ ((· + ·) : ℝ → ℝ → ℝ) ?_ ?_
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hc0 : (Fin.cons a J : Fin (r + 1) → Fin 4) 0 = a := rfl
          rw [hc0, update_fin_cons_zero4 a b J, genFrameTransform4_cons, Finset.mul_sum]
          exact Finset.sum_congr rfl fun α _ => by dsimp only [G_α]; ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hcs : (Fin.cons a J : Fin (r + 1) → Fin 4) m.succ = J m := rfl
          rw [hcs, update_fin_cons_succ4 a b J m, genFrameTransform4_cons, Finset.mul_sum]
          exact Finset.sum_congr rfl fun α _ => by ring
      rw [hcov_part, hΩ_part]

set_option maxHeartbeats 400000 in
/-- **Smoothness and Closed First-Order `(J, K, ω, F)` ODE/PDE System on `A.𝒟_open`**:
On `A.𝒟_open`, `patchFrameConn3` and `patchCurvFrameScalar4` are `C^∞`, and satisfy:
1. `(D_{y^i} e_a)^μ = ∑ b : Fin 4, ω_{i, a}^b * e_b^μ`;
2. `R_{A B} = F_{0, ![spatialIdx4 A, 0, 0, spatialIdx4 B]}`;
3. `∂_s (ω_{i, a}^b) = η_{b b} * ∑ D : Fin 3, J_{D i} * F_{0, ![b, a, 0, spatialIdx4 D]}`;
4. `∂_s (F_{k, K}) = F_{k + 1, Fin.cons 0 K}`;
5. `∂_{y^i} (F_{k, K}) = (∑ D : Fin 3, J_{D i} * F_{k + 1, Fin.cons (spatialIdx4 D) K}) +
     (∑ m : Fin ((k + 2) + 2), ∑ b : Fin 4, ω_{i, K m}^b * F_{k, Function.update K m b})`. -/
theorem patch_frameConn_and_curvScalar_system {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ}
    {Φ : SpacetimePt4 → M} (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4) :
    let g4 := dev.pullbackMetric Φ
    (∀ i : Fin 3, ∀ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (patchFrameConn3 g4 A.Z i a b) A.𝒟_open) ∧
    (∀ k : ℕ, ∀ K : Fin ((k + 2) + 2) → Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (patchCurvFrameScalar4 g4 A.Z k K) A.𝒟_open) ∧
    (∀ p ∈ A.𝒟_open, ∀ i : Fin 3, ∀ a μ : Fin 4,
      patchCovDerivFrame4 g4 A.Z p i a μ =
        ∑ b : Fin 4, patchFrameConn3 g4 A.Z i a b p * patchFrame4 A.Z p b μ) ∧
    (∀ p ∈ A.𝒟_open, ∀ A_idx B_idx : Fin 3,
      patchTidalR3 g4 A.Z p A_idx B_idx =
        patchCurvFrameScalar4 g4 A.Z 0 ![spatialIdx4 A_idx, 0, 0, spatialIdx4 B_idx] p) ∧
    (∀ p ∈ A.𝒟_open, ∀ i : Fin 3, ∀ a b : Fin 4,
      pderivS (patchFrameConn3 g4 A.Z i a b) p =
        minkowskiMetric4 (patchPos4 A.Z p) b b *
          ∑ D : Fin 3, patchJacobiJ3 g4 A.Z p D i *
            patchCurvFrameScalar4 g4 A.Z 0 ![b, a, 0, spatialIdx4 D] p) ∧
    (∀ p ∈ A.𝒟_open, ∀ k : ℕ, ∀ K : Fin ((k + 2) + 2) → Fin 4,
      pderivS (patchCurvFrameScalar4 g4 A.Z k K) p =
        patchCurvFrameScalar4 g4 A.Z (k + 1) (Fin.cons 0 K) p) ∧
    (∀ p ∈ A.𝒟_open, ∀ i : Fin 3, ∀ k : ℕ, ∀ K : Fin ((k + 2) + 2) → Fin 4,
      pderivY3 i (patchCurvFrameScalar4 g4 A.Z k K) p =
        (∑ D : Fin 3, patchJacobiJ3 g4 A.Z p D i *
          patchCurvFrameScalar4 g4 A.Z (k + 1) (Fin.cons (spatialIdx4 D) K) p) +
        (∑ m : Fin ((k + 2) + 2), ∑ b : Fin 4,
          patchFrameConn3 g4 A.Z i (K m) b p *
            patchCurvFrameScalar4 g4 A.Z k (Function.update K m b) p)) := by
  intro g4
  obtain ⟨hU_adm, _, hvac, hg4_cd, _, _, _⟩ :=
    windowAdmOpen4_props dev W.toShrinkingVacuumEndWindow4
  have hZ_adm : ∀ p ∈ A.𝒟_open,
      state20Pos (A.Z p) ∈ windowAdmOpen4 W.toShrinkingVacuumEndWindow4 :=
    fun p hp => (A.hZ_star p hp).2.1
  obtain ⟨hpos_cd, hfr_cd, hvar_cd, _, _, _, _, _, _⟩ :=
    patch_smoothness_and_initial dev W.toShrinkingVacuumEndWindow4 A.a
      A.h𝒟_open A.hZ_cd A.hZ_zero hZ_adm
  obtain ⟨hvar_s, _, _, hvar_decomp, _, _, _⟩ :=
    patch_gauss_and_jacobi_ode dev W.toShrinkingVacuumEndWindow4 A.a
      A.h𝒟_open A.hZ_cd A.hZ_zero A.hZ_star A.hZ_ode A.hZ_orth
  have hinv_adm : ∀ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (g4 q)⁻¹ α β)
        (windowAdmOpen4 W.toShrinkingVacuumEndWindow4) :=
    contDiffOn_inv_matrix4 hg4_cd fun q hq => ne_of_lt (hvac.lorentzian.det_neg q hq)
  have hdg_adm : ∀ γ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (pderivE4 γ (fun q => g4 q α β))
        (windowAdmOpen4 W.toShrinkingVacuumEndWindow4) :=
    fun γ α β => contDiffOn_infty.mpr fun m =>
      contDiffOn_pderivE4 hU_adm (n := m) ((hg4_cd α β).of_le (by simp)) γ
  have hΓ_adm : ∀ ρ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q => christoffel4 g4 q ρ α β)
        (windowAdmOpen4 W.toShrinkingVacuumEndWindow4) := by
    intro ρ α β
    unfold christoffel4
    refine (contDiffOn_const (c := (1 / 2 : ℝ))).mul (ContDiffOn.sum fun σ _ => ?_)
    exact (hinv_adm ρ σ).mul (((hdg_adm α β σ).add (hdg_adm β α σ)).sub (hdg_adm σ α β))
  have hFk_adm : ∀ (k : ℕ) (I : Fin ((k + 2) + 2) → Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q => iteratedCovRiemannGen4 g4 k q I)
        (windowAdmOpen4 W.toShrinkingVacuumEndWindow4) :=
    fun k I => contDiffOn_infty.mpr fun m =>
      contDiffOn_iteratedCovRiemannGen4 hU_adm hvac.lorentzian k m
        (fun α β => (hg4_cd α β).of_le (by simp)) I
  -- Smoothness of `patchCovDerivFrame4`, `patchFrameConn3`, and `patchCurvFrameScalar4`.
  have hcovFr_cd : ∀ i : Fin 3, ∀ a ρ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => patchCovDerivFrame4 g4 A.Z p i a ρ) A.𝒟_open := by
    intro i a ρ
    unfold patchCovDerivFrame4
    refine (contDiffOn_pderivY3_top A.h𝒟_open (hfr_cd a ρ) i).2.2.add
      (ContDiffOn.sum fun α _ => ContDiffOn.sum fun σ _ => ?_)
    exact (((hΓ_adm ρ α σ).comp hpos_cd hZ_adm).mul (hvar_cd i α)).mul (hfr_cd a σ)
  have hω_cd : ∀ i : Fin 3, ∀ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (patchFrameConn3 g4 A.Z i a b) A.𝒟_open := by
    intro i a b
    have hη_const : ∀ p : ℝ × Vec3,
        minkowskiMetric4 (patchPos4 A.Z p) b b = if b = 0 then (-1 : ℝ) else 1 :=
      fun _ => by simp [minkowskiMetric4]
    have hfn_eq : patchFrameConn3 g4 A.Z i a b = fun p =>
        (if b = 0 then (-1 : ℝ) else 1) *
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            patchFrame4 A.Z p b μ * g4 (patchPos4 A.Z p) μ ν *
              patchCovDerivFrame4 g4 A.Z p i a ν := by
      ext p
      dsimp only [patchFrameConn3]
      rw [hη_const p]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [hfn_eq]
    refine contDiffOn_const.mul (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_)
    exact ((hfr_cd b μ).mul ((hg4_cd μ ν).comp hpos_cd hZ_adm)).mul (hcovFr_cd i a ν)
  have hF_cd : ∀ k : ℕ, ∀ K : Fin ((k + 2) + 2) → Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (patchCurvFrameScalar4 g4 A.Z k K) A.𝒟_open := by
    intro k K
    have hfn_eq : patchCurvFrameScalar4 g4 A.Z k K = fun p =>
        ∑ I : Fin ((k + 2) + 2) → Fin 4,
          (∏ m : Fin ((k + 2) + 2), patchFrame4 A.Z p (K m) (I m)) *
            iteratedCovRiemannGen4 g4 k (patchPos4 A.Z p) I := by
      ext p
      exact genFrameTransform4_eq_sum_prod (fun μ a => patchFrame4 A.Z p a μ) _ K
    have hprod_cd : ∀ (s : Finset (Fin ((k + 2) + 2))) (I : Fin ((k + 2) + 2) → Fin 4),
        ContDiffOn ℝ (⊤ : ℕ∞)
          (fun p => ∏ m ∈ s, patchFrame4 A.Z p (K m) (I m)) A.𝒟_open := by
      intro s I
      classical
      induction s using Finset.induction_on with
      | empty => simpa using (contDiffOn_const (c := (1 : ℝ)))
      | @insert m₀ s hm₀ ihs =>
          have heq : (fun p => ∏ m ∈ insert m₀ s, patchFrame4 A.Z p (K m) (I m)) =
              fun p => patchFrame4 A.Z p (K m₀) (I m₀) *
                ∏ m ∈ s, patchFrame4 A.Z p (K m) (I m) := by
            ext p; exact Finset.prod_insert hm₀
          rw [heq]
          exact (hfr_cd (K m₀) (I m₀)).mul ihs
    rw [hfn_eq]
    refine ContDiffOn.sum fun I _ => ?_
    exact (hprod_cd Finset.univ I).mul ((hFk_adm k I).comp hpos_cd hZ_adm)
  -- 1. Orthonormal frame expansion `(D_{y^i} e_a)^μ = ∑ b, ω_{i, a}^b * e_b^μ`.
  have hcov_decomp : ∀ p ∈ A.𝒟_open, ∀ i : Fin 3, ∀ a μ : Fin 4,
      patchCovDerivFrame4 g4 A.Z p i a μ =
        ∑ b : Fin 4, patchFrameConn3 g4 A.Z i a b p * patchFrame4 A.Z p b μ := by
    intro p hp i a μ
    have hq_adm := hZ_adm p hp
    have hsym_p := hvac.lorentzian.symm (patchPos4 A.Z p) hq_adm
    obtain ⟨_, _, _, _, hdecomp, _, _⟩ :=
      lorentzOrthonormalFrame_props hvac.lorentzian hq_adm (A.hZ_orth p hp)
    have hsym_dot : ∀ b : Fin 4,
        dotProduct (patchCovDerivFrame4 g4 A.Z p i a)
          ((g4 (state20Pos (A.Z p))).mulVec (state20Frame (A.Z p) b)) =
        dotProduct (patchFrame4 A.Z p b)
          ((g4 (patchPos4 A.Z p)).mulVec (patchCovDerivFrame4 g4 A.Z p i a)) := by
      intro b
      dsimp only [patchFrame4, patchPos4]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun α _ => ?_
      have h1 : g4 (state20Pos (A.Z p)) ν α = g4 (state20Pos (A.Z p)) α ν :=
        congrFun (congrFun hsym_p.eq α) ν
      rw [h1]; ring
    rw [hdecomp (patchCovDerivFrame4 g4 A.Z p i a) μ]
    have hs0 := hsym_dot 0
    have hs1 := hsym_dot 1
    have hs2 := hsym_dot 2
    have hs3 := hsym_dot 3
    have h1 : spatialIdx4 0 = 1 := rfl
    have h2 : spatialIdx4 1 = 2 := rfl
    have h3 : spatialIdx4 2 = 3 := rfl
    have hη0 : minkowskiMetric4 (patchPos4 A.Z p) 0 0 = -1 := by simp [minkowskiMetric4]
    have hη1 : minkowskiMetric4 (patchPos4 A.Z p) 1 1 = 1 := by
      simp [minkowskiMetric4, (by decide : (1 : Fin 4) ≠ 0)]
    have hη2 : minkowskiMetric4 (patchPos4 A.Z p) 2 2 = 1 := by
      simp [minkowskiMetric4, (by decide : (2 : Fin 4) ≠ 0)]
    have hη3 : minkowskiMetric4 (patchPos4 A.Z p) 3 3 = 1 := by
      simp [minkowskiMetric4, (by decide : (3 : Fin 4) ≠ 0)]
    rw [Fin.sum_univ_three, Fin.sum_univ_four, h1, h2, h3]
    dsimp only [patchFrameConn3]
    rw [hη0, hη1, hη2, hη3, hs0, hs1, hs2, hs3]
    dsimp only [patchFrame4, patchPos4]
    ring
  -- 2. Four-slot curvature frame evaluation helper (connecting `patchTidalR3` and `F_0`).
  have hcurv0_eq : ∀ p : ℝ × Vec3, ∀ c₀ c₁ c₂ c₃ : Fin 4,
      patchCurvFrameScalar4 g4 A.Z 0 ![c₀, c₁, c₂, c₃] p =
        ∑ τ : Fin 4, ∑ β : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4,
          riemannCov4 g4 (patchPos4 A.Z p) τ β α σ *
            patchFrame4 A.Z p c₀ τ * patchFrame4 A.Z p c₁ β *
            patchFrame4 A.Z p c₂ α * patchFrame4 A.Z p c₃ σ := by
    intro p c₀ c₁ c₂ c₃
    dsimp only [patchCurvFrameScalar4, iteratedCovRiemannGen4, riemannGen4, genFrameTransform4]
    simp only [Fin.tail, Fin.cons_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun σ _ => ?_
    change patchFrame4 A.Z p c₀ τ *
        (patchFrame4 A.Z p c₁ β *
          (patchFrame4 A.Z p c₂ α *
            (patchFrame4 A.Z p c₃ σ * riemannCov4 g4 (patchPos4 A.Z p) τ β α σ))) =
      riemannCov4 g4 (patchPos4 A.Z p) τ β α σ *
        patchFrame4 A.Z p c₀ τ * patchFrame4 A.Z p c₁ β *
        patchFrame4 A.Z p c₂ α * patchFrame4 A.Z p c₃ σ
    ring
  have htidal_eq : ∀ p ∈ A.𝒟_open, ∀ A_idx B_idx : Fin 3,
      patchTidalR3 g4 A.Z p A_idx B_idx =
        patchCurvFrameScalar4 g4 A.Z 0 ![spatialIdx4 A_idx, 0, 0, spatialIdx4 B_idx] p := by
    intro p _ A_idx B_idx
    rw [hcurv0_eq]
    rfl
  -- Basic `s`-derivatives of `patchPos4` and `patchFrame4` on `A.𝒟_open`.
  have hpos_s : ∀ p ∈ A.𝒟_open,
      HasDerivAt (fun τ => patchPos4 A.Z (τ, p.2))
        (∑ ν : Fin 4, patchFrame4 A.Z p 0 ν • basisE4 ν) p.1 := by
    intro p hp
    have hd := state20Pos.hasFDerivAt.comp_hasDerivAt p.1 (A.hZ_ode p hp)
    have hval : state20Pos (geodesicFrameSpray20 g4 (A.Z p)) =
        ∑ ν : Fin 4, patchFrame4 A.Z p 0 ν • basisE4 ν := by
      dsimp [geodesicFrameSpray20, patchFrame4]
      exact state20Pos_mkState20 _ _
    rwa [hval] at hd
  have hfr_s : ∀ p ∈ A.𝒟_open, ∀ b μ : Fin 4,
      HasDerivAt (fun τ => patchFrame4 A.Z (τ, p.2) b μ)
        (- ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g4 (patchPos4 A.Z p) μ α β *
              patchFrame4 A.Z p 0 α * patchFrame4 A.Z p b β) p.1 := by
    intro p hp b μ
    have hd := (state20FrameComp b μ).hasFDerivAt.comp_hasDerivAt p.1 (A.hZ_ode p hp)
    have hval : (state20FrameComp b μ) (geodesicFrameSpray20 g4 (A.Z p)) =
        - ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g4 (patchPos4 A.Z p) μ α β *
              patchFrame4 A.Z p 0 α * patchFrame4 A.Z p b β := by
      change state20Frame (geodesicFrameSpray20 g4 (A.Z p)) b μ = _
      dsimp [geodesicFrameSpray20, patchPos4, patchFrame4]
      exact state20Frame_mkState20 _ _ b μ
    rwa [hval] at hd
  -- 3. `∂_s (ω_{i, a}^b) = η_{b b} * ∑ D, J_{D i} * F_{0, ![b, a, 0, spatialIdx4 D]}`.
  have hω_s : ∀ p ∈ A.𝒟_open, ∀ i : Fin 3, ∀ a b : Fin 4,
      pderivS (patchFrameConn3 g4 A.Z i a b) p =
        minkowskiMetric4 (patchPos4 A.Z p) b b *
          ∑ D : Fin 3, patchJacobiJ3 g4 A.Z p D i *
            patchCurvFrameScalar4 g4 A.Z 0 ![b, a, 0, spatialIdx4 D] p := by
    intro p hp i a b
    let q := patchPos4 A.Z p
    have hq_adm : q ∈ windowAdmOpen4 W.toShrinkingVacuumEndWindow4 := hZ_adm p hp
    have hsym_q : ∀ μ ν : Fin 4, g4 q μ ν = g4 q ν μ := fun μ ν =>
      congrFun (congrFun (hvac.lorentzian.symm q hq_adm).eq ν) μ
    have hΓ_sym : ∀ ρ α β : Fin 4, christoffel4 g4 q ρ α β = christoffel4 g4 q ρ β α :=
      fun ρ α β => christoffel4_symm hU_adm hvac.lorentzian hq_adm ρ α β
    -- Compute `∂_s (patchCovDerivFrame4 g4 A.Z (τ, p.2) i a ρ)` at `p.1`.
    have hcov_s : ∀ ρ : Fin 4,
        HasDerivAt (fun τ => patchCovDerivFrame4 g4 A.Z (τ, p.2) i a ρ)
          ((∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4,
              riemann4 g4 q ρ β α σ *
                patchFrame4 A.Z p 0 α * patchFrame4 A.Z p a β * patchVarVec4 A.Z p i σ) -
           (∑ α : Fin 4, ∑ μ : Fin 4,
              christoffel4 g4 q ρ α μ *
                patchFrame4 A.Z p 0 α * patchCovDerivFrame4 g4 A.Z p i a μ)) p.1 := by
      intro ρ
      have hmix := (pderivS_pderivY3_comm A.h𝒟_open (hfr_cd a ρ) i).1 p hp
      have hev_fr : ∀ r ∈ A.𝒟_open,
          pderivS (fun q' => patchFrame4 A.Z q' a ρ) r =
            - ∑ α : Fin 4, ∑ β : Fin 4,
                christoffel4 g4 (patchPos4 A.Z r) ρ α β *
                  patchFrame4 A.Z r 0 α * patchFrame4 A.Z r a β :=
        fun r hr => (hfr_s r hr a ρ).deriv
      rw [pderivY3_congr_open A.h𝒟_open i hev_fr p hp] at hmix
      have hpos_z_fd : HasFDerivAt (fun z : Vec3 => patchPos4 A.Z (p.1, z))
          ((fderiv ℝ (patchPos4 A.Z) (p.1, p.2)).comp (ContinuousLinearMap.inr ℝ ℝ Vec3)) p.2 := by
        have hd : DifferentiableAt ℝ (patchPos4 A.Z) (p.1, p.2) :=
          (hpos_cd.contDiffAt (A.h𝒟_open.mem_nhds (by simpa using hp))).differentiableAt (by simp)
        exact (show HasFDerivAt ((patchPos4 A.Z) ∘ Prod.mk p.1) _ p.2 from
          HasFDerivAt.comp p.2 hd.hasFDerivAt (hasFDerivAt_prodMk_right p.1 p.2))
      have hpos_z_vi : ((fderiv ℝ (patchPos4 A.Z) (p.1, p.2)).comp (ContinuousLinearMap.inr ℝ ℝ Vec3))
          (basisVec3 i) = ∑ σ : Fin 4, patchVarVec4 A.Z p i σ • basisE4 σ := by
        rw [Prod.mk.eta]
        apply PiLp.ext
        intro σ
        rw [piLp_sum_apply, Finset.sum_eq_single σ]
        · simp only [PiLp.smul_apply, basisE4_apply_eq, ↓reduceIte, smul_eq_mul, mul_one]
          have h1 := (contDiffOn_spatial_fderiv3_top A.h𝒟_open
            ((coordCLM4 σ).contDiff.comp_contDiffOn hpos_cd) (basisVec3 i)).1 p hp
          have hd : DifferentiableAt ℝ (patchPos4 A.Z) p :=
            (hpos_cd.contDiffAt (A.h𝒟_open.mem_nhds hp)).differentiableAt (by simp)
          have h2 := DFunLike.congr_fun
            (((coordCLM4 σ).hasFDerivAt.comp p hd.hasFDerivAt).fderiv) (0, basisVec3 i)
          dsimp only [patchVarVec4]
          exact (h1.trans h2).symm
        · intro τ _ hne; simp [PiLp.smul_apply, Ne.symm hne]
        · intro h; exact (h (Finset.mem_univ σ)).elim
      have hΓ_line : ∀ α β : Fin 4,
          HasDerivAt (fun t : ℝ =>
              christoffel4 g4 (patchPos4 A.Z (p.1, p.2 + t • basisVec3 i)) ρ α β)
            (∑ σ : Fin 4, pderivE4 σ (fun r => christoffel4 g4 r ρ α β) q *
              patchVarVec4 A.Z p i σ) 0 := by
        intro α β
        have hdiff := differentiableAt_of_contDiffOn hU_adm (n := 1) le_rfl
          ((hΓ_adm ρ α β).of_le (by simp)) hq_adm
        have hfd : HasFDerivAt
            (fun z : Vec3 => christoffel4 g4 (patchPos4 A.Z (p.1, z)) ρ α β)
            ((fderiv ℝ (fun r => christoffel4 g4 r ρ α β) q).comp
              ((fderiv ℝ (patchPos4 A.Z) (p.1, p.2)).comp (ContinuousLinearMap.inr ℝ ℝ Vec3))) p.2 :=
          show HasFDerivAt ((fun r => christoffel4 g4 r ρ α β) ∘
              fun z => patchPos4 A.Z (p.1, z)) _ p.2 from
            HasFDerivAt.comp p.2 hdiff.hasFDerivAt hpos_z_fd
        have hline := hasDerivAt_line_of_hasFDerivAt (v := basisVec3 i) hfd
        have hval : ((fderiv ℝ (fun r => christoffel4 g4 r ρ α β) q).comp
            ((fderiv ℝ (patchPos4 A.Z) (p.1, p.2)).comp (ContinuousLinearMap.inr ℝ ℝ Vec3)))
            (basisVec3 i) =
            ∑ σ : Fin 4, pderivE4 σ (fun r => christoffel4 g4 r ρ α β) q *
              patchVarVec4 A.Z p i σ := by
          change (fderiv ℝ (fun r => christoffel4 g4 r ρ α β) q)
            (((fderiv ℝ (patchPos4 A.Z) (p.1, p.2)).comp (ContinuousLinearMap.inr ℝ ℝ Vec3))
              (basisVec3 i)) = _
          rw [hpos_z_vi, map_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [map_smul, smul_eq_mul, mul_comm]; rfl
        rwa [hval] at hline
      have hfr_line : ∀ c μ : Fin 4,
          HasDerivAt (fun t : ℝ => patchFrame4 A.Z (p.1, p.2 + t • basisVec3 i) c μ)
            (pderivY3 i (fun q' => patchFrame4 A.Z q' c μ) p) 0 :=
        fun c μ => (contDiffOn_pderivY3_top A.h𝒟_open (hfr_cd c μ) i).1 p hp
      have hspray_cd : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun r => - ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g4 (patchPos4 A.Z r) ρ α β *
              patchFrame4 A.Z r 0 α * patchFrame4 A.Z r a β) A.𝒟_open :=
        ContDiffOn.neg (ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
          (((hΓ_adm ρ α β).comp hpos_cd hZ_adm).mul (hfr_cd 0 α)).mul (hfr_cd a β))
      have hspray_line : HasDerivAt
          (fun t : ℝ => - ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g4 (patchPos4 A.Z (p.1, p.2 + t • basisVec3 i)) ρ α β *
              patchFrame4 A.Z (p.1, p.2 + t • basisVec3 i) 0 α *
              patchFrame4 A.Z (p.1, p.2 + t • basisVec3 i) a β)
          (- ∑ α : Fin 4, ∑ β : Fin 4,
            ((((∑ σ : Fin 4, pderivE4 σ (fun r => christoffel4 g4 r ρ α β) q *
                  patchVarVec4 A.Z p i σ) * patchFrame4 A.Z p 0 α +
                christoffel4 g4 q ρ α β *
                  pderivY3 i (fun q' => patchFrame4 A.Z q' 0 α) p) *
                patchFrame4 A.Z p a β) +
              (christoffel4 g4 q ρ α β * patchFrame4 A.Z p 0 α) *
                pderivY3 i (fun q' => patchFrame4 A.Z q' a β) p)) 0 := by
        refine HasDerivAt.neg (HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => ?_)
        have h1 := ((hΓ_line α β).mul (hfr_line 0 α)).mul (hfr_line a β)
        simp only [Pi.mul_def, zero_smul, add_zero] at h1
        exact h1
      have hmix_val := ((contDiffOn_pderivY3_top A.h𝒟_open hspray_cd i).1 p hp).unique hspray_line
      rw [hmix_val] at hmix
      have hΓ_s : ∀ α σ : Fin 4,
          HasDerivAt (fun τ => christoffel4 g4 (patchPos4 A.Z (τ, p.2)) ρ α σ)
            (∑ β : Fin 4, pderivE4 β (fun r => christoffel4 g4 r ρ α σ) q *
              patchFrame4 A.Z p 0 β) p.1 := by
        intro α σ
        have hdiff := differentiableAt_of_contDiffOn hU_adm (n := 1) le_rfl
          ((hΓ_adm ρ α σ).of_le (by simp)) hq_adm
        have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt p.1 (hpos_s p hp)
        have hval : (fderiv ℝ (fun r => christoffel4 g4 r ρ α σ) q)
              (∑ β : Fin 4, patchFrame4 A.Z p 0 β • basisE4 β) =
            ∑ β : Fin 4, pderivE4 β (fun r => christoffel4 g4 r ρ α σ) q *
              patchFrame4 A.Z p 0 β := by
          rw [map_sum]; refine Finset.sum_congr rfl fun β _ => ?_
          rw [map_smul, smul_eq_mul, mul_comm]; rfl
        rwa [hval] at hcomp
      have hconn_s : HasDerivAt
          (fun τ => ∑ α : Fin 4, ∑ σ : Fin 4,
            christoffel4 g4 (patchPos4 A.Z (τ, p.2)) ρ α σ *
              patchVarVec4 A.Z (τ, p.2) i α * patchFrame4 A.Z (τ, p.2) a σ)
          (∑ α : Fin 4, ∑ σ : Fin 4,
            ((((∑ β : Fin 4, pderivE4 β (fun r => christoffel4 g4 r ρ α σ) q *
                  patchFrame4 A.Z p 0 β) * patchVarVec4 A.Z p i α +
                christoffel4 g4 q ρ α σ *
                  pderivY3 i (fun q' => patchFrame4 A.Z q' 0 α) p) *
                patchFrame4 A.Z p a σ) +
              (christoffel4 g4 q ρ α σ * patchVarVec4 A.Z p i α) *
                (- ∑ β : Fin 4, ∑ γ : Fin 4,
                    christoffel4 g4 q σ β γ * patchFrame4 A.Z p 0 β * patchFrame4 A.Z p a γ))) p.1 := by
        refine HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun σ _ => ?_
        exact ((hΓ_s α σ).mul (hvar_s p hp i α)).mul (hfr_s p hp a σ)
      have hsum_raw := hmix.add hconn_s
      change HasDerivAt (fun τ => patchCovDerivFrame4 g4 A.Z (τ, p.2) i a ρ) _ p.1 at hsum_raw
      refine hsum_raw.congr_deriv ?_
      let dU : Fin 4 → ℝ := fun μ => pderivY3 i (fun q' => patchFrame4 A.Z q' 0 μ) p
      let dea : Fin 4 → ℝ := fun μ => pderivY3 i (fun q' => patchFrame4 A.Z q' a μ) p
      let U0 : Fin 4 → ℝ := patchFrame4 A.Z p 0
      let ea : Fin 4 → ℝ := patchFrame4 A.Z p a
      let Vi : Fin 4 → ℝ := patchVarVec4 A.Z p i
      let Gam : Fin 4 → Fin 4 → Fin 4 → ℝ := fun τ α β => christoffel4 g4 q τ α β
      let dGam : Fin 4 → Fin 4 → Fin 4 → ℝ := fun γ α β =>
        pderivE4 γ (fun r => christoffel4 g4 r ρ α β) q
      have hdGam_sym : ∀ γ α β : Fin 4, dGam γ α β = dGam γ β α := by
        intro γ α β
        dsimp [dGam, pderivE4]
        have hev : (fun r => christoffel4 g4 r ρ α β) =ᶠ[nhds q]
            (fun r => christoffel4 g4 r ρ β α) := by
          filter_upwards [hU_adm.mem_nhds hq_adm] with r hr
          exact christoffel4_symm hU_adm hvac.lorentzian hr ρ α β
        rw [hev.fderiv_eq]
      dsimp only [riemann4, patchCovDerivFrame4]
      change (- ∑ α : Fin 4, ∑ β : Fin 4,
          ((((∑ σ : Fin 4, dGam σ α β * Vi σ) * U0 α + Gam ρ α β * dU α) * ea β) +
            (Gam ρ α β * U0 α) * dea β)) +
        (∑ α : Fin 4, ∑ σ : Fin 4,
          ((((∑ β : Fin 4, dGam β α σ * U0 β) * Vi α + Gam ρ α σ * dU α) * ea σ) +
            (Gam ρ α σ * Vi α) * (- ∑ β : Fin 4, ∑ γ : Fin 4, Gam σ β γ * U0 β * ea γ))) =
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4,
          ((dGam α σ β - dGam σ α β) +
            ∑ μ : Fin 4, (Gam ρ α μ * Gam μ σ β - Gam ρ σ μ * Gam μ α β)) *
            U0 α * ea β * Vi σ) -
        (∑ α : Fin 4, ∑ μ : Fin 4,
          Gam ρ α μ * U0 α *
            (dea μ + ∑ γ : Fin 4, ∑ σ : Fin 4, Gam μ γ σ * Vi γ * ea σ))
      have hlhs_split :
          (- ∑ α : Fin 4, ∑ β : Fin 4,
            ((((∑ σ : Fin 4, dGam σ α β * Vi σ) * U0 α + Gam ρ α β * dU α) * ea β) +
              (Gam ρ α β * U0 α) * dea β)) +
          (∑ α : Fin 4, ∑ σ : Fin 4,
            ((((∑ β : Fin 4, dGam β α σ * U0 β) * Vi α + Gam ρ α σ * dU α) * ea σ) +
              (Gam ρ α σ * Vi α) * (- ∑ β : Fin 4, ∑ γ : Fin 4, Gam σ β γ * U0 β * ea γ))) =
          (- ∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4, dGam σ α β * U0 α * ea β * Vi σ) -
          (∑ α : Fin 4, ∑ β : Fin 4, Gam ρ α β * U0 α * dea β) +
          (∑ α : Fin 4, ∑ σ : Fin 4, ∑ β : Fin 4, dGam β α σ * U0 β * ea σ * Vi α) -
          (∑ α : Fin 4, ∑ σ : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
            Gam ρ α σ * Gam σ β γ * Vi α * U0 β * ea γ) := by
        have h1 : ∀ α β : Fin 4,
            ((((∑ σ : Fin 4, dGam σ α β * Vi σ) * U0 α + Gam ρ α β * dU α) * ea β) +
              (Gam ρ α β * U0 α) * dea β) =
            ((∑ σ : Fin 4, dGam σ α β * U0 α * ea β * Vi σ) + Gam ρ α β * dU α * ea β) +
              Gam ρ α β * U0 α * dea β := by
          intro α β
          simp only [add_mul, Finset.sum_mul]
          refine congrArg₂ (· + ·)
            (congrArg₂ (· + ·) (Finset.sum_congr rfl fun σ _ => by ring) (by ring))
            (by ring)
        have h2 : ∀ α σ : Fin 4,
            ((((∑ β : Fin 4, dGam β α σ * U0 β) * Vi α + Gam ρ α σ * dU α) * ea σ) +
              (Gam ρ α σ * Vi α) * (- ∑ β : Fin 4, ∑ γ : Fin 4, Gam σ β γ * U0 β * ea γ)) =
            ((∑ β : Fin 4, dGam β α σ * U0 β * ea σ * Vi α) + Gam ρ α σ * dU α * ea σ) -
              ∑ β : Fin 4, ∑ γ : Fin 4, Gam ρ α σ * Gam σ β γ * Vi α * U0 β * ea γ := by
          intro α σ
          simp only [add_mul, mul_neg, Finset.mul_sum, Finset.sum_mul]
          rw [sub_eq_add_neg]
          refine congrArg₂ (· + ·)
            (congrArg₂ (· + ·) (Finset.sum_congr rfl fun β _ => by ring) (by ring))
            (congrArg Neg.neg (Finset.sum_congr rfl fun β _ =>
              Finset.sum_congr rfl fun γ _ => by ring))
        simp only [h1, h2, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        ring
      have hrhs_split :
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4,
            ((dGam α σ β - dGam σ α β) +
              ∑ μ : Fin 4, (Gam ρ α μ * Gam μ σ β - Gam ρ σ μ * Gam μ α β)) *
              U0 α * ea β * Vi σ) -
          (∑ α : Fin 4, ∑ μ : Fin 4,
            Gam ρ α μ * U0 α *
              (dea μ + ∑ γ : Fin 4, ∑ σ : Fin 4, Gam μ γ σ * Vi γ * ea σ)) =
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4, dGam α σ β * U0 α * ea β * Vi σ) -
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4, dGam σ α β * U0 α * ea β * Vi σ) +
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4,
            Gam ρ α μ * Gam μ σ β * U0 α * ea β * Vi σ) -
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4,
            Gam ρ σ μ * Gam μ α β * U0 α * ea β * Vi σ) -
          (∑ α : Fin 4, ∑ μ : Fin 4, Gam ρ α μ * U0 α * dea μ) -
          (∑ α : Fin 4, ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ σ : Fin 4,
            Gam ρ α μ * Gam μ γ σ * U0 α * Vi γ * ea σ) := by
        have h1 : ∀ α β σ : Fin 4,
            ((dGam α σ β - dGam σ α β) +
              ∑ μ : Fin 4, (Gam ρ α μ * Gam μ σ β - Gam ρ σ μ * Gam μ α β)) *
              U0 α * ea β * Vi σ =
            ((dGam α σ β * U0 α * ea β * Vi σ - dGam σ α β * U0 α * ea β * Vi σ) +
              ∑ μ : Fin 4, Gam ρ α μ * Gam μ σ β * U0 α * ea β * Vi σ) -
              ∑ μ : Fin 4, Gam ρ σ μ * Gam μ α β * U0 α * ea β * Vi σ := by
          intro α β σ
          simp only [add_mul, sub_mul, Finset.sum_mul, Finset.sum_sub_distrib]
          ring
        have h2 : ∀ α μ : Fin 4,
            Gam ρ α μ * U0 α *
              (dea μ + ∑ γ : Fin 4, ∑ σ : Fin 4, Gam μ γ σ * Vi γ * ea σ) =
            Gam ρ α μ * U0 α * dea μ +
              ∑ γ : Fin 4, ∑ σ : Fin 4, Gam ρ α μ * Gam μ γ σ * U0 α * Vi γ * ea σ := by
          intro α μ
          simp only [mul_add, Finset.mul_sum]
          exact congrArg (Gam ρ α μ * U0 α * dea μ + ·)
            (Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun σ _ => by ring)
        simp_rw [h1, h2]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        ring
      have hdGam_swap :
          (∑ α : Fin 4, ∑ σ : Fin 4, ∑ β : Fin 4, dGam β α σ * U0 β * ea σ * Vi α) =
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4, dGam α σ β * U0 α * ea β * Vi σ) := by
        calc (∑ α : Fin 4, ∑ σ : Fin 4, ∑ β : Fin 4, dGam β α σ * U0 β * ea σ * Vi α)
            = ∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4, dGam β α σ * U0 β * ea σ * Vi α :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ β : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, dGam β α σ * U0 β * ea σ * Vi α := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      have hGG_swap1 :
          (∑ α : Fin 4, ∑ σ : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
            Gam ρ α σ * Gam σ β γ * Vi α * U0 β * ea γ) =
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4,
            Gam ρ σ μ * Gam μ α β * U0 α * ea β * Vi σ) := by
        calc (∑ α : Fin 4, ∑ σ : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
                Gam ρ α σ * Gam σ β γ * Vi α * U0 β * ea γ)
            = ∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4, ∑ γ : Fin 4,
                Gam ρ α σ * Gam σ β γ * Vi α * U0 β * ea γ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ β : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4, ∑ γ : Fin 4,
                Gam ρ α σ * Gam σ β γ * Vi α * U0 β * ea γ := Finset.sum_comm
          _ = ∑ β : Fin 4, ∑ α : Fin 4, ∑ γ : Fin 4, ∑ σ : Fin 4,
                Gam ρ α σ * Gam σ β γ * Vi α * U0 β * ea γ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ β : Fin 4, ∑ γ : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4,
                Gam ρ α σ * Gam σ β γ * U0 β * ea γ * Vi α := by
              refine Finset.sum_congr rfl fun β _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun α _ =>
                Finset.sum_congr rfl fun σ _ => by ring
      have hGG_swap2 :
          (∑ α : Fin 4, ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ σ : Fin 4,
            Gam ρ α μ * Gam μ γ σ * U0 α * Vi γ * ea σ) =
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4,
            Gam ρ α μ * Gam μ σ β * U0 α * ea β * Vi σ) := by
        refine Finset.sum_congr rfl fun α _ => ?_
        calc (∑ μ : Fin 4, ∑ γ : Fin 4, ∑ σ : Fin 4,
                Gam ρ α μ * Gam μ γ σ * U0 α * Vi γ * ea σ)
            = ∑ γ : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4,
                Gam ρ α μ * Gam μ γ σ * U0 α * Vi γ * ea σ := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ σ : Fin 4, ∑ γ : Fin 4, ∑ μ : Fin 4,
                Gam ρ α μ * Gam μ γ σ * U0 α * ea σ * Vi γ := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun γ _ =>
                Finset.sum_congr rfl fun μ _ => by ring
      rw [hlhs_split, hrhs_split, hdGam_swap, hGG_swap1, hGG_swap2]; ring
    -- Now differentiate `g4(e_b, D_{y^i} e_a)` along `τ` via metric compatibility.
    have hg_s : ∀ μ ν : Fin 4,
        HasDerivAt (fun τ => g4 (patchPos4 A.Z (τ, p.2)) μ ν)
          (∑ α : Fin 4, pderivE4 α (fun r => g4 r μ ν) q * patchFrame4 A.Z p 0 α) p.1 := by
      intro μ ν
      have hdiff := differentiableAt_of_contDiffOn hU_adm (n := 1) le_rfl
        ((hg4_cd μ ν).of_le (by simp)) hq_adm
      have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt p.1 (hpos_s p hp)
      have hval : (fderiv ℝ (fun r => g4 r μ ν) q)
            (∑ α : Fin 4, patchFrame4 A.Z p 0 α • basisE4 α) =
          ∑ α : Fin 4, pderivE4 α (fun r => g4 r μ ν) q * patchFrame4 A.Z p 0 α := by
        rw [map_sum]; refine Finset.sum_congr rfl fun α _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]; rfl
      rwa [hval] at hcomp
    let η_b : ℝ := if b = 0 then (-1 : ℝ) else 1
    have hη_eq : ∀ r : ℝ × Vec3, minkowskiMetric4 (patchPos4 A.Z r) b b = η_b :=
      fun _ => by simp [minkowskiMetric4, η_b]
    have hω_fn : (fun τ => patchFrameConn3 g4 A.Z i a b (τ, p.2)) =
        fun τ => η_b * ∑ μ : Fin 4, ∑ ν : Fin 4,
          patchFrame4 A.Z (τ, p.2) b μ * g4 (patchPos4 A.Z (τ, p.2)) μ ν *
            patchCovDerivFrame4 g4 A.Z (τ, p.2) i a ν := by
      ext τ
      dsimp only [patchFrameConn3]
      rw [hη_eq]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    have hd_inner : HasDerivAt
        (fun τ => ∑ μ : Fin 4, ∑ ν : Fin 4,
          patchFrame4 A.Z (τ, p.2) b μ * g4 (patchPos4 A.Z (τ, p.2)) μ ν *
            patchCovDerivFrame4 g4 A.Z (τ, p.2) i a ν)
        (dotProduct (patchFrame4 A.Z p b)
          ((g4 q).mulVec (fun ν =>
            ∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4,
              riemann4 g4 q ν β α σ *
                patchFrame4 A.Z p 0 α * patchFrame4 A.Z p a β * patchVarVec4 A.Z p i σ))) p.1 := by
      have hd_raw : HasDerivAt
          (fun τ => ∑ μ : Fin 4, ∑ ν : Fin 4,
            patchFrame4 A.Z (τ, p.2) b μ * g4 (patchPos4 A.Z (τ, p.2)) μ ν *
              patchCovDerivFrame4 g4 A.Z (τ, p.2) i a ν)
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            (((- ∑ α : Fin 4, ∑ β : Fin 4,
                  christoffel4 g4 q μ α β * patchFrame4 A.Z p 0 α * patchFrame4 A.Z p b β) *
                g4 q μ ν +
              patchFrame4 A.Z p b μ *
                (∑ α : Fin 4, pderivE4 α (fun r => g4 r μ ν) q * patchFrame4 A.Z p 0 α)) *
              patchCovDerivFrame4 g4 A.Z p i a ν +
             (patchFrame4 A.Z p b μ * g4 q μ ν) *
              ((∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4,
                  riemann4 g4 q ν β α σ *
                    patchFrame4 A.Z p 0 α * patchFrame4 A.Z p a β * patchVarVec4 A.Z p i σ) -
               (∑ α : Fin 4, ∑ σ : Fin 4,
                  christoffel4 g4 q ν α σ *
                    patchFrame4 A.Z p 0 α * patchCovDerivFrame4 g4 A.Z p i a σ)))) p.1 := by
        refine HasDerivAt.fun_sum fun μ _ => HasDerivAt.fun_sum fun ν _ => ?_
        exact ((hfr_s p hp b μ).mul (hg_s μ ν)).mul (hcov_s ν)
      refine hd_raw.congr_deriv ?_
      have hcompat : ∀ α μ ν : Fin 4, pderivE4 α (fun r => g4 r μ ν) q =
          (∑ ρ : Fin 4, g4 q ν ρ * christoffel4 g4 q ρ α μ) +
          (∑ ρ : Fin 4, g4 q μ ρ * christoffel4 g4 q ρ α ν) :=
        fun α μ ν => pderivE4_g4_eq_christoffel4 hU_adm hvac.lorentzian hq_adm α μ ν
      let eb : Fin 4 → ℝ := patchFrame4 A.Z p b
      let U0 : Fin 4 → ℝ := patchFrame4 A.Z p 0
      let W0 : Fin 4 → ℝ := patchCovDerivFrame4 g4 A.Z p i a
      let R0 : Fin 4 → ℝ := fun ν => ∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4,
        riemann4 g4 q ν β α σ *
          patchFrame4 A.Z p 0 α * patchFrame4 A.Z p a β * patchVarVec4 A.Z p i σ
      let Gq : Fin 4 → Fin 4 → ℝ := fun μ ν => g4 q μ ν
      let Gam : Fin 4 → Fin 4 → Fin 4 → ℝ := fun ρ α β => christoffel4 g4 q ρ α β
      change (∑ μ : Fin 4, ∑ ν : Fin 4,
          (((- ∑ α : Fin 4, ∑ β : Fin 4, Gam μ α β * U0 α * eb β) * Gq μ ν +
            eb μ * (∑ α : Fin 4, pderivE4 α (fun r => g4 r μ ν) q * U0 α)) * W0 ν +
           (eb μ * Gq μ ν) * (R0 ν - ∑ α : Fin 4, ∑ σ : Fin 4, Gam ν α σ * U0 α * W0 σ))) =
        dotProduct eb ((g4 q).mulVec R0)
      simp_rw [hcompat]
      have hrhs_R : dotProduct eb ((g4 q).mulVec R0) =
          ∑ μ : Fin 4, ∑ ν : Fin 4, eb μ * Gq μ ν * R0 ν := by
        dsimp only [Gq]
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      rw [hrhs_R]
      have hlhs_eq :
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            (((- ∑ α : Fin 4, ∑ β : Fin 4, Gam μ α β * U0 α * eb β) * Gq μ ν +
              eb μ * (∑ α : Fin 4,
                ((∑ ρ : Fin 4, Gq ν ρ * Gam ρ α μ) + (∑ ρ : Fin 4, Gq μ ρ * Gam ρ α ν)) * U0 α)) *
              W0 ν +
             (eb μ * Gq μ ν) * (R0 ν - ∑ α : Fin 4, ∑ σ : Fin 4, Gam ν α σ * U0 α * W0 σ))) =
          (∑ μ : Fin 4, ∑ ν : Fin 4, eb μ * Gq μ ν * R0 ν) -
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            Gam μ α β * U0 α * eb β * Gq μ ν * W0 ν) +
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ ρ : Fin 4,
            eb μ * Gq ν ρ * Gam ρ α μ * U0 α * W0 ν) +
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ ρ : Fin 4,
            eb μ * Gq μ ρ * Gam ρ α ν * U0 α * W0 ν) -
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4,
            eb μ * Gq μ ν * Gam ν α σ * U0 α * W0 σ) := by
        have hpt : ∀ μ ν : Fin 4,
            (((- ∑ α : Fin 4, ∑ β : Fin 4, Gam μ α β * U0 α * eb β) * Gq μ ν +
              eb μ * (∑ α : Fin 4,
                ((∑ ρ : Fin 4, Gq ν ρ * Gam ρ α μ) + (∑ ρ : Fin 4, Gq μ ρ * Gam ρ α ν)) * U0 α)) *
              W0 ν +
             (eb μ * Gq μ ν) * (R0 ν - ∑ α : Fin 4, ∑ σ : Fin 4, Gam ν α σ * U0 α * W0 σ)) =
            (((eb μ * Gq μ ν * R0 ν -
              ∑ α : Fin 4, ∑ β : Fin 4, Gam μ α β * U0 α * eb β * Gq μ ν * W0 ν) +
              ∑ α : Fin 4, ∑ ρ : Fin 4, eb μ * Gq ν ρ * Gam ρ α μ * U0 α * W0 ν) +
              ∑ α : Fin 4, ∑ ρ : Fin 4, eb μ * Gq μ ρ * Gam ρ α ν * U0 α * W0 ν) -
              ∑ α : Fin 4, ∑ σ : Fin 4, eb μ * Gq μ ν * Gam ν α σ * U0 α * W0 σ := by
          intro μ ν
          simp only [add_mul, mul_add, mul_sub, neg_mul, Finset.sum_mul, Finset.mul_sum,
            Finset.sum_add_distrib]
          have hs2 : (∑ x : Fin 4, ∑ x_1 : Fin 4, eb μ * (Gq ν x_1 * Gam x_1 x μ * U0 x) * W0 ν) =
              ∑ α : Fin 4, ∑ ρ : Fin 4, eb μ * Gq ν ρ * Gam ρ α μ * U0 α * W0 ν :=
            Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ρ _ => by ring
          have hs3 : (∑ x : Fin 4, ∑ x_1 : Fin 4, eb μ * (Gq μ x_1 * Gam x_1 x ν * U0 x) * W0 ν) =
              ∑ α : Fin 4, ∑ ρ : Fin 4, eb μ * Gq μ ρ * Gam ρ α ν * U0 α * W0 ν :=
            Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ρ _ => by ring
          have hs4 : (∑ x : Fin 4, ∑ x_1 : Fin 4, eb μ * Gq μ ν * (Gam ν x x_1 * U0 x * W0 x_1)) =
              ∑ α : Fin 4, ∑ σ : Fin 4, eb μ * Gq μ ν * Gam ν α σ * U0 α * W0 σ :=
            Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun σ _ => by ring
          rw [hs2, hs3, hs4]; ring
        simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hcancel1 :
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ ρ : Fin 4,
            eb μ * Gq ν ρ * Gam ρ α μ * U0 α * W0 ν) =
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            Gam μ α β * U0 α * eb β * Gq μ ν * W0 ν) := by
        calc (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ ρ : Fin 4,
                eb μ * Gq ν ρ * Gam ρ α μ * U0 α * W0 ν)
            = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ α : Fin 4,
                eb μ * Gq ν ρ * Gam ρ α μ * U0 α * W0 ν :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
                eb μ * Gq ν ρ * Gam ρ α μ * U0 α * W0 ν :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
                eb μ * Gq ν ρ * Gam ρ α μ * U0 α * W0 ν := Finset.sum_comm
          _ = ∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ μ : Fin 4, ∑ α : Fin 4,
                eb μ * Gq ν ρ * Gam ρ α μ * U0 α * W0 ν :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ μ : Fin 4,
                Gam ρ α μ * U0 α * eb μ * Gq ρ ν * W0 ν := by
              refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun ν _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun μ _ => ?_
              have h1 : Gq ν ρ = Gq ρ ν := hsym_q ν ρ
              rw [h1]; ring
      have hcancel2 :
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ ρ : Fin 4,
            eb μ * Gq μ ρ * Gam ρ α ν * U0 α * W0 ν) =
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4,
            eb μ * Gq μ ν * Gam ν α σ * U0 α * W0 σ) := by
        refine Finset.sum_congr rfl fun μ _ => ?_
        calc (∑ ν : Fin 4, ∑ α : Fin 4, ∑ ρ : Fin 4,
                eb μ * Gq μ ρ * Gam ρ α ν * U0 α * W0 ν)
            = ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ α : Fin 4,
                eb μ * Gq μ ρ * Gam ρ α ν * U0 α * W0 ν :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
                eb μ * Gq μ ρ * Gam ρ α ν * U0 α * W0 ν := Finset.sum_comm
          _ = ∑ ρ : Fin 4, ∑ α : Fin 4, ∑ ν : Fin 4,
                eb μ * Gq μ ρ * Gam ρ α ν * U0 α * W0 ν :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hlhs_eq, hcancel1, hcancel2]; ring
    have hd_ω : HasDerivAt (fun τ => patchFrameConn3 g4 A.Z i a b (τ, p.2))
        (η_b * dotProduct (patchFrame4 A.Z p b)
          ((g4 q).mulVec (fun ν =>
            ∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4,
              riemann4 g4 q ν β α σ *
                patchFrame4 A.Z p 0 α * patchFrame4 A.Z p a β * patchVarVec4 A.Z p i σ))) p.1 := by
      rw [hω_fn]; exact hd_inner.const_mul η_b
    rw [show pderivS (patchFrameConn3 g4 A.Z i a b) p = _ from hd_ω.deriv, hη_eq p]
    refine congrArg (η_b * ·) ?_
    simp_rw [hvar_decomp p hp i, hcurv0_eq]
    dsimp only [riemannCov4, dotProduct, Matrix.mulVec, q]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    calc (∑ τ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4, ∑ D : Fin 3,
            patchFrame4 A.Z p b τ *
              (g4 (patchPos4 A.Z p) τ ν *
                (riemann4 g4 (patchPos4 A.Z p) ν β α σ *
                  patchFrame4 A.Z p 0 α * patchFrame4 A.Z p a β *
                  (patchJacobiJ3 g4 A.Z p D i * patchFrame4 A.Z p (spatialIdx4 D) σ))))
        = ∑ D : Fin 3, ∑ τ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4,
            patchFrame4 A.Z p b τ *
              (g4 (patchPos4 A.Z p) τ ν *
                (riemann4 g4 (patchPos4 A.Z p) ν β α σ *
                  patchFrame4 A.Z p 0 α * patchFrame4 A.Z p a β *
                  (patchJacobiJ3 g4 A.Z p D i * patchFrame4 A.Z p (spatialIdx4 D) σ))) := by
          refine (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
          refine (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
          refine (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
          refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
      _ = ∑ D : Fin 3, patchJacobiJ3 g4 A.Z p D i *
            ∑ τ : Fin 4, ∑ β : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ν : Fin 4,
              g4 (patchPos4 A.Z p) τ ν * riemann4 g4 (patchPos4 A.Z p) ν β α σ *
                patchFrame4 A.Z p b τ * patchFrame4 A.Z p a β *
                patchFrame4 A.Z p 0 α * patchFrame4 A.Z p (spatialIdx4 D) σ := by
          refine Finset.sum_congr rfl fun D _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [Finset.mul_sum]
          refine (Finset.sum_comm).trans ?_
          refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
          refine (Finset.sum_comm).trans ?_
          refine (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ν _ => by ring
      _ = _ := by
          refine Finset.sum_congr rfl fun D _ => ?_
          simp only [Finset.mul_sum]
  -- 4. `∂_s (F_{k, K}) = F_{k + 1, Fin.cons 0 K}` via `hasDerivAt_genFrameTransform4_along_curve`.
  have hF_s : ∀ p ∈ A.𝒟_open, ∀ k : ℕ, ∀ K : Fin ((k + 2) + 2) → Fin 4,
      pderivS (patchCurvFrameScalar4 g4 A.Z k K) p =
        patchCurvFrameScalar4 g4 A.Z (k + 1) (Fin.cons 0 K) p := by
    intro p hp k K
    have hE_s : ∀ μ c : Fin 4,
        HasDerivAt (fun τ => patchFrame4 A.Z (τ, p.2) c μ)
          ((∑ b : Fin 4, (0 : ℝ) * patchFrame4 A.Z p b μ) -
            ∑ lam : Fin 4, ∑ ν : Fin 4,
              christoffel4 g4 (patchPos4 A.Z p) μ lam ν *
                patchFrame4 A.Z p 0 lam * patchFrame4 A.Z p c ν) p.1 := by
      intro μ c
      simpa only [zero_mul, Finset.sum_const_zero, zero_sub] using hfr_s p hp c μ
    have hd := hasDerivAt_genFrameTransform4_along_curve
      (g4 := g4) hU_adm (γ := fun τ => patchPos4 A.Z (τ, p.2)) (t₀ := p.1)
      (hZ_adm (p.1, p.2) (by simpa using hp))
      (by simpa using hpos_s p hp)
      (E_fr := fun τ μ c => patchFrame4 A.Z (τ, p.2) c μ)
      (Ω := fun _ _ => (0 : ℝ))
      (by simpa using hE_s)
      (T := iteratedCovRiemannGen4 g4 k)
      (fun I => (hFk_adm k I).of_le (by simp)) K
    change HasDerivAt (fun τ => patchCurvFrameScalar4 g4 A.Z k K (τ, p.2)) _ p.1 at hd
    rw [show pderivS (patchCurvFrameScalar4 g4 A.Z k K) p = _ from hd.deriv]
    simp only [Prod.mk.eta, zero_mul, Finset.sum_const_zero, add_zero]
    dsimp only [patchCurvFrameScalar4, iteratedCovRiemannGen4]
    rw [genFrameTransform4_cons]
  -- 5. `∂_{y^i} (F_{k, K})` via `hasDerivAt_genFrameTransform4_along_curve` along `t ↦ p.2 + t • e_i`.
  have hF_y : ∀ p ∈ A.𝒟_open, ∀ i : Fin 3, ∀ k : ℕ, ∀ K : Fin ((k + 2) + 2) → Fin 4,
      pderivY3 i (patchCurvFrameScalar4 g4 A.Z k K) p =
        (∑ D : Fin 3, patchJacobiJ3 g4 A.Z p D i *
          patchCurvFrameScalar4 g4 A.Z (k + 1) (Fin.cons (spatialIdx4 D) K) p) +
        (∑ m : Fin ((k + 2) + 2), ∑ b : Fin 4,
          patchFrameConn3 g4 A.Z i (K m) b p *
            patchCurvFrameScalar4 g4 A.Z k (Function.update K m b) p) := by
    intro p hp i k K
    have hpos_line : HasDerivAt
        (fun t : ℝ => patchPos4 A.Z (p.1, p.2 + t • basisVec3 i))
        (∑ lam : Fin 4, (patchVarVec4 A.Z p i lam) • basisE4 lam) 0 := by
      have hdiff : DifferentiableAt ℝ (patchPos4 A.Z) p :=
        (hpos_cd.contDiffAt (A.h𝒟_open.mem_nhds hp)).differentiableAt (by simp)
      have hdiff_eta : DifferentiableAt ℝ (patchPos4 A.Z) (p.1, p.2) :=
        (hpos_cd.contDiffAt (A.h𝒟_open.mem_nhds (by simpa using hp))).differentiableAt (by simp)
      have hfd : HasFDerivAt (fun z : Vec3 => patchPos4 A.Z (p.1, z))
          ((fderiv ℝ (patchPos4 A.Z) (p.1, p.2)).comp (ContinuousLinearMap.inr ℝ ℝ Vec3)) p.2 :=
        show HasFDerivAt ((patchPos4 A.Z) ∘ Prod.mk p.1) _ p.2 from
          HasFDerivAt.comp p.2 hdiff_eta.hasFDerivAt (hasFDerivAt_prodMk_right p.1 p.2)
      have hline := hasDerivAt_line_of_hasFDerivAt (v := basisVec3 i) hfd
      have hval : ((fderiv ℝ (patchPos4 A.Z) (p.1, p.2)).comp (ContinuousLinearMap.inr ℝ ℝ Vec3))
          (basisVec3 i) = ∑ lam : Fin 4, (patchVarVec4 A.Z p i lam) • basisE4 lam := by
        rw [Prod.mk.eta]
        apply PiLp.ext
        intro σ
        rw [piLp_sum_apply, Finset.sum_eq_single σ]
        · simp only [PiLp.smul_apply, basisE4_apply_eq, ↓reduceIte, smul_eq_mul, mul_one]
          have h1 := (contDiffOn_spatial_fderiv3_top A.h𝒟_open
            ((coordCLM4 σ).contDiff.comp_contDiffOn hpos_cd) (basisVec3 i)).1 p hp
          have h2 := DFunLike.congr_fun
            (((coordCLM4 σ).hasFDerivAt.comp p hdiff.hasFDerivAt).fderiv) (0, basisVec3 i)
          dsimp only [patchVarVec4]
          exact (h1.trans h2).symm
        · intro τ _ hne; simp [PiLp.smul_apply, Ne.symm hne]
        · intro h; exact (h (Finset.mem_univ σ)).elim
      rwa [hval] at hline
    have hE_line : ∀ μ c : Fin 4,
        HasDerivAt (fun t : ℝ => patchFrame4 A.Z (p.1, p.2 + t • basisVec3 i) c μ)
          ((∑ b : Fin 4, patchFrameConn3 g4 A.Z i c b p * patchFrame4 A.Z p b μ) -
            ∑ lam : Fin 4, ∑ ν : Fin 4,
              christoffel4 g4 (patchPos4 A.Z p) μ lam ν *
                patchVarVec4 A.Z p i lam * patchFrame4 A.Z p c ν) 0 := by
      intro μ c
      have hline := (contDiffOn_pderivY3_top A.h𝒟_open (hfr_cd c μ) i).1 p hp
      refine hline.congr_deriv ?_
      have hdc := hcov_decomp p hp i c μ
      dsimp only [patchCovDerivFrame4] at hdc
      linarith only [hdc]
    have hd := hasDerivAt_genFrameTransform4_along_curve
      (g4 := g4) hU_adm
      (γ := fun t : ℝ => patchPos4 A.Z (p.1, p.2 + t • basisVec3 i)) (t₀ := 0)
      (by
        simp only [zero_smul, add_zero, Prod.mk.eta]
        exact hZ_adm p hp)
      hpos_line
      (E_fr := fun t μ c => patchFrame4 A.Z (p.1, p.2 + t • basisVec3 i) c μ)
      (Ω := fun c b => patchFrameConn3 g4 A.Z i c b p)
      (by simpa only [zero_smul, add_zero, Prod.mk.eta] using hE_line)
      (T := iteratedCovRiemannGen4 g4 k)
      (fun I => (hFk_adm k I).of_le (by simp)) K
    simp only [zero_smul, add_zero, Prod.mk.eta] at hd
    have hline_F := (contDiffOn_pderivY3_top A.h𝒟_open (hF_cd k K) i).1 p hp
    rw [hline_F.unique hd]
    refine congrArg₂ (· + ·) ?_ rfl
    simp_rw [hvar_decomp p hp i]
    calc (∑ lam : Fin 4,
            (∑ D : Fin 3, patchJacobiJ3 g4 A.Z p D i * patchFrame4 A.Z p (spatialIdx4 D) lam) *
              genFrameTransform4 (fun μ a => patchFrame4 A.Z p a μ)
                (fun J => covDerivGen4 g4 (iteratedCovRiemannGen4 g4 k)
                  (patchPos4 A.Z p) (Fin.cons lam J)) K)
        = ∑ D : Fin 3, patchJacobiJ3 g4 A.Z p D i *
            ∑ lam : Fin 4, patchFrame4 A.Z p (spatialIdx4 D) lam *
              genFrameTransform4 (fun μ a => patchFrame4 A.Z p a μ)
                (fun J => covDerivGen4 g4 (iteratedCovRiemannGen4 g4 k)
                  (patchPos4 A.Z p) (Fin.cons lam J)) K := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun lam _ => by ring
      _ = ∑ D : Fin 3, patchJacobiJ3 g4 A.Z p D i *
            patchCurvFrameScalar4 g4 A.Z (k + 1) (Fin.cons (spatialIdx4 D) K) p := by
          refine Finset.sum_congr rfl fun D _ => congrArg (patchJacobiJ3 g4 A.Z p D i * ·) ?_
          dsimp only [patchCurvFrameScalar4, iteratedCovRiemannGen4]
          rw [genFrameTransform4_cons]
  exact ⟨hω_cd, hF_cd, hcov_decomp, htidal_eq, hω_s, hF_s, hF_y⟩


/-! ### 4B.3. Triangular All-Order `(F, J, K, ω)` Spatial Induction and Mixed Time-Space Metric Bounds -/

/-- Mid-radius open-top synchronous subgraph
`patchSubgraphMid = {(s, y) | y ∈ closedBall 0 ρ_mid ∧ 0 ≤ s ∧ s < L(y)}`. -/
def patchSubgraphMid (R : ℝ) (𝒟_open : Set (ℝ × Vec3)) (Z : ℝ × Vec3 → State20)
    (ρ_mid : ℝ) : Set (ℝ × Vec3) :=
  {p : ℝ × Vec3 | p.2 ∈ Metric.closedBall (0 : Vec3) ρ_mid ∧
    0 ≤ p.1 ∧ p.1 < patchStopTime R 𝒟_open Z p.2}

/-- Mid-radius closed-top synchronous subgraph
`patchClosedSubgraphMid = {(s, y) | y ∈ closedBall 0 ρ_mid ∧ 0 ≤ s ∧ s ≤ L(y)}`. -/
def patchClosedSubgraphMid (R : ℝ) (𝒟_open : Set (ℝ × Vec3)) (Z : ℝ × Vec3 → State20)
    (ρ_mid : ℝ) : Set (ℝ × Vec3) :=
  {p : ℝ × Vec3 | p.2 ∈ Metric.closedBall (0 : Vec3) ρ_mid ∧
    0 ≤ p.1 ∧ p.1 ≤ patchStopTime R 𝒟_open Z p.2}

lemma exists_uniform_bound_on_list {α : Type*} (L : List α) {P : α → ℝ → Prop}
    (hmono : ∀ x ∈ L, ∀ {b₁ b₂ : ℝ}, b₁ ≤ b₂ → P x b₁ → P x b₂)
    (hex : ∀ x ∈ L, ∃ b : ℝ, 0 ≤ b ∧ P x b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ L, P x B := by
  induction L with
  | nil => exact ⟨0, le_rfl, fun _ hx => by cases hx⟩
  | cons a L ih =>
      obtain ⟨ba, hba_nn, hPa⟩ := hex a List.mem_cons_self
      obtain ⟨bL, hbL_nn, hPL⟩ := ih
        (fun x hx => hmono x (List.mem_cons_of_mem a hx))
        (fun x hx => hex x (List.mem_cons_of_mem a hx))
      refine ⟨max ba bL, le_max_of_le_left hba_nn, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with hx_eq | hxL
      · rw [hx_eq]; exact hmono a List.mem_cons_self (le_max_left _ _) hPa
      · exact hmono x (List.mem_cons_of_mem a hxL) (le_max_right _ _) (hPL x hxL)

lemma exists_uniform_bound_on_finset {ι : Type*} (s : Finset ι) {P : ι → ℝ → Prop}
    (hmono : ∀ x ∈ s, ∀ {b₁ b₂ : ℝ}, b₁ ≤ b₂ → P x b₁ → P x b₂)
    (hex : ∀ x ∈ s, ∃ b : ℝ, 0 ≤ b ∧ P x b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ s, P x B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, fun _ hx => by simp at hx⟩
  | @insert a s ha ih =>
      obtain ⟨ba, hba_nn, hPa⟩ := hex a (Finset.mem_insert_self a s)
      obtain ⟨bs, hbs_nn, hPs⟩ := ih
        (fun x hx => hmono x (Finset.mem_insert_of_mem hx))
        (fun x hx => hex x (Finset.mem_insert_of_mem hx))
      refine ⟨max ba bs, le_max_of_le_left hba_nn, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with hx_eq | hxs
      · rw [hx_eq]; exact hmono a (Finset.mem_insert_self a s) (le_max_left _ _) hPa
      · exact hmono x (Finset.mem_insert_of_mem hxs) (le_max_right _ _) (hPs x hxs)

lemma continuousOn_finset_sum_real {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {S : Set X} {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : X => (0 : ℝ)) S)
  | @insert a s ha ih =>
      have heq : (fun x => ∑ i ∈ insert a s, f i x) =
          fun x => f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma abs_list_map_sum_le {α : Type*} (L : List α) (f : α → ℝ) {B : ℝ} (_hB : 0 ≤ B)
    (hf : ∀ x ∈ L, |f x| ≤ B) :
    |(L.map f).sum| ≤ (L.length : ℝ) * B := by
  induction L with
  | nil => simp
  | cons a L ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have ha := hf a List.mem_cons_self
      have hL := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
      calc |f a + (L.map f).sum|
          ≤ |f a| + |(L.map f).sum| := abs_add_le _ _
        _ ≤ B + (L.length : ℝ) * B := add_le_add ha hL
        _ = ((L.length : ℝ) + 1) * B := by ring

lemma abs_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) {B : ℝ} (_hB : 0 ≤ B)
    (hf : ∀ x ∈ s, |f x| ≤ B) :
    |∑ x ∈ s, f x| ≤ (s.card : ℝ) * B := by
  calc |∑ x ∈ s, f x|
      ≤ ∑ x ∈ s, |f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ s, B := Finset.sum_le_sum fun x hx => hf x hx
    _ = (s.card : ℝ) * B := by simp

/-- 1D inhomogeneous linear `3 × 3` Jacobi ODE Grönwall bound on `[0, S]` (`0 ≤ S ≤ S_max`) using
the strictly positive Lyapunov energy `1 + ∑_{A, j} (U_{A j}² + V_{A j}²)`. -/
lemma jacobi_inhomog_ray_bound {S S_max B₀ M_R M_src : ℝ}
    (hS_nn : 0 ≤ S) (hS_le : S ≤ S_max)
    (hB₀_nn : 0 ≤ B₀) (hMR_nn : 0 ≤ M_R) (hMsrc_nn : 0 ≤ M_src)
    {U_mat V_mat R_mat Src : ℝ → Fin 3 → Fin 3 → ℝ}
    (hU_cont : ∀ A j : Fin 3, ContinuousOn (fun τ => U_mat τ A j) (Icc 0 S))
    (hV_cont : ∀ A j : Fin 3, ContinuousOn (fun τ => V_mat τ A j) (Icc 0 S))
    (hU_d : ∀ τ ∈ Ioo 0 S, ∀ A j : Fin 3,
      HasDerivAt (fun r => U_mat r A j) (V_mat τ A j) τ)
    (hV_d : ∀ τ ∈ Ioo 0 S, ∀ A j : Fin 3,
      HasDerivAt (fun r => V_mat r A j)
        ((∑ B : Fin 3, R_mat τ A B * U_mat τ B j) + Src τ A j) τ)
    (h0_bd : ∀ A j : Fin 3, |U_mat 0 A j| ≤ B₀ ∧ |V_mat 0 A j| ≤ B₀)
    (hR_bd : ∀ τ ∈ Ioo 0 S, ∀ A B : Fin 3, |R_mat τ A B| ≤ M_R)
    (hSrc_bd : ∀ τ ∈ Ioo 0 S, ∀ A j : Fin 3, |Src τ A j| ≤ M_src) :
    let C_out := Real.sqrt (Real.exp ((2 + 3 * M_R + 9 * M_src ^ 2) * S_max) *
      (1 + 18 * B₀ ^ 2))
    ∀ A j : Fin 3, |U_mat S A j| ≤ C_out ∧ |V_mat S A j| ≤ C_out := by
  intro C_out
  let K_gr : ℝ := 2 + 3 * M_R + 9 * M_src ^ 2
  have hK_nn : 0 ≤ K_gr := by dsimp only [K_gr]; positivity
  let E : ℝ → ℝ := fun τ =>
    1 + ∑ A : Fin 3, ∑ j : Fin 3, ((U_mat τ A j) ^ 2 + (V_mat τ A j) ^ 2)
  let Ψ : ℝ → ℝ := fun τ => Real.exp (-(K_gr * τ)) * E τ
  have hE_cont : ContinuousOn E (Icc 0 S) :=
    continuousOn_const.add (continuousOn_finset_sum_real Finset.univ fun A _ =>
      continuousOn_finset_sum_real Finset.univ fun j _ =>
        ((hU_cont A j).pow 2).add ((hV_cont A j).pow 2))
  have hΨ_cont : ContinuousOn Ψ (Icc 0 S) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul hE_cont
  have hΨ_anti : AntitoneOn Ψ (Icc 0 S) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun τ =>
        Real.exp (-(K_gr * τ)) *
          ((∑ A : Fin 3, ∑ j : Fin 3,
              (2 * U_mat τ A j * V_mat τ A j +
                2 * V_mat τ A j *
                  ((∑ B : Fin 3, R_mat τ A B * U_mat τ B j) + Src τ A j))) -
            K_gr * E τ))
      (convex_Icc 0 S) hΨ_cont ?_ ?_
    · rw [interior_Icc]
      intro τ hτ
      have hdE : HasDerivAt E
          (∑ A : Fin 3, ∑ j : Fin 3,
            (2 * U_mat τ A j * V_mat τ A j +
              2 * V_mat τ A j *
                ((∑ B : Fin 3, R_mat τ A B * U_mat τ B j) + Src τ A j))) τ := by
        have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun A _ =>
          HasDerivAt.fun_sum (u := Finset.univ) fun j _ => by
            have hu := (hU_d τ hτ A j).pow 2
            have hv := (hV_d τ hτ A j).pow 2
            exact hu.add hv
        have hconst := (hasDerivAt_const τ (1 : ℝ)).add hsum
        refine hconst.congr_deriv ?_
        rw [zero_add]
        refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun j _ => ?_
        push_cast; ring
      have hdexp : HasDerivAt (fun r => Real.exp (-(K_gr * r)))
          (Real.exp (-(K_gr * τ)) * (-K_gr)) τ := by
        have hlin : HasDerivAt (fun r => -(K_gr * r)) (-(K_gr * 1)) τ :=
          ((hasDerivAt_id τ).const_mul K_gr).neg
        rw [mul_one] at hlin
        exact hlin.exp
      have hdmul : HasDerivAt Ψ
          (Real.exp (-(K_gr * τ)) *
            ((∑ A : Fin 3, ∑ j : Fin 3,
                (2 * U_mat τ A j * V_mat τ A j +
                  2 * V_mat τ A j *
                    ((∑ B : Fin 3, R_mat τ A B * U_mat τ B j) + Src τ A j))) -
              K_gr * E τ)) τ := by
        convert hdexp.mul hdE using 1
        ring
      exact hdmul.hasDerivWithinAt
    · rw [interior_Icc]
      intro τ hτ
      -- Pointwise Cauchy-Schwarz bounds on `E'(τ) ≤ K_gr * E(τ)`.
      have h1_pt : ∀ A j : Fin 3,
          2 * U_mat τ A j * V_mat τ A j ≤ (U_mat τ A j) ^ 2 + (V_mat τ A j) ^ 2 := by
        intro A j
        have hd : ((U_mat τ A j) ^ 2 + (V_mat τ A j) ^ 2) - 2 * U_mat τ A j * V_mat τ A j =
            (U_mat τ A j - V_mat τ A j) ^ 2 := by ring
        exact sub_nonneg.mp (by rw [hd]; exact sq_nonneg _)
      have h2_pt : ∀ A j B : Fin 3,
          2 * V_mat τ A j * (R_mat τ A B * U_mat τ B j) ≤
            M_R * ((V_mat τ A j) ^ 2 + (U_mat τ B j) ^ 2) := by
        intro A j B
        have habs : 2 * V_mat τ A j * (R_mat τ A B * U_mat τ B j) ≤
            |R_mat τ A B| * (2 * |V_mat τ A j| * |U_mat τ B j|) := by
          calc 2 * V_mat τ A j * (R_mat τ A B * U_mat τ B j)
              ≤ |2 * V_mat τ A j * (R_mat τ A B * U_mat τ B j)| := le_abs_self _
            _ = |R_mat τ A B| * (2 * |V_mat τ A j| * |U_mat τ B j|) := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
                ring
        have hsq_ab : 2 * |V_mat τ A j| * |U_mat τ B j| ≤
            (V_mat τ A j) ^ 2 + (U_mat τ B j) ^ 2 := by
          have hd : ((V_mat τ A j) ^ 2 + (U_mat τ B j) ^ 2) -
              2 * |V_mat τ A j| * |U_mat τ B j| =
              (|V_mat τ A j| - |U_mat τ B j|) ^ 2 := by
            rw [← sq_abs (V_mat τ A j), ← sq_abs (U_mat τ B j)]; ring
          exact sub_nonneg.mp (by rw [hd]; exact sq_nonneg _)
        calc 2 * V_mat τ A j * (R_mat τ A B * U_mat τ B j)
            ≤ |R_mat τ A B| * (2 * |V_mat τ A j| * |U_mat τ B j|) := habs
          _ ≤ M_R * ((V_mat τ A j) ^ 2 + (U_mat τ B j) ^ 2) :=
              mul_le_mul (hR_bd τ hτ A B) hsq_ab (by positivity) hMR_nn
      have h3_pt : ∀ A j : Fin 3,
          2 * V_mat τ A j * Src τ A j ≤ (V_mat τ A j) ^ 2 + M_src ^ 2 := by
        intro A j
        have hd : ((V_mat τ A j) ^ 2 + (Src τ A j) ^ 2) - 2 * V_mat τ A j * Src τ A j =
            (V_mat τ A j - Src τ A j) ^ 2 := by ring
        have hsq_s : (Src τ A j) ^ 2 ≤ M_src ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg hMsrc_nn]; exact hSrc_bd τ hτ A j)
        linarith only [sub_nonneg.mp (by rw [hd]; exact sq_nonneg _), hsq_s]
      have hE'_le :
          (∑ A : Fin 3, ∑ j : Fin 3,
            (2 * U_mat τ A j * V_mat τ A j +
              2 * V_mat τ A j *
                ((∑ B : Fin 3, R_mat τ A B * U_mat τ B j) + Src τ A j))) ≤
          K_gr * E τ := by
        have hsum_le :
            (∑ A : Fin 3, ∑ j : Fin 3,
              (2 * U_mat τ A j * V_mat τ A j +
                2 * V_mat τ A j *
                  ((∑ B : Fin 3, R_mat τ A B * U_mat τ B j) + Src τ A j))) ≤
            ∑ A : Fin 3, ∑ j : Fin 3,
              (((U_mat τ A j) ^ 2 + (V_mat τ A j) ^ 2) +
                (∑ B : Fin 3, M_R * ((V_mat τ A j) ^ 2 + (U_mat τ B j) ^ 2)) +
                ((V_mat τ A j) ^ 2 + M_src ^ 2)) := by
          refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun j _ => ?_
          have hdist : 2 * V_mat τ A j *
              ((∑ B : Fin 3, R_mat τ A B * U_mat τ B j) + Src τ A j) =
              (∑ B : Fin 3, 2 * V_mat τ A j * (R_mat τ A B * U_mat τ B j)) +
                2 * V_mat τ A j * Src τ A j := by
            rw [mul_add, Finset.mul_sum]
          rw [hdist]
          have hB_sum : (∑ B : Fin 3, 2 * V_mat τ A j * (R_mat τ A B * U_mat τ B j)) ≤
              ∑ B : Fin 3, M_R * ((V_mat τ A j) ^ 2 + (U_mat τ B j) ^ 2) :=
            Finset.sum_le_sum fun B _ => h2_pt A j B
          linarith only [h1_pt A j, hB_sum, h3_pt A j]
        let S_uv : ℝ := ∑ A : Fin 3, ∑ j : Fin 3, ((U_mat τ A j) ^ 2 + (V_mat τ A j) ^ 2)
        have hS_nn : 0 ≤ S_uv :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            add_nonneg (sq_nonneg _) (sq_nonneg _)
        have hrhs_alg :
            (∑ A : Fin 3, ∑ j : Fin 3,
              (((U_mat τ A j) ^ 2 + (V_mat τ A j) ^ 2) +
                (∑ B : Fin 3, M_R * ((V_mat τ A j) ^ 2 + (U_mat τ B j) ^ 2)) +
                ((V_mat τ A j) ^ 2 + M_src ^ 2))) ≤
            K_gr * E τ := by
          have hdiff : K_gr * E τ -
              (∑ A : Fin 3, ∑ j : Fin 3,
                (((U_mat τ A j) ^ 2 + (V_mat τ A j) ^ 2) +
                  (∑ B : Fin 3, M_R * ((V_mat τ A j) ^ 2 + (U_mat τ B j) ^ 2)) +
                  ((V_mat τ A j) ^ 2 + M_src ^ 2))) =
              2 + 3 * M_R + (∑ A : Fin 3, ∑ j : Fin 3, (U_mat τ A j) ^ 2) +
                9 * M_src ^ 2 * S_uv := by
            dsimp only [K_gr, E, S_uv]
            simp only [Fin.sum_univ_three]
            ring
          have hU_sq_nn : 0 ≤ ∑ A : Fin 3, ∑ j : Fin 3, (U_mat τ A j) ^ 2 :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          exact sub_nonneg.mp (by rw [hdiff]; positivity)
        exact le_trans hsum_le hrhs_alg
      have hsub_np : (∑ A : Fin 3, ∑ j : Fin 3,
            (2 * U_mat τ A j * V_mat τ A j +
              2 * V_mat τ A j *
                ((∑ B : Fin 3, R_mat τ A B * U_mat τ B j) + Src τ A j))) -
          K_gr * E τ ≤ 0 := sub_nonpos.mpr hE'_le
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hsub_np
  have hcomp_0S : Ψ S ≤ Ψ 0 :=
    hΨ_anti ⟨le_rfl, hS_nn⟩ ⟨hS_nn, le_rfl⟩ hS_nn
  dsimp only [Ψ] at hcomp_0S
  rw [mul_zero, neg_zero, Real.exp_zero, one_mul] at hcomp_0S
  have hE0_le : E 0 ≤ 1 + 18 * B₀ ^ 2 := by
    dsimp only [E]
    have hsum0 : (∑ A : Fin 3, ∑ j : Fin 3, ((U_mat 0 A j) ^ 2 + (V_mat 0 A j) ^ 2)) ≤
        ∑ _A : Fin 3, ∑ _j : Fin 3, (B₀ ^ 2 + B₀ ^ 2) := by
      refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun j _ => ?_
      have hu : (U_mat 0 A j) ^ 2 ≤ B₀ ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg hB₀_nn]; exact (h0_bd A j).1)
      have hv : (V_mat 0 A j) ^ 2 ≤ B₀ ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg hB₀_nn]; exact (h0_bd A j).2)
      exact add_le_add hu hv
    have h18 : (∑ _A : Fin 3, ∑ _j : Fin 3, (B₀ ^ 2 + B₀ ^ 2)) = 18 * B₀ ^ 2 := by
      simp only [Fin.sum_univ_three]; ring
    linarith only [hsum0, h18]
  have hES_le : E S ≤ C_out ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left (le_trans hcomp_0S hE0_le) (Real.exp_pos (K_gr * S)).le
    have hcancel : Real.exp (K_gr * S) * (Real.exp (-(K_gr * S)) * E S) = E S := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [hcancel] at hm
    have hexp_le : Real.exp (K_gr * S) ≤ Real.exp (K_gr * S_max) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hS_le hK_nn)
    have hrhs_le := mul_le_mul_of_nonneg_right hexp_le (by positivity : 0 ≤ 1 + 18 * B₀ ^ 2)
    have hCout_sq : C_out ^ 2 = Real.exp (K_gr * S_max) * (1 + 18 * B₀ ^ 2) :=
      Real.sq_sqrt (mul_nonneg (Real.exp_pos _).le (by positivity))
    rw [hCout_sq]
    exact le_trans hm hrhs_le
  intro A j
  have hC_nn : 0 ≤ C_out := Real.sqrt_nonneg _
  have hpair_le : (U_mat S A j) ^ 2 + (V_mat S A j) ^ 2 ≤ E S := by
    dsimp only [E]
    have hrow : (U_mat S A j) ^ 2 + (V_mat S A j) ^ 2 ≤
        ∑ j' : Fin 3, ((U_mat S A j') ^ 2 + (V_mat S A j') ^ 2) :=
      Finset.single_le_sum (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
        (Finset.mem_univ j)
    have hall : (∑ j' : Fin 3, ((U_mat S A j') ^ 2 + (V_mat S A j') ^ 2)) ≤
        ∑ A' : Fin 3, ∑ j' : Fin 3, ((U_mat S A' j') ^ 2 + (V_mat S A' j') ^ 2) :=
      Finset.single_le_sum
        (fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
        (Finset.mem_univ A)
    linarith only [hrow, hall]
  have hU_sq : (U_mat S A j) ^ 2 ≤ C_out ^ 2 :=
    le_trans (by linarith only [hpair_le, sq_nonneg (V_mat S A j)]) hES_le
  have hV_sq : (V_mat S A j) ^ 2 ≤ C_out ^ 2 :=
    le_trans (by linarith only [hpair_le, sq_nonneg (U_mat S A j)]) hES_le
  exact ⟨abs_le_of_sq_le_sq hU_sq hC_nn, abs_le_of_sq_le_sq hV_sq hC_nn⟩

/-- 1D proper-time ray integration bound from `s = 0` to `s = S ≤ S_max`. -/
lemma ray_bound_of_pderivS_le {O : Set (ℝ × Vec3)} (hO : IsOpen O)
    {f : ℝ × Vec3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O)
    {y : Vec3} {S S_max B₀ M_d : ℝ} (hS_nn : 0 ≤ S) (hS_le : S ≤ S_max) (hMd_nn : 0 ≤ M_d)
    (hseg : ∀ τ ∈ Icc 0 S, (τ, y) ∈ O)
    (h0_bd : |f (0, y)| ≤ B₀)
    (hd_bd : ∀ τ ∈ Ioo 0 S, |pderivS f (τ, y)| ≤ M_d) :
    |f (S, y)| ≤ B₀ + M_d * S_max := by
  have hf_τ_cont : ContinuousOn (fun τ => f (τ, y)) (Icc 0 S) :=
    hf.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hseg
  have hupper : f (S, y) - M_d * S ≤ f (0, y) - M_d * 0 := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun τ => pderivS f (τ, y) - M_d)
      (convex_Icc 0 S) (hf_τ_cont.sub (continuousOn_const.mul continuousOn_id)) ?_ ?_
      ⟨le_rfl, hS_nn⟩ ⟨hS_nn, le_rfl⟩ hS_nn
    · rw [interior_Icc]
      intro τ hτ
      have hd1 := (contDiffOn_pderivS_top hO hf).1 (τ, y) (hseg τ ⟨hτ.1.le, hτ.2.le⟩)
      have hd2 : HasDerivAt (fun r => M_d * r) M_d τ := by
        have h := (hasDerivAt_id τ).const_mul M_d
        rwa [mul_one] at h
      exact (hd1.sub hd2).hasDerivWithinAt
    · rw [interior_Icc]
      intro τ hτ
      linarith only [(abs_le.mp (hd_bd τ hτ)).2]
  have hlower : f (0, y) + M_d * 0 ≤ f (S, y) + M_d * S := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun τ => pderivS f (τ, y) + M_d)
      (convex_Icc 0 S) (hf_τ_cont.add (continuousOn_const.mul continuousOn_id)) ?_ ?_
      ⟨le_rfl, hS_nn⟩ ⟨hS_nn, le_rfl⟩ hS_nn
    · rw [interior_Icc]
      intro τ hτ
      have hd1 := (contDiffOn_pderivS_top hO hf).1 (τ, y) (hseg τ ⟨hτ.1.le, hτ.2.le⟩)
      have hd2 : HasDerivAt (fun r => M_d * r) M_d τ := by
        have h := (hasDerivAt_id τ).const_mul M_d
        rwa [mul_one] at h
      exact (hd1.add hd2).hasDerivWithinAt
    · rw [interior_Icc]
      intro τ hτ
      linarith only [(abs_le.mp (hd_bd τ hτ)).1]
  have hMS : M_d * S ≤ M_d * S_max := mul_le_mul_of_nonneg_left hS_le hMd_nn
  obtain ⟨h0_l, h0_u⟩ := abs_le.mp h0_bd
  exact abs_le.mpr ⟨by linarith only [hlower, h0_l, hMS], by linarith only [hupper, h0_u, hMS]⟩

set_option maxHeartbeats 400000 in
/-- **All-Order `(F, J, K, ω)` Spatial and Mixed Time-Space Synchronous Metric Bounds on
`patchSubgraphMid`**:
For `ρ_mid := (‖y_tip‖ + A.a) / 2` (`y_tip ∈ ball 0 A.a`), every spatial multi-index `α` and every
proper-time order `m : ℕ` satisfy uniform bounds on
`iterTimeDeriv m (iterSpatialDeriv3 α (fun q => patchSyncMetric3 g4 A.Z q i j))` across
`patchSubgraphMid R A.𝒟_open A.Z ρ_mid`. -/
theorem all_order_syncMetric_mixed_bounds_mid {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4)
    {y_tip : Vec3} (hy_tip : y_tip ∈ Metric.ball (0 : Vec3) A.a)
    (htip_tend0 : Filter.Tendsto (fun s => patchPos4 A.Z (s, y_tip))
      (nhdsWithin (patchStopTime R A.𝒟_open A.Z y_tip)
        (Iio (patchStopTime R A.𝒟_open A.Z y_tip)))
      (nhds (0 : SpacetimePt4)))
    (hoff_tip_lat : ∀ y ∈ Metric.ball (0 : Vec3) A.a, y ≠ y_tip →
      (patchStopTime R A.𝒟_open A.Z y, y) ∈ A.𝒟_open ∧
      patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y) ∈ shrinkingCone4 R ∧
      ‖spatialPart4 (patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y))‖ =
        -(patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y)) 0) :
    let g4 := dev.pullbackMetric Φ
    let ρ_mid : ℝ := (‖y_tip‖ + A.a) / 2
    let 𝒟_sub := patchSubgraphMid R A.𝒟_open A.Z ρ_mid
    (‖y_tip‖ < ρ_mid ∧ ρ_mid < A.a) ∧
    (∀ p ∈ 𝒟_sub, p ∈ A.𝒟_open ∧ ∀ τ ∈ Icc 0 p.1, (τ, p.2) ∈ 𝒟_sub ∧ (τ, p.2) ∈ A.𝒟_open) ∧
    (∀ (i j : Fin 3) (m : ℕ) (α : List (Fin 3)),
      ContDiffOn ℝ (⊤ : ℕ∞)
        (iterTimeDeriv m (iterSpatialDeriv3 α (fun q => patchSyncMetric3 g4 A.Z q i j)))
        A.𝒟_open ∧
      ∃ B : ℝ, 0 ≤ B ∧
        ∀ p ∈ 𝒟_sub,
          |iterTimeDeriv m (iterSpatialDeriv3 α
            (fun q => patchSyncMetric3 g4 A.Z q i j)) p| ≤ B) := by
  intro g4 ρ_mid 𝒟_sub
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hy_tip_lt : ‖y_tip‖ < A.a := by simpa [Metric.mem_ball, dist_zero_right] using hy_tip
  have hρ_bounds : ‖y_tip‖ < ρ_mid ∧ ρ_mid < A.a := by
    dsimp only [ρ_mid]; constructor <;> linarith only [hy_tip_lt]
  have hρ_nn : 0 ≤ ρ_mid := le_trans (norm_nonneg _) hρ_bounds.1.le
  have hZ_adm : ∀ p ∈ A.𝒟_open,
      state20Pos (A.Z p) ∈ windowAdmOpen4 W.toShrinkingVacuumEndWindow4 :=
    fun p hp => (A.hZ_star p hp).2.1
  obtain ⟨_, _, _, _, hJ_cd, hK_cd, _, hsync_cd, _⟩ :=
    patch_smoothness_and_initial dev W.toShrinkingVacuumEndWindow4 A.a
      A.h𝒟_open A.hZ_cd A.hZ_zero hZ_adm
  obtain ⟨_, _, _, _, hsync_eq, hJ_s_hd, hK_s_hd⟩ :=
    patch_gauss_and_jacobi_ode dev W.toShrinkingVacuumEndWindow4 A.a
      A.h𝒟_open A.hZ_cd A.hZ_zero A.hZ_star A.hZ_ode A.hZ_orth
  obtain ⟨hbasic, _, hint_ball, _, _, _⟩ :=
    patchStopTime_props_and_open_domain dev hΛ W A
  obtain ⟨hsemi_sub_D, _, _, _, _, _, _, _, _, _⟩ :=
    patchSemiInv4_and_normalVec_props dev hR hΛ W A htip_tend0 hoff_tip_lat
  obtain ⟨hω_cd, hF_cd, _, htidal_eq, hω_s, hF_s, hF_y⟩ :=
    patch_frameConn_and_curvScalar_system dev W A
  -- Geometry of `𝒟_sub`: every `y ∈ closedBall 0 ρ_mid` lies in `ball 0 A.a`, `(0, y) ∈ A.𝒟_open`,
  -- and `𝒟_sub ⊆ A.𝒟_open` is downward closed in `s`.
  have hy_sub_ball : ∀ y ∈ Metric.closedBall (0 : Vec3) ρ_mid,
      y ∈ Metric.ball (0 : Vec3) A.a := fun y hy => by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hy) hρ_bounds.2
  have h0_mem_D : ∀ y ∈ Metric.closedBall (0 : Vec3) ρ_mid, ((0 : ℝ), y) ∈ A.𝒟_open :=
    fun y hy => (A.hZ_zero y (A.hball_Y y (Metric.ball_subset_closedBall (hy_sub_ball y hy)))).1
  have hsub_in_D : ∀ p ∈ 𝒟_sub, p ∈ A.𝒟_open := by
    intro p hp
    rcases eq_or_lt_of_le hp.2.1 with hs0 | hs_pos
    · have hp_eq : p = (0, p.2) := Prod.ext hs0.symm rfl
      rw [hp_eq]; exact h0_mem_D p.2 hp.1
    · exact hsemi_sub_D ⟨hs_pos, hy_sub_ball p.2 hp.1, Or.inl hp.2.2⟩
  have hsub_props : ∀ p ∈ 𝒟_sub,
      p ∈ A.𝒟_open ∧ ∀ τ ∈ Icc 0 p.1, (τ, p.2) ∈ 𝒟_sub ∧ (τ, p.2) ∈ A.𝒟_open := by
    intro p hp
    refine ⟨hsub_in_D p hp, fun τ hτ => ?_⟩
    have hτ_sub : (τ, p.2) ∈ 𝒟_sub := ⟨hp.1, hτ.1, lt_of_le_of_lt hτ.2 hp.2.2⟩
    exact ⟨hτ_sub, hsub_in_D (τ, p.2) hτ_sub⟩
  have hL_le_Λa : ∀ y ∈ Metric.closedBall (0 : Vec3) ρ_mid,
      patchStopTime R A.𝒟_open A.Z y ≤ Λ * A.a := fun y hy =>
    (hbasic y (Metric.ball_subset_closedBall (hy_sub_ball y hy))).2.2.2.2
  -- Compact initial slice bound helper on `{0} ×ˢ closedBall 0 ρ_mid`.
  have hinit_bd : ∀ {f : ℝ × Vec3 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) f A.𝒟_open →
      ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ y ∈ Metric.closedBall (0 : Vec3) ρ_mid, |f (0, y)| ≤ B₀ := by
    intro f hf
    let K₀ : Set (ℝ × Vec3) := ({0} : Set ℝ) ×ˢ Metric.closedBall (0 : Vec3) ρ_mid
    have hK₀_cpt : IsCompact K₀ := isCompact_singleton.prod (isCompact_closedBall 0 ρ_mid)
    have hK₀_ne : K₀.Nonempty := ⟨(0, 0), Set.mem_singleton 0, Metric.mem_closedBall_self hρ_nn⟩
    have hK₀_sub : K₀ ⊆ A.𝒟_open := by
      rintro ⟨s, y⟩ ⟨hs, hy⟩
      change s ∈ ({0} : Set ℝ) at hs
      change y ∈ Metric.closedBall (0 : Vec3) ρ_mid at hy
      rw [Set.mem_singleton_iff.mp hs]
      exact h0_mem_D y hy
    have habs_cont : ContinuousOn (fun p => |f p|) K₀ :=
      continuous_abs.comp_continuousOn (hf.continuousOn.mono hK₀_sub)
    obtain ⟨p_max, hp_max, hmax⟩ := hK₀_cpt.exists_isMaxOn hK₀_ne habs_cont
    refine ⟨|f p_max|, abs_nonneg _, fun y hy => ?_⟩
    exact hmax ⟨Set.mem_singleton 0, hy⟩
  -- Pointwise `s`-derivatives of `J` and `K` on `A.𝒟_open`.
  have hJ_pderivS : ∀ p ∈ A.𝒟_open, ∀ A_idx j : Fin 3,
      pderivS (fun q => patchJacobiJ3 g4 A.Z q A_idx j) p =
        patchJacobiK3 g4 A.Z p A_idx j :=
    fun p hp A_idx j => (hJ_s_hd p hp A_idx j).deriv
  have hK_pderivS : ∀ p ∈ A.𝒟_open, ∀ A_idx j : Fin 3,
      pderivS (fun q => patchJacobiK3 g4 A.Z q A_idx j) p =
        ∑ B : Fin 3,
          patchCurvFrameScalar4 g4 A.Z 0 ![spatialIdx4 A_idx, 0, 0, spatialIdx4 B] p *
            patchJacobiJ3 g4 A.Z p B j := by
    intro p hp A_idx j
    have hd : pderivS (fun q => patchJacobiK3 g4 A.Z q A_idx j) p =
        (patchTidalR3 g4 A.Z p * patchJacobiJ3 g4 A.Z p) A_idx j :=
      (hK_s_hd p hp A_idx j).deriv
    rw [hd, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun B _ => by rw [htidal_eq p hp A_idx B]
  -- Base `n = 0` bound on `F_{k, K}` across `𝒟_sub`.
  have hF_base0 : ∀ k : ℕ, ∃ M_k : ℝ, 0 ≤ M_k ∧
      ∀ p ∈ 𝒟_sub, ∀ K : Fin ((k + 2) + 2) → Fin 4,
        |patchCurvFrameScalar4 g4 A.Z k K p| ≤ M_k := by
    intro k
    obtain ⟨M_semi, hMs_nn, _, hsemi_bd⟩ :=
      all_order_curvUNorm4_bounded dev hR hΛ W A htip_tend0 hoff_tip_lat k
    obtain ⟨B₀_all, hB₀_nn, hB₀_K⟩ :=
      exists_uniform_bound_on_finset (Finset.univ : Finset (Fin ((k + 2) + 2) → Fin 4))
        (P := fun K b => ∀ y ∈ Metric.closedBall (0 : Vec3) ρ_mid,
          |patchCurvFrameScalar4 g4 A.Z k K (0, y)| ≤ b)
        (fun _ _ _ _ hle hP y hy => le_trans (hP y hy) hle)
        (fun K _ => hinit_bd (hF_cd k K))
    refine ⟨max M_semi B₀_all, le_max_of_le_left hMs_nn, fun p hp K => ?_⟩
    rcases eq_or_lt_of_le hp.2.1 with hs0 | hs_pos
    · have hp_eq : p = (0, p.2) := Prod.ext hs0.symm rfl
      rw [hp_eq]
      exact le_trans (hB₀_K K (Finset.mem_univ K) p.2 hp.1) (le_max_right _ _)
    · exact le_trans
        (hsemi_bd p ⟨hs_pos, hy_sub_ball p.2 hp.1, Or.inl hp.2.2⟩ K)
        (le_max_left _ _)
  -- Reusable `(J, K)` step at any fixed `α_full` once `F_0` is bounded through `|α_full|` and
  -- `J` is bounded strictly below `|α_full|`.
  have hJK_step_at : ∀ (α_full : List (Fin 3)),
      (∀ β : List (Fin 3), β.length ≤ α_full.length →
        ∃ B_F0 : ℝ, 0 ≤ B_F0 ∧
          ∀ p ∈ 𝒟_sub, ∀ K : Fin ((0 + 2) + 2) → Fin 4,
            |iterSpatialDeriv3 β (patchCurvFrameScalar4 g4 A.Z 0 K) p| ≤ B_F0) →
      (∀ γ : List (Fin 3), γ.length < α_full.length →
        ∃ B_J : ℝ, 0 ≤ B_J ∧
          ∀ p ∈ 𝒟_sub, ∀ A_idx j : Fin 3,
            |iterSpatialDeriv3 γ (fun q => patchJacobiJ3 g4 A.Z q A_idx j) p| ≤ B_J) →
      ∃ B_JK : ℝ, 0 ≤ B_JK ∧
        ∀ p ∈ 𝒟_sub, ∀ A_idx j : Fin 3,
          |iterSpatialDeriv3 α_full (fun q => patchJacobiJ3 g4 A.Z q A_idx j) p| ≤ B_JK ∧
          |iterSpatialDeriv3 α_full (fun q => patchJacobiK3 g4 A.Z q A_idx j) p| ≤ B_JK := by
    intro α_full hF0_upto hJ_lt
    obtain ⟨M_R, hMR_nn, hR0_bd⟩ := hF0_upto [] (Nat.zero_le _)
    -- Uniform initial slice bound `B₀` across all `A_idx, j : Fin 3`.
    obtain ⟨B₀, hB₀_nn, hB₀_all⟩ :=
      exists_uniform_bound_on_finset (Finset.univ : Finset (Fin 3 × Fin 3))
        (P := fun x b => ∀ y ∈ Metric.closedBall (0 : Vec3) ρ_mid,
          |iterSpatialDeriv3 α_full (fun q => patchJacobiJ3 g4 A.Z q x.1 x.2) (0, y)| ≤ b ∧
          |iterSpatialDeriv3 α_full (fun q => patchJacobiK3 g4 A.Z q x.1 x.2) (0, y)| ≤ b)
        (fun _ _ _ _ hle hP y hy => ⟨le_trans (hP y hy).1 hle, le_trans (hP y hy).2 hle⟩)
        (fun x _ => by
          obtain ⟨b1, hb1_nn, h1⟩ :=
            hinit_bd (contDiffOn_iterSpatialDeriv3_top A.h𝒟_open α_full (hJ_cd x.1 x.2))
          obtain ⟨b2, _, h2⟩ :=
            hinit_bd (contDiffOn_iterSpatialDeriv3_top A.h𝒟_open α_full (hK_cd x.1 x.2))
          exact ⟨max b1 b2, le_max_of_le_left hb1_nn, fun y hy =>
            ⟨le_trans (h1 y hy) (le_max_left _ _), le_trans (h2 y hy) (le_max_right _ _)⟩⟩)
    -- Uniform bound on all lower-order split products `(β, γ) ∈ restSplits α_full`.
    obtain ⟨B_sp, hBsp_nn, hBsp_all⟩ :=
      exists_uniform_bound_on_list (restSplits α_full)
        (P := fun sp b => ∀ p ∈ 𝒟_sub, ∀ A_idx B_idx j : Fin 3,
          |iterSpatialDeriv3 sp.1
              (patchCurvFrameScalar4 g4 A.Z 0 ![spatialIdx4 A_idx, 0, 0, spatialIdx4 B_idx]) p *
            iterSpatialDeriv3 sp.2 (fun q => patchJacobiJ3 g4 A.Z q B_idx j) p| ≤ b)
        (fun _ _ _ _ hle hP p hp A_idx B_idx j => le_trans (hP p hp A_idx B_idx j) hle)
        (fun sp hsp => by
          obtain ⟨hlen1, hlen2⟩ := restSplits_lengths α_full sp hsp
          obtain ⟨bF, hbF_nn, hF_sp⟩ := hF0_upto sp.1 hlen1
          obtain ⟨bJ, hbJ_nn, hJ_sp⟩ := hJ_lt sp.2 hlen2
          refine ⟨bF * bJ, mul_nonneg hbF_nn hbJ_nn, fun p hp A_idx B_idx j => ?_⟩
          rw [abs_mul]
          exact mul_le_mul (hF_sp p hp _) (hJ_sp p hp B_idx j) (abs_nonneg _) hbF_nn)
    let M_src : ℝ := 3 * (((restSplits α_full).length : ℝ) * B_sp)
    have hMsrc_nn : 0 ≤ M_src := by dsimp only [M_src]; positivity
    let S_max : ℝ := Λ * A.a
    let C_out : ℝ := Real.sqrt (Real.exp ((2 + 3 * M_R + 9 * M_src ^ 2) * S_max) *
      (1 + 18 * B₀ ^ 2))
    refine ⟨C_out, Real.sqrt_nonneg _, fun p hp A_idx j => ?_⟩
    have hseg_p := (hsub_props p hp).2
    have hS_le : p.1 ≤ S_max := le_trans hp.2.2.le (hL_le_Λa p.2 hp.1)
    let U_mat : ℝ → Fin 3 → Fin 3 → ℝ := fun τ A' j' =>
      iterSpatialDeriv3 α_full (fun q => patchJacobiJ3 g4 A.Z q A' j') (τ, p.2)
    let V_mat : ℝ → Fin 3 → Fin 3 → ℝ := fun τ A' j' =>
      iterSpatialDeriv3 α_full (fun q => patchJacobiK3 g4 A.Z q A' j') (τ, p.2)
    let R_mat : ℝ → Fin 3 → Fin 3 → ℝ := fun τ A' B' =>
      patchCurvFrameScalar4 g4 A.Z 0 ![spatialIdx4 A', 0, 0, spatialIdx4 B'] (τ, p.2)
    let Src : ℝ → Fin 3 → Fin 3 → ℝ := fun τ A' j' =>
      ∑ B' : Fin 3,
        (((restSplits α_full).map fun sp =>
          iterSpatialDeriv3 sp.1
            (patchCurvFrameScalar4 g4 A.Z 0 ![spatialIdx4 A', 0, 0, spatialIdx4 B']) (τ, p.2) *
          iterSpatialDeriv3 sp.2 (fun q => patchJacobiJ3 g4 A.Z q B' j') (τ, p.2)).sum)
    have hray := jacobi_inhomog_ray_bound hp.2.1 hS_le hB₀_nn hMR_nn hMsrc_nn
      (U_mat := U_mat) (V_mat := V_mat) (R_mat := R_mat) (Src := Src)
      (fun A' j' => (contDiffOn_iterSpatialDeriv3_top A.h𝒟_open α_full
        (hJ_cd A' j')).continuousOn.comp
          (continuous_id.prodMk continuous_const).continuousOn fun τ hτ => (hseg_p τ hτ).2)
      (fun A' j' => (contDiffOn_iterSpatialDeriv3_top A.h𝒟_open α_full
        (hK_cd A' j')).continuousOn.comp
          (continuous_id.prodMk continuous_const).continuousOn fun τ hτ => (hseg_p τ hτ).2)
      (fun τ hτ A' j' => by
        have hτD := (hseg_p τ ⟨hτ.1.le, hτ.2.le⟩).2
        have hd := (pderivS_iterSpatialDeriv3_comm A.h𝒟_open α_full
          (hJ_cd A' j')).1 (τ, p.2) hτD
        have heq := iterSpatialDeriv3_congr_open A.h𝒟_open α_full
          (fun q hq => hJ_pderivS q hq A' j') (τ, p.2) hτD
        rwa [heq] at hd)
      (fun τ hτ A' j' => by
        have hτD := (hseg_p τ ⟨hτ.1.le, hτ.2.le⟩).2
        have hd := (pderivS_iterSpatialDeriv3_comm A.h𝒟_open α_full
          (hK_cd A' j')).1 (τ, p.2) hτD
        have heq1 := iterSpatialDeriv3_congr_open A.h𝒟_open α_full
          (fun q hq => hK_pderivS q hq A' j') (τ, p.2) hτD
        have heq2 := iterSpatialDeriv3_finset_sum_open Finset.univ A.h𝒟_open α_full
          (fun B' _ => (hF_cd 0 ![spatialIdx4 A', 0, 0, spatialIdx4 B']).mul (hJ_cd B' j'))
          (τ, p.2) hτD
        refine hd.congr_deriv ?_
        rw [heq1, heq2]
        dsimp only [R_mat, U_mat, Src]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun B' _ => ?_
        exact iterSpatialDeriv3_mul_restSplits_open A.h𝒟_open α_full
          (hF_cd 0 ![spatialIdx4 A', 0, 0, spatialIdx4 B']) (hJ_cd B' j') (τ, p.2) hτD)
      (fun A' j' => hB₀_all (A', j') (Finset.mem_univ _) p.2 hp.1)
      (fun τ hτ A' B' => by
        have hτ_sub := (hseg_p τ ⟨hτ.1.le, hτ.2.le⟩).1
        simpa only [iterSpatialDeriv3] using hR0_bd (τ, p.2) hτ_sub _)
      (fun τ hτ A' j' => by
        have hτ_sub := (hseg_p τ ⟨hτ.1.le, hτ.2.le⟩).1
        dsimp only [Src, M_src]
        have h1 := abs_finset_sum_le (Finset.univ : Finset (Fin 3))
          (fun B' => ((restSplits α_full).map fun sp =>
            iterSpatialDeriv3 sp.1
              (patchCurvFrameScalar4 g4 A.Z 0 ![spatialIdx4 A', 0, 0, spatialIdx4 B']) (τ, p.2) *
            iterSpatialDeriv3 sp.2 (fun q => patchJacobiJ3 g4 A.Z q B' j') (τ, p.2)).sum)
          (B := ((restSplits α_full).length : ℝ) * B_sp)
          (by positivity)
          (fun B' _ => abs_list_map_sum_le (restSplits α_full) _ hBsp_nn
            fun sp hsp => hBsp_all sp hsp (τ, p.2) hτ_sub A' B' j')
        simpa using h1)
      A_idx j
    simpa only [U_mat, V_mat, Prod.mk.eta, C_out] using hray
  -- Reusable `ω` step at any fixed `α_full` once `F_0` and `J` are bounded through `|α_full|`.
  have hω_step_at : ∀ (α_full : List (Fin 3)),
      (∀ β : List (Fin 3), β.length ≤ α_full.length →
        ∃ B_F0 : ℝ, 0 ≤ B_F0 ∧
          ∀ p ∈ 𝒟_sub, ∀ K : Fin ((0 + 2) + 2) → Fin 4,
            |iterSpatialDeriv3 β (patchCurvFrameScalar4 g4 A.Z 0 K) p| ≤ B_F0) →
      (∀ β : List (Fin 3), β.length ≤ α_full.length →
        ∃ B_JK : ℝ, 0 ≤ B_JK ∧
          ∀ p ∈ 𝒟_sub, ∀ A_idx j : Fin 3,
            |iterSpatialDeriv3 β (fun q => patchJacobiJ3 g4 A.Z q A_idx j) p| ≤ B_JK ∧
            |iterSpatialDeriv3 β (fun q => patchJacobiK3 g4 A.Z q A_idx j) p| ≤ B_JK) →
      ∃ B_ω : ℝ, 0 ≤ B_ω ∧
        ∀ p ∈ 𝒟_sub, ∀ j : Fin 3, ∀ a b : Fin 4,
          |iterSpatialDeriv3 α_full (patchFrameConn3 g4 A.Z j a b) p| ≤ B_ω := by
    intro α_full hF0_upto hJK_upto
    obtain ⟨B₀, hB₀_nn, hB₀_all⟩ :=
      exists_uniform_bound_on_finset (Finset.univ : Finset (Fin 3 × Fin 4 × Fin 4))
        (P := fun x b_val => ∀ y ∈ Metric.closedBall (0 : Vec3) ρ_mid,
          |iterSpatialDeriv3 α_full (patchFrameConn3 g4 A.Z x.1 x.2.1 x.2.2) (0, y)| ≤ b_val)
        (fun _ _ _ _ hle hP y hy => le_trans (hP y hy) hle)
        (fun x _ => hinit_bd (contDiffOn_iterSpatialDeriv3_top A.h𝒟_open α_full
          (hω_cd x.1 x.2.1 x.2.2)))
    obtain ⟨B_sp, hBsp_nn, hBsp_all⟩ :=
      exists_uniform_bound_on_list (allSplits α_full)
        (P := fun sp b_val => ∀ p ∈ 𝒟_sub, ∀ D j : Fin 3, ∀ a b : Fin 4,
          |iterSpatialDeriv3 sp.1 (fun q => patchJacobiJ3 g4 A.Z q D j) p *
            iterSpatialDeriv3 sp.2
              (patchCurvFrameScalar4 g4 A.Z 0 ![b, a, 0, spatialIdx4 D]) p| ≤ b_val)
        (fun _ _ _ _ hle hP p hp D j a b => le_trans (hP p hp D j a b) hle)
        (fun sp hsp => by
          obtain ⟨hlen1, hlen2⟩ := allSplits_lengths α_full sp hsp
          obtain ⟨bJK, hbJK_nn, hJ_sp⟩ := hJK_upto sp.1 hlen1
          obtain ⟨bF, hbF_nn, hF_sp⟩ := hF0_upto sp.2 hlen2
          refine ⟨bJK * bF, mul_nonneg hbJK_nn hbF_nn, fun p hp D j a b => ?_⟩
          rw [abs_mul]
          exact mul_le_mul (hJ_sp p hp D j).1 (hF_sp p hp _) (abs_nonneg _) hbJK_nn)
    let M_d : ℝ := 3 * (((allSplits α_full).length : ℝ) * B_sp)
    have hMd_nn : 0 ≤ M_d := by dsimp only [M_d]; positivity
    let S_max : ℝ := Λ * A.a
    have hSmax_nn : 0 ≤ S_max := mul_nonneg hΛ_pos.le A.ha_pos.le
    refine ⟨B₀ + M_d * S_max, add_nonneg hB₀_nn (mul_nonneg hMd_nn hSmax_nn),
      fun p hp j a b => ?_⟩
    have hseg_p := (hsub_props p hp).2
    have hS_le : p.1 ≤ S_max := le_trans hp.2.2.le (hL_le_Λa p.2 hp.1)
    have hray := ray_bound_of_pderivS_le A.h𝒟_open
      (contDiffOn_iterSpatialDeriv3_top A.h𝒟_open α_full (hω_cd j a b))
      hp.2.1 hS_le hMd_nn
      (fun τ hτ => (hseg_p τ hτ).2)
      (hB₀_all (j, a, b) (Finset.mem_univ _) p.2 hp.1)
      (fun τ hτ => by
        have hτ_sub := (hseg_p τ ⟨hτ.1.le, hτ.2.le⟩).1
        have hτD := (hseg_p τ ⟨hτ.1.le, hτ.2.le⟩).2
        let η_b : ℝ := if b = 0 then (-1 : ℝ) else 1
        have hη_abs : |η_b| = 1 := by
          dsimp only [η_b]; split_ifs <;> norm_num
        have hω_eq : ∀ q ∈ A.𝒟_open,
            pderivS (patchFrameConn3 g4 A.Z j a b) q =
              η_b * ∑ D : Fin 3, patchJacobiJ3 g4 A.Z q D j *
                patchCurvFrameScalar4 g4 A.Z 0 ![b, a, 0, spatialIdx4 D] q := by
          intro q hq
          rw [hω_s q hq j a b]
          have h1 : minkowskiMetric4 (patchPos4 A.Z q) b b = η_b := by
            simp [minkowskiMetric4, η_b]
          rw [h1]
        rw [(pderivS_iterSpatialDeriv3_comm A.h𝒟_open α_full (hω_cd j a b)).2 (τ, p.2) hτD,
          iterSpatialDeriv3_congr_open A.h𝒟_open α_full hω_eq (τ, p.2) hτD,
          iterSpatialDeriv3_const_mul_open A.h𝒟_open α_full η_b
            (ContDiffOn.sum fun D _ => (hJ_cd D j).mul
              (hF_cd 0 ![b, a, 0, spatialIdx4 D])) (τ, p.2) hτD,
          iterSpatialDeriv3_finset_sum_open Finset.univ A.h𝒟_open α_full
            (fun D _ => (hJ_cd D j).mul (hF_cd 0 ![b, a, 0, spatialIdx4 D])) (τ, p.2) hτD,
          abs_mul, hη_abs, one_mul]
        have hsum_bd := abs_finset_sum_le (Finset.univ : Finset (Fin 3))
          (fun D => iterSpatialDeriv3 α_full
            (fun q => patchJacobiJ3 g4 A.Z q D j *
              patchCurvFrameScalar4 g4 A.Z 0 ![b, a, 0, spatialIdx4 D] q) (τ, p.2))
          (B := ((allSplits α_full).length : ℝ) * B_sp)
          (by positivity)
          (fun D _ => by
            rw [iterSpatialDeriv3_mul_allSplits_open A.h𝒟_open α_full
              (hJ_cd D j) (hF_cd 0 ![b, a, 0, spatialIdx4 D]) (τ, p.2) hτD]
            exact abs_list_map_sum_le (allSplits α_full) _ hBsp_nn
              fun sp hsp => hBsp_all sp hsp (τ, p.2) hτ_sub D j a b)
        simpa [M_d] using hsum_bd)
    simpa only [Prod.mk.eta] using hray
  -- Master triangular induction on `n : ℕ` (`α.length ≤ n`) for `(F, J, K, ω)`.
  have hspatial_all : ∀ n : ℕ,
      (∀ α : List (Fin 3), α.length ≤ n → ∀ k : ℕ,
        ∃ B_F : ℝ, 0 ≤ B_F ∧
          ∀ p ∈ 𝒟_sub, ∀ K : Fin ((k + 2) + 2) → Fin 4,
            |iterSpatialDeriv3 α (patchCurvFrameScalar4 g4 A.Z k K) p| ≤ B_F) ∧
      (∀ α : List (Fin 3), α.length ≤ n →
        ∃ B_JK : ℝ, 0 ≤ B_JK ∧
          ∀ p ∈ 𝒟_sub, ∀ A_idx j : Fin 3,
            |iterSpatialDeriv3 α (fun q => patchJacobiJ3 g4 A.Z q A_idx j) p| ≤ B_JK ∧
            |iterSpatialDeriv3 α (fun q => patchJacobiK3 g4 A.Z q A_idx j) p| ≤ B_JK) ∧
      (∀ α : List (Fin 3), α.length ≤ n →
        ∃ B_ω : ℝ, 0 ≤ B_ω ∧
          ∀ p ∈ 𝒟_sub, ∀ j : Fin 3, ∀ a b : Fin 4,
            |iterSpatialDeriv3 α (patchFrameConn3 g4 A.Z j a b) p| ≤ B_ω) := by
    intro n
    induction n with
    | zero =>
        have hF0 : ∀ α : List (Fin 3), α.length ≤ 0 → ∀ k : ℕ,
            ∃ B_F : ℝ, 0 ≤ B_F ∧
              ∀ p ∈ 𝒟_sub, ∀ K : Fin ((k + 2) + 2) → Fin 4,
                |iterSpatialDeriv3 α (patchCurvFrameScalar4 g4 A.Z k K) p| ≤ B_F := by
          intro α hα k
          have hnil : α = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hα)
          subst hnil
          simpa only [iterSpatialDeriv3] using hF_base0 k
        have hJK0 : ∀ α : List (Fin 3), α.length ≤ 0 →
            ∃ B_JK : ℝ, 0 ≤ B_JK ∧
              ∀ p ∈ 𝒟_sub, ∀ A_idx j : Fin 3,
                |iterSpatialDeriv3 α (fun q => patchJacobiJ3 g4 A.Z q A_idx j) p| ≤ B_JK ∧
                |iterSpatialDeriv3 α (fun q => patchJacobiK3 g4 A.Z q A_idx j) p| ≤ B_JK := by
          intro α hα
          have hnil : α = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hα)
          subst hnil
          exact hJK_step_at [] (fun β hβ => hF0 β hβ 0)
            (fun γ hγ => (Nat.not_lt_zero _ hγ).elim)
        have hω0 : ∀ α : List (Fin 3), α.length ≤ 0 →
            ∃ B_ω : ℝ, 0 ≤ B_ω ∧
              ∀ p ∈ 𝒟_sub, ∀ j : Fin 3, ∀ a b : Fin 4,
                |iterSpatialDeriv3 α (patchFrameConn3 g4 A.Z j a b) p| ≤ B_ω := by
          intro α hα
          have hnil : α = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hα)
          subst hnil
          exact hω_step_at [] (fun β hβ => hF0 β hβ 0) hJK0
        exact ⟨hF0, hJK0, hω0⟩
    | succ n ih =>
        obtain ⟨ih_F, ih_JK, ih_ω⟩ := ih
        -- Step A: `F` at order `≤ n + 1` depends only on `(J, ω, F)` at order `≤ n`!
        have hF_next : ∀ α_full : List (Fin 3), α_full.length ≤ n + 1 → ∀ k : ℕ,
            ∃ B_F : ℝ, 0 ≤ B_F ∧
              ∀ p ∈ 𝒟_sub, ∀ K : Fin ((k + 2) + 2) → Fin 4,
                |iterSpatialDeriv3 α_full (patchCurvFrameScalar4 g4 A.Z k K) p| ≤ B_F := by
          intro α_full hlen k
          rcases α_full with _ | ⟨i₀, α⟩
          · exact ih_F [] (Nat.zero_le _) k
          · have hα_le : α.length ≤ n := by simpa using hlen
            obtain ⟨B_sp1, hBsp1_nn, hsp1_bd⟩ :=
              exists_uniform_bound_on_list (allSplits α)
                (P := fun sp b_val => ∀ p ∈ 𝒟_sub, ∀ D : Fin 3,
                  ∀ K1 : Fin (((k + 1) + 2) + 2) → Fin 4,
                    |iterSpatialDeriv3 sp.1 (fun q => patchJacobiJ3 g4 A.Z q D i₀) p *
                      iterSpatialDeriv3 sp.2 (patchCurvFrameScalar4 g4 A.Z (k + 1) K1) p| ≤ b_val)
                (fun _ _ _ _ hle hP p hp D K1 => le_trans (hP p hp D K1) hle)
                (fun sp hsp => by
                  obtain ⟨hl1, hl2⟩ := allSplits_lengths α sp hsp
                  obtain ⟨bJK, hbJK_nn, hJ_sp⟩ := ih_JK sp.1 (le_trans hl1 hα_le)
                  obtain ⟨bF1, hbF1_nn, hF1_sp⟩ := ih_F sp.2 (le_trans hl2 hα_le) (k + 1)
                  refine ⟨bJK * bF1, mul_nonneg hbJK_nn hbF1_nn, fun p hp D K1 => ?_⟩
                  rw [abs_mul]
                  exact mul_le_mul (hJ_sp p hp D i₀).1 (hF1_sp p hp K1) (abs_nonneg _) hbJK_nn)
            obtain ⟨B_sp2, hBsp2_nn, hsp2_bd⟩ :=
              exists_uniform_bound_on_list (allSplits α)
                (P := fun sp b_val => ∀ p ∈ 𝒟_sub, ∀ a b : Fin 4,
                  ∀ K0 : Fin ((k + 2) + 2) → Fin 4,
                    |iterSpatialDeriv3 sp.1 (patchFrameConn3 g4 A.Z i₀ a b) p *
                      iterSpatialDeriv3 sp.2 (patchCurvFrameScalar4 g4 A.Z k K0) p| ≤ b_val)
                (fun _ _ _ _ hle hP p hp a b K0 => le_trans (hP p hp a b K0) hle)
                (fun sp hsp => by
                  obtain ⟨hl1, hl2⟩ := allSplits_lengths α sp hsp
                  obtain ⟨bω, hbω_nn, hω_sp⟩ := ih_ω sp.1 (le_trans hl1 hα_le)
                  obtain ⟨bF0, hbF0_nn, hF0_sp⟩ := ih_F sp.2 (le_trans hl2 hα_le) k
                  refine ⟨bω * bF0, mul_nonneg hbω_nn hbF0_nn, fun p hp a b K0 => ?_⟩
                  rw [abs_mul]
                  exact mul_le_mul (hω_sp p hp i₀ a b) (hF0_sp p hp K0) (abs_nonneg _) hbω_nn)
            let B_tot : ℝ :=
              3 * (((allSplits α).length : ℝ) * B_sp1) +
              (((k + 2) + 2 : ℕ) : ℝ) * (4 * (((allSplits α).length : ℝ) * B_sp2))
            refine ⟨B_tot, by dsimp only [B_tot]; positivity, fun p hp K => ?_⟩
            have hpD := hsub_in_D p hp
            rw [iterSpatialDeriv3,
              iterSpatialDeriv3_congr_open A.h𝒟_open α
                (fun q hq => hF_y q hq i₀ k K) p hpD,
              iterSpatialDeriv3_add_open A.h𝒟_open α
                (ContDiffOn.sum fun D _ => (hJ_cd D i₀).mul
                  (hF_cd (k + 1) (Fin.cons (spatialIdx4 D) K)))
                (ContDiffOn.sum fun m _ => ContDiffOn.sum fun b _ =>
                  (hω_cd i₀ (K m) b).mul (hF_cd k (Function.update K m b))) p hpD,
              iterSpatialDeriv3_finset_sum_open Finset.univ A.h𝒟_open α
                (fun D _ => (hJ_cd D i₀).mul
                  (hF_cd (k + 1) (Fin.cons (spatialIdx4 D) K))) p hpD,
              iterSpatialDeriv3_finset_sum_open Finset.univ A.h𝒟_open α
                (fun m _ => ContDiffOn.sum fun b _ =>
                  (hω_cd i₀ (K m) b).mul (hF_cd k (Function.update K m b))) p hpD]
            have hpart1 :
                |∑ D : Fin 3, iterSpatialDeriv3 α
                    (fun q => patchJacobiJ3 g4 A.Z q D i₀ *
                      patchCurvFrameScalar4 g4 A.Z (k + 1) (Fin.cons (spatialIdx4 D) K) q) p| ≤
                  3 * (((allSplits α).length : ℝ) * B_sp1) := by
              have h1 := abs_finset_sum_le (Finset.univ : Finset (Fin 3))
                (fun D => iterSpatialDeriv3 α
                  (fun q => patchJacobiJ3 g4 A.Z q D i₀ *
                    patchCurvFrameScalar4 g4 A.Z (k + 1) (Fin.cons (spatialIdx4 D) K) q) p)
                (B := ((allSplits α).length : ℝ) * B_sp1)
                (by positivity)
                (fun D _ => by
                  rw [iterSpatialDeriv3_mul_allSplits_open A.h𝒟_open α
                    (hJ_cd D i₀) (hF_cd (k + 1) (Fin.cons (spatialIdx4 D) K)) p hpD]
                  exact abs_list_map_sum_le (allSplits α) _ hBsp1_nn
                    fun sp hsp => hsp1_bd sp hsp p hp D _)
              simpa using h1
            have hpart2 :
                |∑ m : Fin ((k + 2) + 2), iterSpatialDeriv3 α
                    (fun q => ∑ b : Fin 4,
                      patchFrameConn3 g4 A.Z i₀ (K m) b q *
                        patchCurvFrameScalar4 g4 A.Z k (Function.update K m b) q) p| ≤
                  (((k + 2) + 2 : ℕ) : ℝ) * (4 * (((allSplits α).length : ℝ) * B_sp2)) := by
              have h1 := abs_finset_sum_le (Finset.univ : Finset (Fin ((k + 2) + 2)))
                (fun m => iterSpatialDeriv3 α
                  (fun q => ∑ b : Fin 4,
                    patchFrameConn3 g4 A.Z i₀ (K m) b q *
                      patchCurvFrameScalar4 g4 A.Z k (Function.update K m b) q) p)
                (B := 4 * (((allSplits α).length : ℝ) * B_sp2))
                (by positivity)
                (fun m _ => by
                  rw [iterSpatialDeriv3_finset_sum_open Finset.univ A.h𝒟_open α
                    (fun b _ => (hω_cd i₀ (K m) b).mul (hF_cd k (Function.update K m b))) p hpD]
                  have hb := abs_finset_sum_le (Finset.univ : Finset (Fin 4))
                    (fun b => iterSpatialDeriv3 α
                      (fun q => patchFrameConn3 g4 A.Z i₀ (K m) b q *
                        patchCurvFrameScalar4 g4 A.Z k (Function.update K m b) q) p)
                    (B := ((allSplits α).length : ℝ) * B_sp2)
                    (by positivity)
                    (fun b _ => by
                      rw [iterSpatialDeriv3_mul_allSplits_open A.h𝒟_open α
                        (hω_cd i₀ (K m) b) (hF_cd k (Function.update K m b)) p hpD]
                      exact abs_list_map_sum_le (allSplits α) _ hBsp2_nn
                        fun sp hsp => hsp2_bd sp hsp p hp (K m) b _)
                  simpa using hb)
              simpa using h1
            exact le_trans (abs_add_le _ _) (add_le_add hpart1 hpart2)
        -- Step B: `(J, K)` at order `≤ n + 1`.
        have hJK_next : ∀ α_full : List (Fin 3), α_full.length ≤ n + 1 →
            ∃ B_JK : ℝ, 0 ≤ B_JK ∧
              ∀ p ∈ 𝒟_sub, ∀ A_idx j : Fin 3,
                |iterSpatialDeriv3 α_full (fun q => patchJacobiJ3 g4 A.Z q A_idx j) p| ≤ B_JK ∧
                |iterSpatialDeriv3 α_full (fun q => patchJacobiK3 g4 A.Z q A_idx j) p| ≤ B_JK := by
          intro α_full hlen
          rcases Nat.of_le_succ hlen with hle | heq
          · exact ih_JK α_full hle
          · exact hJK_step_at α_full
              (fun β hβ => hF_next β (by omega) 0)
              (fun γ hγ => by
                obtain ⟨bJK, hbJK_nn, hJK⟩ := ih_JK γ (by omega)
                exact ⟨bJK, hbJK_nn, fun p hp A_idx j => (hJK p hp A_idx j).1⟩)
        -- Step C: `ω` at order `≤ n + 1`.
        have hω_next : ∀ α_full : List (Fin 3), α_full.length ≤ n + 1 →
            ∃ B_ω : ℝ, 0 ≤ B_ω ∧
              ∀ p ∈ 𝒟_sub, ∀ j : Fin 3, ∀ a b : Fin 4,
                |iterSpatialDeriv3 α_full (patchFrameConn3 g4 A.Z j a b) p| ≤ B_ω := by
          intro α_full hlen
          rcases Nat.of_le_succ hlen with hle | heq
          · exact ih_ω α_full hle
          · exact hω_step_at α_full
              (fun β hβ => hF_next β (by omega) 0)
              (fun β hβ => hJK_next β (by omega))
        exact ⟨hF_next, hJK_next, hω_next⟩
  -- Iterated proper-time derivatives of `F_{k, K}` simply raise curvature rank on `A.𝒟_open`.
  have hF_iterTime : ∀ (r k : ℕ) (K : Fin ((k + 2) + 2) → Fin 4),
      ∃ (k' : ℕ) (K' : Fin ((k' + 2) + 2) → Fin 4),
        ∀ p ∈ A.𝒟_open,
          iterTimeDeriv r (patchCurvFrameScalar4 g4 A.Z k K) p =
            patchCurvFrameScalar4 g4 A.Z k' K' p := by
    intro r
    induction r with
    | zero => intro k K; exact ⟨k, K, fun _ _ => rfl⟩
    | succ r ihr =>
        intro k K
        obtain ⟨k', K', hk'⟩ := ihr (k + 1) (Fin.cons 0 K)
        refine ⟨k', K', fun p hp => ?_⟩
        rw [iterTimeDeriv,
          iterTimeDeriv_congr_open A.h𝒟_open r (fun q hq => hF_s q hq k K) p hp]
        exact hk' p hp
  -- Strong induction on `m : ℕ` for `iterTimeDeriv m (iterSpatialDeriv3 α J_{A_idx j})`.
  have hJ_mixed_all : ∀ (m : ℕ) (α : List (Fin 3)) (A_idx j : Fin 3),
      ∃ B_J : ℝ, 0 ≤ B_J ∧
        ∀ p ∈ 𝒟_sub,
          |iterTimeDeriv m (iterSpatialDeriv3 α
            (fun q => patchJacobiJ3 g4 A.Z q A_idx j)) p| ≤ B_J := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
        intro α A_idx j
        match m with
        | 0 =>
            obtain ⟨B_JK, hB_nn, hJK⟩ := (hspatial_all α.length).2.1 α le_rfl
            exact ⟨B_JK, hB_nn, fun p hp => (hJK p hp A_idx j).1⟩
        | 1 =>
            obtain ⟨B_JK, hB_nn, hJK⟩ := (hspatial_all α.length).2.1 α le_rfl
            refine ⟨B_JK, hB_nn, fun p hp => ?_⟩
            have hpD := hsub_in_D p hp
            change |pderivS (iterSpatialDeriv3 α
              (fun q => patchJacobiJ3 g4 A.Z q A_idx j)) p| ≤ B_JK
            rw [(pderivS_iterSpatialDeriv3_comm A.h𝒟_open α (hJ_cd A_idx j)).2 p hpD,
              iterSpatialDeriv3_congr_open A.h𝒟_open α
                (fun q hq => hJ_pderivS q hq A_idx j) p hpD]
            exact (hJK p hp A_idx j).2
        | m₀ + 2 =>
            obtain ⟨B_ts, hBts_nn, hts_bd⟩ :=
              exists_uniform_bound_on_list (timeSplits m₀)
                (P := fun ts b_val => ∀ p ∈ 𝒟_sub, ∀ B_idx : Fin 3,
                  |iterSpatialDeriv3 α
                    (fun q => iterTimeDeriv ts.1
                        (patchCurvFrameScalar4 g4 A.Z 0
                          ![spatialIdx4 A_idx, 0, 0, spatialIdx4 B_idx]) q *
                      iterTimeDeriv ts.2
                        (fun q' => patchJacobiJ3 g4 A.Z q' B_idx j) q) p| ≤ b_val)
                (fun _ _ _ _ hle hP p hp B_idx => le_trans (hP p hp B_idx) hle)
                (fun ts hts => by
                  have hts_sum := timeSplits_sum_eq m₀ ts hts
                  have hts2_lt : ts.2 < m₀ + 2 := by omega
                  obtain ⟨B_sp, hBsp_nn, hsp_bd⟩ :=
                    exists_uniform_bound_on_list (allSplits α)
                      (P := fun sp b_val => ∀ p ∈ 𝒟_sub, ∀ B_idx : Fin 3,
                        |iterSpatialDeriv3 sp.1
                            (iterTimeDeriv ts.1 (patchCurvFrameScalar4 g4 A.Z 0
                              ![spatialIdx4 A_idx, 0, 0, spatialIdx4 B_idx])) p *
                          iterSpatialDeriv3 sp.2
                            (iterTimeDeriv ts.2
                              (fun q' => patchJacobiJ3 g4 A.Z q' B_idx j)) p| ≤ b_val)
                      (fun _ _ _ _ hle hP p hp B_idx => le_trans (hP p hp B_idx) hle)
                      (fun sp hsp => by
                        obtain ⟨bF, hbF_nn, hF_allB⟩ :=
                          exists_uniform_bound_on_finset (Finset.univ : Finset (Fin 3))
                            (P := fun B_idx b1 => ∀ p ∈ 𝒟_sub,
                              |iterSpatialDeriv3 sp.1
                                (iterTimeDeriv ts.1 (patchCurvFrameScalar4 g4 A.Z 0
                                  ![spatialIdx4 A_idx, 0, 0, spatialIdx4 B_idx])) p| ≤ b1)
                            (fun _ _ _ _ hle hP p hp => le_trans (hP p hp) hle)
                            (fun B_idx _ => by
                              obtain ⟨k', K', hk'⟩ := hF_iterTime ts.1 0
                                ![spatialIdx4 A_idx, 0, 0, spatialIdx4 B_idx]
                              obtain ⟨bF0, hbF0_nn, hF0⟩ :=
                                (hspatial_all sp.1.length).1 sp.1 le_rfl k'
                              refine ⟨bF0, hbF0_nn, fun p hp => ?_⟩
                              rw [iterSpatialDeriv3_congr_open A.h𝒟_open sp.1 hk' p
                                (hsub_in_D p hp)]
                              exact hF0 p hp K')
                        obtain ⟨bJ, hbJ_nn, hJ_allB⟩ :=
                          exists_uniform_bound_on_finset (Finset.univ : Finset (Fin 3))
                            (P := fun B_idx b2 => ∀ p ∈ 𝒟_sub,
                              |iterSpatialDeriv3 sp.2
                                (iterTimeDeriv ts.2
                                  (fun q' => patchJacobiJ3 g4 A.Z q' B_idx j)) p| ≤ b2)
                            (fun _ _ _ _ hle hP p hp => le_trans (hP p hp) hle)
                            (fun B_idx _ => by
                              obtain ⟨bJ0, hbJ0_nn, hJ0⟩ := ihm ts.2 hts2_lt sp.2 B_idx j
                              refine ⟨bJ0, hbJ0_nn, fun p hp => ?_⟩
                              rw [← iterTimeDeriv_iterSpatialDeriv3_comm A.h𝒟_open ts.2 sp.2
                                (hJ_cd B_idx j) p (hsub_in_D p hp)]
                              exact hJ0 p hp)
                        refine ⟨bF * bJ, mul_nonneg hbF_nn hbJ_nn, fun p hp B_idx => ?_⟩
                        rw [abs_mul]
                        exact mul_le_mul (hF_allB B_idx (Finset.mem_univ _) p hp)
                          (hJ_allB B_idx (Finset.mem_univ _) p hp) (abs_nonneg _) hbF_nn)
                  refine ⟨((allSplits α).length : ℝ) * B_sp, by positivity, fun p hp B_idx => ?_⟩
                  have hpD := hsub_in_D p hp
                  rw [iterSpatialDeriv3_mul_allSplits_open A.h𝒟_open α
                    (contDiffOn_iterTimeDeriv_top A.h𝒟_open ts.1
                      (hF_cd 0 ![spatialIdx4 A_idx, 0, 0, spatialIdx4 B_idx]))
                    (contDiffOn_iterTimeDeriv_top A.h𝒟_open ts.2 (hJ_cd B_idx j)) p hpD]
                  exact abs_list_map_sum_le (allSplits α) _ hBsp_nn
                    fun sp hsp => hsp_bd sp hsp p hp B_idx)
            refine ⟨3 * (((timeSplits m₀).length : ℝ) * B_ts), by positivity, fun p hp => ?_⟩
            have hpD := hsub_in_D p hp
            rw [iterTimeDeriv_iterSpatialDeriv3_comm A.h𝒟_open (m₀ + 2) α (hJ_cd A_idx j) p hpD]
            have hJ2_eq : ∀ q ∈ A.𝒟_open,
                iterTimeDeriv (m₀ + 2) (fun q' => patchJacobiJ3 g4 A.Z q' A_idx j) q =
                  ∑ B_idx : Fin 3,
                    ((timeSplits m₀).map fun ts =>
                      iterTimeDeriv ts.1
                        (patchCurvFrameScalar4 g4 A.Z 0
                          ![spatialIdx4 A_idx, 0, 0, spatialIdx4 B_idx]) q *
                      iterTimeDeriv ts.2
                        (fun q' => patchJacobiJ3 g4 A.Z q' B_idx j) q).sum := by
              intro q hq
              change iterTimeDeriv m₀
                (pderivS (pderivS (fun q' => patchJacobiJ3 g4 A.Z q' A_idx j))) q = _
              have hstep1 : ∀ r ∈ A.𝒟_open,
                  pderivS (pderivS (fun q' => patchJacobiJ3 g4 A.Z q' A_idx j)) r =
                    ∑ B_idx : Fin 3,
                      patchCurvFrameScalar4 g4 A.Z 0
                        ![spatialIdx4 A_idx, 0, 0, spatialIdx4 B_idx] r *
                      patchJacobiJ3 g4 A.Z r B_idx j := by
                intro r hr
                rw [pderivS_congr_open A.h𝒟_open (fun s hs => hJ_pderivS s hs A_idx j) r hr]
                exact hK_pderivS r hr A_idx j
              rw [iterTimeDeriv_congr_open A.h𝒟_open m₀ hstep1 q hq,
                iterTimeDeriv_finset_sum_open Finset.univ A.h𝒟_open m₀
                  (fun B_idx _ => (hF_cd 0 ![spatialIdx4 A_idx, 0, 0, spatialIdx4 B_idx]).mul
                    (hJ_cd B_idx j)) q hq]
              exact Finset.sum_congr rfl fun B_idx _ =>
                iterTimeDeriv_mul_timeSplits_open A.h𝒟_open m₀
                  (hF_cd 0 ![spatialIdx4 A_idx, 0, 0, spatialIdx4 B_idx]) (hJ_cd B_idx j) q hq
            have hlist_sum_cd : ∀ (B_idx : Fin 3) (L : List (ℕ × ℕ)),
                ContDiffOn ℝ (⊤ : ℕ∞)
                  (fun q => (L.map fun ts =>
                    iterTimeDeriv ts.1
                      (patchCurvFrameScalar4 g4 A.Z 0
                        ![spatialIdx4 A_idx, 0, 0, spatialIdx4 B_idx]) q *
                    iterTimeDeriv ts.2
                      (fun q' => patchJacobiJ3 g4 A.Z q' B_idx j) q).sum) A.𝒟_open := by
              intro B_idx L
              induction L with
              | nil => simpa using (contDiffOn_const (c := (0 : ℝ)))
              | cons ts L ihL =>
                  simp only [List.map_cons, List.sum_cons]
                  exact ((contDiffOn_iterTimeDeriv_top A.h𝒟_open ts.1
                    (hF_cd 0 ![spatialIdx4 A_idx, 0, 0, spatialIdx4 B_idx])).mul
                    (contDiffOn_iterTimeDeriv_top A.h𝒟_open ts.2 (hJ_cd B_idx j))).add ihL
            have hlist_sum_deriv : ∀ (B_idx : Fin 3) (L : List (ℕ × ℕ)) (q : ℝ × Vec3),
                q ∈ A.𝒟_open →
                iterSpatialDeriv3 α
                  (fun r => (L.map fun ts =>
                    iterTimeDeriv ts.1
                      (patchCurvFrameScalar4 g4 A.Z 0
                        ![spatialIdx4 A_idx, 0, 0, spatialIdx4 B_idx]) r *
                    iterTimeDeriv ts.2
                      (fun q' => patchJacobiJ3 g4 A.Z q' B_idx j) r).sum) q =
                (L.map fun ts => iterSpatialDeriv3 α
                  (fun r => iterTimeDeriv ts.1
                      (patchCurvFrameScalar4 g4 A.Z 0
                        ![spatialIdx4 A_idx, 0, 0, spatialIdx4 B_idx]) r *
                    iterTimeDeriv ts.2
                      (fun q' => patchJacobiJ3 g4 A.Z q' B_idx j) r) q).sum := by
              intro B_idx L q hq
              induction L with
              | nil =>
                  simp only [List.map_nil, List.sum_nil]
                  have h0 : ∀ β : List (Fin 3), ∀ r : ℝ × Vec3,
                      iterSpatialDeriv3 β (fun _ => (0 : ℝ)) r = 0 := by
                    intro β; induction β with
                    | nil => intro _; rfl
                    | cons j₀ β ihβ =>
                        intro r
                        have hp0 : pderivY3 j₀ (fun _ => (0 : ℝ)) = fun _ => 0 := by
                          ext s; simp [pderivY3]
                        rw [iterSpatialDeriv3, hp0]; exact ihβ r
                  exact h0 α q
              | cons ts L ihL =>
                  simp only [List.map_cons, List.sum_cons]
                  rw [iterSpatialDeriv3_add_open A.h𝒟_open α
                    ((contDiffOn_iterTimeDeriv_top A.h𝒟_open ts.1
                      (hF_cd 0 ![spatialIdx4 A_idx, 0, 0, spatialIdx4 B_idx])).mul
                      (contDiffOn_iterTimeDeriv_top A.h𝒟_open ts.2 (hJ_cd B_idx j)))
                    (hlist_sum_cd B_idx L) q hq, ihL]
            rw [iterSpatialDeriv3_congr_open A.h𝒟_open α hJ2_eq p hpD,
              iterSpatialDeriv3_finset_sum_open Finset.univ A.h𝒟_open α
                (fun B_idx _ => hlist_sum_cd B_idx (timeSplits m₀)) p hpD]
            have h1 := abs_finset_sum_le (Finset.univ : Finset (Fin 3))
              (fun B_idx => iterSpatialDeriv3 α
                (fun q => ((timeSplits m₀).map fun ts =>
                  iterTimeDeriv ts.1
                    (patchCurvFrameScalar4 g4 A.Z 0
                      ![spatialIdx4 A_idx, 0, 0, spatialIdx4 B_idx]) q *
                  iterTimeDeriv ts.2
                    (fun q' => patchJacobiJ3 g4 A.Z q' B_idx j) q).sum) p)
              (B := ((timeSplits m₀).length : ℝ) * B_ts)
              (by positivity)
              (fun B_idx _ => by
                rw [hlist_sum_deriv B_idx (timeSplits m₀) p hpD]
                exact abs_list_map_sum_le (timeSplits m₀) _ hBts_nn
                  fun ts hts => hts_bd ts hts p hp B_idx)
            simpa using h1
  -- Assemble all-order bounds for `patchSyncMetric3 g4 A.Z q i j = ∑_A J_{A i} * J_{A j}`.
  refine ⟨hρ_bounds, hsub_props, fun i j m α => ?_⟩
  refine ⟨contDiffOn_iterTimeDeriv_top A.h𝒟_open m
    (contDiffOn_iterSpatialDeriv3_top A.h𝒟_open α (hsync_cd i j)), ?_⟩
  obtain ⟨B_ts, hBts_nn, hts_bd⟩ :=
    exists_uniform_bound_on_list (timeSplits m)
      (P := fun ts b_val => ∀ p ∈ 𝒟_sub, ∀ A_idx : Fin 3,
        |iterSpatialDeriv3 α
          (fun q => iterTimeDeriv ts.1 (fun q' => patchJacobiJ3 g4 A.Z q' A_idx i) q *
            iterTimeDeriv ts.2 (fun q' => patchJacobiJ3 g4 A.Z q' A_idx j) q) p| ≤ b_val)
      (fun _ _ _ _ hle hP p hp A_idx => le_trans (hP p hp A_idx) hle)
      (fun ts _ => by
        obtain ⟨B_sp, hBsp_nn, hsp_bd⟩ :=
          exists_uniform_bound_on_list (allSplits α)
            (P := fun sp b_val => ∀ p ∈ 𝒟_sub, ∀ A_idx : Fin 3,
              |iterSpatialDeriv3 sp.1
                  (iterTimeDeriv ts.1 (fun q' => patchJacobiJ3 g4 A.Z q' A_idx i)) p *
                iterSpatialDeriv3 sp.2
                  (iterTimeDeriv ts.2 (fun q' => patchJacobiJ3 g4 A.Z q' A_idx j)) p| ≤ b_val)
            (fun _ _ _ _ hle hP p hp A_idx => le_trans (hP p hp A_idx) hle)
            (fun sp _ => by
              obtain ⟨b1, hb1_nn, h1⟩ :=
                exists_uniform_bound_on_finset (Finset.univ : Finset (Fin 3))
                  (P := fun A_idx b_a => ∀ p ∈ 𝒟_sub,
                    |iterSpatialDeriv3 sp.1
                      (iterTimeDeriv ts.1 (fun q' => patchJacobiJ3 g4 A.Z q' A_idx i)) p| ≤ b_a)
                  (fun _ _ _ _ hle hP p hp => le_trans (hP p hp) hle)
                  (fun A_idx _ => by
                    obtain ⟨b0, hb0_nn, h0⟩ := hJ_mixed_all ts.1 sp.1 A_idx i
                    refine ⟨b0, hb0_nn, fun p hp => ?_⟩
                    rw [← iterTimeDeriv_iterSpatialDeriv3_comm A.h𝒟_open ts.1 sp.1
                      (hJ_cd A_idx i) p (hsub_in_D p hp)]
                    exact h0 p hp)
              obtain ⟨b2, hb2_nn, h2⟩ :=
                exists_uniform_bound_on_finset (Finset.univ : Finset (Fin 3))
                  (P := fun A_idx b_a => ∀ p ∈ 𝒟_sub,
                    |iterSpatialDeriv3 sp.2
                      (iterTimeDeriv ts.2 (fun q' => patchJacobiJ3 g4 A.Z q' A_idx j)) p| ≤ b_a)
                  (fun _ _ _ _ hle hP p hp => le_trans (hP p hp) hle)
                  (fun A_idx _ => by
                    obtain ⟨b0, hb0_nn, h0⟩ := hJ_mixed_all ts.2 sp.2 A_idx j
                    refine ⟨b0, hb0_nn, fun p hp => ?_⟩
                    rw [← iterTimeDeriv_iterSpatialDeriv3_comm A.h𝒟_open ts.2 sp.2
                      (hJ_cd A_idx j) p (hsub_in_D p hp)]
                    exact h0 p hp)
              refine ⟨b1 * b2, mul_nonneg hb1_nn hb2_nn, fun p hp A_idx => ?_⟩
              rw [abs_mul]
              exact mul_le_mul (h1 A_idx (Finset.mem_univ _) p hp)
                (h2 A_idx (Finset.mem_univ _) p hp) (abs_nonneg _) hb1_nn)
        refine ⟨((allSplits α).length : ℝ) * B_sp, by positivity, fun p hp A_idx => ?_⟩
        have hpD := hsub_in_D p hp
        rw [iterSpatialDeriv3_mul_allSplits_open A.h𝒟_open α
          (contDiffOn_iterTimeDeriv_top A.h𝒟_open ts.1 (hJ_cd A_idx i))
          (contDiffOn_iterTimeDeriv_top A.h𝒟_open ts.2 (hJ_cd A_idx j)) p hpD]
        exact abs_list_map_sum_le (allSplits α) _ hBsp_nn
          fun sp hsp => hsp_bd sp hsp p hp A_idx)
  refine ⟨3 * (((timeSplits m).length : ℝ) * B_ts), by positivity, fun p hp => ?_⟩
  have hpD := hsub_in_D p hp
  have hsync_entry : ∀ q ∈ A.𝒟_open,
      patchSyncMetric3 g4 A.Z q i j =
        ∑ A_idx : Fin 3, patchJacobiJ3 g4 A.Z q A_idx i * patchJacobiJ3 g4 A.Z q A_idx j := by
    intro q hq
    rw [hsync_eq q hq, Matrix.mul_apply]
    rfl
  have hsync_time : ∀ q ∈ A.𝒟_open,
      iterTimeDeriv m (fun q' => patchSyncMetric3 g4 A.Z q' i j) q =
        ∑ A_idx : Fin 3,
          ((timeSplits m).map fun ts =>
            iterTimeDeriv ts.1 (fun q' => patchJacobiJ3 g4 A.Z q' A_idx i) q *
            iterTimeDeriv ts.2 (fun q' => patchJacobiJ3 g4 A.Z q' A_idx j) q).sum := by
    intro q hq
    rw [iterTimeDeriv_congr_open A.h𝒟_open m hsync_entry q hq,
      iterTimeDeriv_finset_sum_open Finset.univ A.h𝒟_open m
        (fun A_idx _ => (hJ_cd A_idx i).mul (hJ_cd A_idx j)) q hq]
    exact Finset.sum_congr rfl fun A_idx _ =>
      iterTimeDeriv_mul_timeSplits_open A.h𝒟_open m (hJ_cd A_idx i) (hJ_cd A_idx j) q hq
  have hlist_cd : ∀ (A_idx : Fin 3) (L : List (ℕ × ℕ)),
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q => (L.map fun ts =>
          iterTimeDeriv ts.1 (fun q' => patchJacobiJ3 g4 A.Z q' A_idx i) q *
          iterTimeDeriv ts.2 (fun q' => patchJacobiJ3 g4 A.Z q' A_idx j) q).sum) A.𝒟_open := by
    intro A_idx L
    induction L with
    | nil => simpa using (contDiffOn_const (c := (0 : ℝ)))
    | cons ts L ihL =>
        simp only [List.map_cons, List.sum_cons]
        exact ((contDiffOn_iterTimeDeriv_top A.h𝒟_open ts.1 (hJ_cd A_idx i)).mul
          (contDiffOn_iterTimeDeriv_top A.h𝒟_open ts.2 (hJ_cd A_idx j))).add ihL
  have hlist_deriv : ∀ (A_idx : Fin 3) (L : List (ℕ × ℕ)),
      iterSpatialDeriv3 α
        (fun q => (L.map fun ts =>
          iterTimeDeriv ts.1 (fun q' => patchJacobiJ3 g4 A.Z q' A_idx i) q *
          iterTimeDeriv ts.2 (fun q' => patchJacobiJ3 g4 A.Z q' A_idx j) q).sum) p =
      (L.map fun ts => iterSpatialDeriv3 α
        (fun q => iterTimeDeriv ts.1 (fun q' => patchJacobiJ3 g4 A.Z q' A_idx i) q *
          iterTimeDeriv ts.2 (fun q' => patchJacobiJ3 g4 A.Z q' A_idx j) q) p).sum := by
    intro A_idx L
    induction L with
    | nil =>
        simp only [List.map_nil, List.sum_nil]
        have h0 : ∀ β : List (Fin 3), ∀ r : ℝ × Vec3,
            iterSpatialDeriv3 β (fun _ => (0 : ℝ)) r = 0 := by
          intro β; induction β with
          | nil => intro _; rfl
          | cons j₀ β ihβ =>
              intro r
              have hp0 : pderivY3 j₀ (fun _ => (0 : ℝ)) = fun _ => 0 := by
                ext s; simp [pderivY3]
              rw [iterSpatialDeriv3, hp0]; exact ihβ r
        exact h0 α p
    | cons ts L ihL =>
        simp only [List.map_cons, List.sum_cons]
        rw [iterSpatialDeriv3_add_open A.h𝒟_open α
          ((contDiffOn_iterTimeDeriv_top A.h𝒟_open ts.1 (hJ_cd A_idx i)).mul
            (contDiffOn_iterTimeDeriv_top A.h𝒟_open ts.2 (hJ_cd A_idx j)))
          (hlist_cd A_idx L) p hpD, ihL]
  rw [iterTimeDeriv_iterSpatialDeriv3_comm A.h𝒟_open m α (hsync_cd i j) p hpD,
    iterSpatialDeriv3_congr_open A.h𝒟_open α hsync_time p hpD,
    iterSpatialDeriv3_finset_sum_open Finset.univ A.h𝒟_open α
      (fun A_idx _ => hlist_cd A_idx (timeSplits m)) p hpD]
  have h1 := abs_finset_sum_le (Finset.univ : Finset (Fin 3))
    (fun A_idx => iterSpatialDeriv3 α
      (fun q => ((timeSplits m).map fun ts =>
        iterTimeDeriv ts.1 (fun q' => patchJacobiJ3 g4 A.Z q' A_idx i) q *
        iterTimeDeriv ts.2 (fun q' => patchJacobiJ3 g4 A.Z q' A_idx j) q).sum) p)
    (B := ((timeSplits m).length : ℝ) * B_ts)
    (by positivity)
    (fun A_idx _ => by
      rw [hlist_deriv A_idx (timeSplits m)]
      exact abs_list_map_sum_le (timeSplits m) _ hBts_nn
        fun ts hts => hts_bd ts hts p hp A_idx)
  simpa using h1

/-! ### 4B.4. Three-Segment Lowered-Height Lipschitz Estimate and Continuous Jet Extension at the Tip -/

/-- Closed-form continuous jet extension `patchSyncJetExt` of `∂_s^m ∂_y^α h'_{i j}` up to and
including the stopping graph `s = L(y)` and the interior tip `(L y_tip, y_tip)`. -/
def patchSyncJetExt (g4 : Sym2Field4) (Z : ℝ × Vec3 → State20)
    (i j : Fin 3) (m : ℕ) (α : List (Fin 3)) (p : ℝ × Vec3) : ℝ :=
  iterTimeDeriv m (iterSpatialDeriv3 α (fun q => patchSyncMetric3 g4 Z q i j)) (0, p.2) +
    ∫ τ in (0 : ℝ)..p.1,
      iterTimeDeriv (m + 1) (iterSpatialDeriv3 α (fun q => patchSyncMetric3 g4 Z q i j))
        (τ, p.2)

/-- **3-Segment Lowered-Height Lipschitz Estimate on `patchSubgraphMid`**:
Joining `(s₁, y₁)` and `(s₂, y₂)` in `patchSubgraphMid R A.𝒟_open A.Z ρ_mid` (`ρ_mid < A.a`) via
the common lowered height `s_low := max 0 (min s₁ s₂ - 2 * √Λ * ‖y₁ - y₂‖)` keeps all three
segments inside `patchSubgraphMid ⊆ A.𝒟_open` and bounds `|g p₁ - g p₂|` linearly in
`|p₁.1 - p₂.1| + ‖p₁.2 - p₂.2‖`. -/
lemma subgraphMid_three_segment_lipschitz {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4)
    {ρ_mid : ℝ} (hρ_lt : ρ_mid < A.a)
    (hsub_in_D : ∀ p ∈ patchSubgraphMid R A.𝒟_open A.Z ρ_mid, p ∈ A.𝒟_open)
    {g : ℝ × Vec3 → ℝ} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g A.𝒟_open)
    {M_s M_y : ℝ} (hMs_nn : 0 ≤ M_s) (hMy_nn : 0 ≤ M_y)
    (hds_bd : ∀ p ∈ patchSubgraphMid R A.𝒟_open A.Z ρ_mid, |pderivS g p| ≤ M_s)
    (hdy_bd : ∀ p ∈ patchSubgraphMid R A.𝒟_open A.Z ρ_mid, ∀ k : Fin 3,
      |pderivY3 k g p| ≤ M_y) :
    ∀ p₁ ∈ patchSubgraphMid R A.𝒟_open A.Z ρ_mid,
    ∀ p₂ ∈ patchSubgraphMid R A.𝒟_open A.Z ρ_mid,
      |g p₁ - g p₂| ≤
        M_s * |p₁.1 - p₂.1| + (4 * Real.sqrt Λ * M_s + 3 * M_y) * ‖p₁.2 - p₂.2‖ := by
  intro p₁ hp₁ p₂ hp₂
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  obtain ⟨_, _, hint_ball, _, _, _⟩ := patchStopTime_props_and_open_domain dev hΛ W A
  obtain ⟨hL_lip, _⟩ := patchStopTime_lipschitzOn dev hΛ W A
  let L := patchStopTime R A.𝒟_open A.Z
  let 𝒟_sub := patchSubgraphMid R A.𝒟_open A.Z ρ_mid
  let s₁ := p₁.1
  let y₁ := p₁.2
  let s₂ := p₂.1
  let y₂ := p₂.2
  let s_low : ℝ := max 0 (min s₁ s₂ - 2 * Real.sqrt Λ * ‖y₁ - y₂‖)
  have hslow_nn : 0 ≤ s_low := le_max_left _ _
  have h2rt_nn : 0 ≤ 2 * Real.sqrt Λ * ‖y₁ - y₂‖ := by positivity
  have hslow_le1 : s_low ≤ s₁ :=
    max_le hp₁.2.1 (le_trans (sub_le_self _ h2rt_nn) (min_le_left _ _))
  have hslow_le2 : s_low ≤ s₂ :=
    max_le hp₂.2.1 (le_trans (sub_le_self _ h2rt_nn) (min_le_right _ _))
  -- Vertical increment helper along `[s_a, s_b]` at fixed `y ∈ closedBall 0 ρ_mid`.
  have hvert_inc : ∀ {y : Vec3} (_hy : y ∈ Metric.closedBall (0 : Vec3) ρ_mid)
      {s_a s_b : ℝ} (_ha : 0 ≤ s_a) (_hab : s_a ≤ s_b) (_hb : s_b < L y),
      |g (s_b, y) - g (s_a, y)| ≤ M_s * (s_b - s_a) := by
    intro y hy s_a s_b ha hab hb
    have hseg : ∀ τ ∈ Icc s_a s_b, (τ, y) ∈ 𝒟_sub := fun τ hτ =>
      ⟨hy, le_trans ha hτ.1, lt_of_le_of_lt hτ.2 hb⟩
    have hg_τ : ContinuousOn (fun τ => g (τ, y)) (Icc s_a s_b) :=
      hg.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun τ hτ => hsub_in_D _ (hseg τ hτ)
    have hup : g (s_b, y) - M_s * s_b ≤ g (s_a, y) - M_s * s_a := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun τ => pderivS g (τ, y) - M_s)
        (convex_Icc s_a s_b) (hg_τ.sub (continuousOn_const.mul continuousOn_id)) ?_ ?_
        ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
      · rw [interior_Icc]
        intro τ hτ
        have hd1 := (contDiffOn_pderivS_top A.h𝒟_open hg).1 (τ, y)
          (hsub_in_D _ (hseg τ ⟨hτ.1.le, hτ.2.le⟩))
        have hd2 : HasDerivAt (fun r => M_s * r) M_s τ := by
          have h := (hasDerivAt_id τ).const_mul M_s
          rwa [mul_one] at h
        exact (hd1.sub hd2).hasDerivWithinAt
      · rw [interior_Icc]
        intro τ hτ
        linarith only [(abs_le.mp (hds_bd (τ, y) (hseg τ ⟨hτ.1.le, hτ.2.le⟩))).2]
    have hlo : g (s_a, y) + M_s * s_a ≤ g (s_b, y) + M_s * s_b := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun τ => pderivS g (τ, y) + M_s)
        (convex_Icc s_a s_b) (hg_τ.add (continuousOn_const.mul continuousOn_id)) ?_ ?_
        ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
      · rw [interior_Icc]
        intro τ hτ
        have hd1 := (contDiffOn_pderivS_top A.h𝒟_open hg).1 (τ, y)
          (hsub_in_D _ (hseg τ ⟨hτ.1.le, hτ.2.le⟩))
        have hd2 : HasDerivAt (fun r => M_s * r) M_s τ := by
          have h := (hasDerivAt_id τ).const_mul M_s
          rwa [mul_one] at h
        exact (hd1.add hd2).hasDerivWithinAt
      · rw [interior_Icc]
        intro τ hτ
        linarith only [(abs_le.mp (hds_bd (τ, y) (hseg τ ⟨hτ.1.le, hτ.2.le⟩))).1]
    exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hup]⟩
  -- Horizontal segment `θ ↦ (s_low, (1 - θ) • y₁ + θ • y₂)` stays strictly inside `𝒟_sub`.
  let y_seg : ℝ → Vec3 := fun θ => (1 - θ) • y₁ + θ • y₂
  have hy_seg_mem : ∀ θ ∈ Icc (0 : ℝ) 1, (s_low, y_seg θ) ∈ 𝒟_sub := by
    intro θ hθ
    have hyθ_mid : y_seg θ ∈ Metric.closedBall (0 : Vec3) ρ_mid :=
      convex_closedBall (0 : Vec3) ρ_mid hp₁.1 hp₂.1 (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
    have hyθ_ball : y_seg θ ∈ Metric.ball (0 : Vec3) A.a := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hyθ_mid) hρ_lt
    refine ⟨hyθ_mid, hslow_nn, ?_⟩
    rcases le_or_gt (min s₁ s₂ - 2 * Real.sqrt Λ * ‖y₁ - y₂‖) 0 with hle0 | hgt0
    · have hs0 : s_low = 0 := max_eq_left hle0
      rw [hs0]; exact (hint_ball (y_seg θ) hyθ_ball).1
    · have hs_eq : s_low = min s₁ s₂ - 2 * Real.sqrt Λ * ‖y₁ - y₂‖ := max_eq_right hgt0.le
      have hy1_cb : y₁ ∈ Metric.closedBall (0 : Vec3) A.a :=
        Metric.ball_subset_closedBall (by
          rw [Metric.mem_ball, dist_zero_right]
          exact lt_of_le_of_lt
            (by simpa [Metric.mem_closedBall, dist_zero_right] using hp₁.1) hρ_lt)
      have hyθ_cb : y_seg θ ∈ Metric.closedBall (0 : Vec3) A.a :=
        Metric.ball_subset_closedBall hyθ_ball
      have hlip := (abs_le.mp (hL_lip y₁ hy1_cb (y_seg θ) hyθ_cb)).2
      have hdiff_y : y₁ - y_seg θ = θ • (y₁ - y₂) := by
        dsimp only [y_seg]; ext k; simp; ring
      have hnorm_le : ‖y₁ - y_seg θ‖ ≤ ‖y₁ - y₂‖ := by
        rw [hdiff_y, norm_smul, Real.norm_of_nonneg hθ.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
      have hm := mul_le_mul_of_nonneg_left hnorm_le (by positivity : 0 ≤ 2 * Real.sqrt Λ)
      have hmin_lt : min s₁ s₂ < L y₁ := lt_of_le_of_lt (min_le_left _ _) hp₁.2.2
      linarith only [hs_eq, hlip, hm, hmin_lt]
  -- Bound horizontal increment `|g (s_low, y₁) - g (s_low, y₂)| ≤ 3 * M_y * ‖y₁ - y₂‖`.
  have hhoriz_inc : |g (s_low, y₁) - g (s_low, y₂)| ≤ 3 * M_y * ‖y₁ - y₂‖ := by
    let K_h : ℝ := 3 * M_y * ‖y₁ - y₂‖
    have hy_seg_cont : Continuous y_seg :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hg_θ_cont : ContinuousOn (fun θ => g (s_low, y_seg θ)) (Icc (0 : ℝ) 1) :=
      hg.continuousOn.comp (continuous_const.prodMk hy_seg_cont).continuousOn
        fun θ hθ => hsub_in_D _ (hy_seg_mem θ hθ)
    have hθ_deriv : ∀ θ ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun r => g (s_low, y_seg r))
          (∑ k : Fin 3, (y₂ k - y₁ k) * pderivY3 k g (s_low, y_seg θ)) θ := by
      intro θ hθ
      have hpθ_D := hsub_in_D _ (hy_seg_mem θ ⟨hθ.1.le, hθ.2.le⟩)
      have hdiff_g : DifferentiableAt ℝ g (s_low, y_seg θ) :=
        (hg.contDiffAt (A.h𝒟_open.mem_nhds hpθ_D)).differentiableAt (by simp)
      have hseg_eq : y_seg = fun r => ∑ k : Fin 3, ((1 - r) * y₁ k + r * y₂ k) • basisVec3 k := by
        ext r m
        rw [piLp_sum_apply, Finset.sum_eq_single m]
        · simp [y_seg]
        · intro k _ hne; simp [Ne.symm hne]
        · intro h; exact (h (Finset.mem_univ m)).elim
      have hy_d : HasDerivAt y_seg (∑ k : Fin 3, (y₂ k - y₁ k) • basisVec3 k) θ := by
        rw [hseg_eq]
        refine HasDerivAt.fun_sum fun k _ => ?_
        have h1a : HasDerivAt (fun r : ℝ => (1 - r) * y₁ k) ((0 - 1) * y₁ k) θ :=
          ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id' θ)).mul_const (y₁ k)
        have h1b : HasDerivAt (fun r : ℝ => r * y₂ k) (1 * y₂ k) θ :=
          (hasDerivAt_id' θ).mul_const (y₂ k)
        exact ((h1a.add h1b).congr_deriv (by ring)).smul_const (basisVec3 k)
      have hfd_z : HasFDerivAt (fun z : Vec3 => g (s_low, z))
          ((fderiv ℝ g (s_low, y_seg θ)).comp (ContinuousLinearMap.inr ℝ ℝ Vec3)) (y_seg θ) :=
        show HasFDerivAt (g ∘ Prod.mk s_low) _ (y_seg θ) from
          HasFDerivAt.comp (y_seg θ) hdiff_g.hasFDerivAt
            (hasFDerivAt_prodMk_right s_low (y_seg θ))
      have hcomp : HasDerivAt (fun r => g (s_low, y_seg r))
          (((fderiv ℝ g (s_low, y_seg θ)).comp (ContinuousLinearMap.inr ℝ ℝ Vec3))
            (∑ k : Fin 3, (y₂ k - y₁ k) • basisVec3 k)) θ :=
        hfd_z.comp_hasDerivAt θ hy_d
      refine hcomp.congr_deriv ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul]
      change (y₂ k - y₁ k) * fderiv ℝ g (s_low, y_seg θ) ((0 : ℝ), basisVec3 k) = _
      rw [← (contDiffOn_pderivY3_top A.h𝒟_open hg k).2.1 (s_low, y_seg θ) hpθ_D]
    have hθ_bd : ∀ θ ∈ Ioo (0 : ℝ) 1,
        |∑ k : Fin 3, (y₂ k - y₁ k) * pderivY3 k g (s_low, y_seg θ)| ≤ K_h := by
      intro θ hθ
      have hpθ_sub := hy_seg_mem θ ⟨hθ.1.le, hθ.2.le⟩
      have h1 := abs_finset_sum_le (Finset.univ : Finset (Fin 3))
        (fun k => (y₂ k - y₁ k) * pderivY3 k g (s_low, y_seg θ))
        (B := ‖y₁ - y₂‖ * M_y)
        (mul_nonneg (norm_nonneg _) hMy_nn)
        (fun k _ => by
          rw [abs_mul]
          have hk_le : |y₂ k - y₁ k| ≤ ‖y₁ - y₂‖ := by
            have heq : |y₂ k - y₁ k| = ‖(y₁ - y₂) k‖ := by
              rw [PiLp.sub_apply, Real.norm_eq_abs, abs_sub_comm]
            rw [heq]; exact PiLp.norm_apply_le (y₁ - y₂) k
          exact mul_le_mul hk_le (hdy_bd _ hpθ_sub k) (abs_nonneg _) (norm_nonneg _))
      dsimp only [K_h]
      have hrew : ((Finset.univ : Finset (Fin 3)).card : ℝ) * (‖y₁ - y₂‖ * M_y) =
          3 * M_y * ‖y₁ - y₂‖ := by simp; ring
      rwa [hrew] at h1
    have hup : g (s_low, y_seg 1) - K_h * 1 ≤ g (s_low, y_seg 0) - K_h * 0 := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun θ =>
          (∑ k : Fin 3, (y₂ k - y₁ k) * pderivY3 k g (s_low, y_seg θ)) - K_h)
        (convex_Icc 0 1) (hg_θ_cont.sub (continuousOn_const.mul continuousOn_id)) ?_ ?_
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
      · rw [interior_Icc]
        intro θ hθ
        have hd2 : HasDerivAt (fun r => K_h * r) K_h θ := by
          have h := (hasDerivAt_id θ).const_mul K_h
          rwa [mul_one] at h
        exact ((hθ_deriv θ hθ).sub hd2).hasDerivWithinAt
      · rw [interior_Icc]; intro θ hθ; linarith only [(abs_le.mp (hθ_bd θ hθ)).2]
    have hlo : g (s_low, y_seg 0) + K_h * 0 ≤ g (s_low, y_seg 1) + K_h * 1 := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun θ =>
          (∑ k : Fin 3, (y₂ k - y₁ k) * pderivY3 k g (s_low, y_seg θ)) + K_h)
        (convex_Icc 0 1) (hg_θ_cont.add (continuousOn_const.mul continuousOn_id)) ?_ ?_
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
      · rw [interior_Icc]
        intro θ hθ
        have hd2 : HasDerivAt (fun r => K_h * r) K_h θ := by
          have h := (hasDerivAt_id θ).const_mul K_h
          rwa [mul_one] at h
        exact ((hθ_deriv θ hθ).add hd2).hasDerivWithinAt
      · rw [interior_Icc]; intro θ hθ; linarith only [(abs_le.mp (hθ_bd θ hθ)).1]
    have hy0 : y_seg 0 = y₁ := by dsimp only [y_seg]; simp
    have hy1 : y_seg 1 = y₂ := by dsimp only [y_seg]; simp
    rw [hy0, hy1] at hup hlo
    exact abs_le.mpr ⟨by linarith only [hup], by linarith only [hlo]⟩
  -- Combine the 3 segments.
  have hv1 := hvert_inc hp₁.1 hslow_nn hslow_le1 hp₁.2.2
  have hv2 := hvert_inc hp₂.1 hslow_nn hslow_le2 hp₂.2.2
  have hsum_s : (s₁ - s_low) + (s₂ - s_low) ≤ |s₁ - s₂| + 4 * Real.sqrt Λ * ‖y₁ - y₂‖ := by
    have hge : min s₁ s₂ - 2 * Real.sqrt Λ * ‖y₁ - y₂‖ ≤ s_low := le_max_right _ _
    have hmin_abs : (s₁ - min s₁ s₂) + (s₂ - min s₁ s₂) = |s₁ - s₂| := by
      rcases le_total s₁ s₂ with h12 | h21
      · rw [min_eq_left h12, abs_of_nonpos (sub_nonpos.mpr h12)]; ring
      · rw [min_eq_right h21, abs_of_nonneg (sub_nonneg.mpr h21)]; ring
    linarith only [hge, hmin_abs]
  have hm_s := mul_le_mul_of_nonneg_left hsum_s hMs_nn
  have htri : |g p₁ - g p₂| ≤
      |g (s₁, y₁) - g (s_low, y₁)| + |g (s_low, y₁) - g (s_low, y₂)| +
        |g (s₂, y₂) - g (s_low, y₂)| := by
    have hp1_eq : p₁ = (s₁, y₁) := Prod.mk.eta.symm
    have hp2_eq : p₂ = (s₂, y₂) := Prod.mk.eta.symm
    rw [hp1_eq, hp2_eq]
    calc |g (s₁, y₁) - g (s₂, y₂)|
        = |(g (s₁, y₁) - g (s_low, y₁)) + (g (s_low, y₁) - g (s_low, y₂)) +
            (g (s_low, y₂) - g (s₂, y₂))| := by ring_nf
      _ ≤ |g (s₁, y₁) - g (s_low, y₁)| + |g (s_low, y₁) - g (s_low, y₂)| +
            |g (s_low, y₂) - g (s₂, y₂)| :=
          le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
      _ = |g (s₁, y₁) - g (s_low, y₁)| + |g (s_low, y₁) - g (s_low, y₂)| +
            |g (s₂, y₂) - g (s_low, y₂)| := by rw [abs_sub_comm (g (s_low, y₂))]
  linarith [htri, hv1, hv2, hhoriz_inc, hm_s]

set_option maxHeartbeats 400000 in
/-- **All-Order Continuous and Globally Lipschitz Jet Extension of the Synchronous Metric Up to
`s = L(y)` Including the Tip `(L y_tip, y_tip)` (`exists_syncMetric_all_order_continuous_jet_at_tip`)**:
Let `ρ_mid := (‖y_tip‖ + A.a) / 2` and `𝒟_closed := patchClosedSubgraphMid R A.𝒟_open A.Z ρ_mid`.
Then:
1. `‖y_tip‖ < ρ_mid < A.a` and `(L y_tip, y_tip) ∈ 𝒟_closed`;
2. Every jet component `patchSyncJetExt g4 A.Z i j m α` agrees with
   `iterTimeDeriv m (iterSpatialDeriv3 α (fun q => patchSyncMetric3 g4 A.Z q i j))` at all points of
   `𝒟_closed ∩ A.𝒟_open` (covering all `0 ≤ s < L(y)` and all off-tip boundary points `(L y, y)`),
   is symmetric in `(i, j)`, uniformly bounded, globally Lipschitz, and continuous on `𝒟_closed`,
   and satisfies exact vertical and horizontal Fundamental Theorem of Calculus identities across
   `𝒟_closed` up to `(L y_tip, y_tip)`;
3. The limiting `3 × 3` spatial metric `H_tip` at `(L y_tip, y_tip)` is symmetric, positive
   definite, and satisfies `(4 Λ)⁻¹ I ≤ H_tip ≤ 4 Λ I`. -/
theorem exists_syncMetric_all_order_continuous_jet_at_tip {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4)
    {y_tip : Vec3} (hy_tip : y_tip ∈ Metric.ball (0 : Vec3) A.a)
    (htip_tend0 : Filter.Tendsto (fun s => patchPos4 A.Z (s, y_tip))
      (nhdsWithin (patchStopTime R A.𝒟_open A.Z y_tip)
        (Iio (patchStopTime R A.𝒟_open A.Z y_tip)))
      (nhds (0 : SpacetimePt4)))
    (hoff_tip_lat : ∀ y ∈ Metric.ball (0 : Vec3) A.a, y ≠ y_tip →
      (patchStopTime R A.𝒟_open A.Z y, y) ∈ A.𝒟_open ∧
      patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y) ∈ shrinkingCone4 R ∧
      ‖spatialPart4 (patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y))‖ =
        -(patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y, y)) 0) :
    let g4 := dev.pullbackMetric Φ
    let L := patchStopTime R A.𝒟_open A.Z
    let ρ_mid : ℝ := (‖y_tip‖ + A.a) / 2
    let 𝒟_closed := patchClosedSubgraphMid R A.𝒟_open A.Z ρ_mid
    let H_tip : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j => patchSyncJetExt g4 A.Z i j 0 [] (L y_tip, y_tip)
    (‖y_tip‖ < ρ_mid ∧ ρ_mid < A.a ∧ (L y_tip, y_tip) ∈ 𝒟_closed) ∧
    (∀ (i j : Fin 3) (m : ℕ) (α : List (Fin 3)),
      (∀ p ∈ 𝒟_closed, p ∈ A.𝒟_open →
        patchSyncJetExt g4 A.Z i j m α p =
          iterTimeDeriv m (iterSpatialDeriv3 α
            (fun q => patchSyncMetric3 g4 A.Z q i j)) p) ∧
      (∀ p ∈ 𝒟_closed,
        patchSyncJetExt g4 A.Z i j m α p = patchSyncJetExt g4 A.Z j i m α p) ∧
      (∃ B_jet L_jet : ℝ, 0 ≤ B_jet ∧ 0 ≤ L_jet ∧
        (∀ p ∈ 𝒟_closed, |patchSyncJetExt g4 A.Z i j m α p| ≤ B_jet) ∧
        (∀ p₁ ∈ 𝒟_closed, ∀ p₂ ∈ 𝒟_closed,
          |patchSyncJetExt g4 A.Z i j m α p₁ - patchSyncJetExt g4 A.Z i j m α p₂| ≤
            L_jet * (|p₁.1 - p₂.1| + ‖p₁.2 - p₂.2‖)) ∧
        ContinuousOn (patchSyncJetExt g4 A.Z i j m α) 𝒟_closed) ∧
      (∀ y ∈ Metric.closedBall (0 : Vec3) ρ_mid, ∀ s₁ s₂ : ℝ,
        0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ L y →
          IntervalIntegrable
            (fun τ => patchSyncJetExt g4 A.Z i j (m + 1) α (τ, y)) volume s₁ s₂ ∧
          patchSyncJetExt g4 A.Z i j m α (s₂, y) -
              patchSyncJetExt g4 A.Z i j m α (s₁, y) =
            ∫ τ in s₁..s₂, patchSyncJetExt g4 A.Z i j (m + 1) α (τ, y)) ∧
      (∀ (s : ℝ) (y₁ y₂ : Vec3),
        0 ≤ s →
        y₁ ∈ Metric.closedBall (0 : Vec3) ρ_mid →
        y₂ ∈ Metric.closedBall (0 : Vec3) ρ_mid →
        (∀ θ ∈ Icc (0 : ℝ) 1, s ≤ L ((1 - θ) • y₁ + θ • y₂)) →
          patchSyncJetExt g4 A.Z i j m α (s, y₂) -
              patchSyncJetExt g4 A.Z i j m α (s, y₁) =
            ∫ θ in (0 : ℝ)..1,
              ∑ k : Fin 3, (y₂ k - y₁ k) *
                patchSyncJetExt g4 A.Z i j m (α ++ [k]) (s, (1 - θ) • y₁ + θ • y₂))) ∧
    (H_tip.IsSymm ∧ H_tip.PosDef ∧
      ∀ w : Fin 3 → ℝ,
        (4 * Λ)⁻¹ * (∑ i : Fin 3, (w i) ^ 2) ≤ dotProduct w (H_tip.mulVec w) ∧
        dotProduct w (H_tip.mulVec w) ≤ 4 * Λ * (∑ i : Fin 3, (w i) ^ 2)) := by
  intro g4 L ρ_mid 𝒟_closed H_tip
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  obtain ⟨hρ_bounds, hsub_props, hmixed_all⟩ :=
    all_order_syncMetric_mixed_bounds_mid dev hR hΛ W A hy_tip htip_tend0 hoff_tip_lat
  obtain ⟨hbasic, _, hint_ball, _, _, _⟩ :=
    patchStopTime_props_and_open_domain dev hΛ W A
  let 𝒟_sub := patchSubgraphMid R A.𝒟_open A.Z ρ_mid
  have hsub_in_D : ∀ p ∈ 𝒟_sub, p ∈ A.𝒟_open := fun p hp => (hsub_props p hp).1
  have hy_sub_ball : ∀ y ∈ Metric.closedBall (0 : Vec3) ρ_mid,
      y ∈ Metric.ball (0 : Vec3) A.a := fun y hy => by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hy) hρ_bounds.2
  have hy_tip_mid : y_tip ∈ Metric.closedBall (0 : Vec3) ρ_mid := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hρ_bounds.1.le
  have hL_tip_pos : 0 < L y_tip := (hint_ball y_tip hy_tip).1
  have htip_mem_closed : (L y_tip, y_tip) ∈ 𝒟_closed :=
    ⟨hy_tip_mid, hL_tip_pos.le, le_rfl⟩
  -- Symmetry of `patchSyncMetric3` on `A.𝒟_open`.
  have hZ_adm : ∀ p ∈ A.𝒟_open,
      state20Pos (A.Z p) ∈ windowAdmOpen4 W.toShrinkingVacuumEndWindow4 :=
    fun p hp => (A.hZ_star p hp).2.1
  obtain ⟨_, _, _, _, hsync_eq, _, _⟩ :=
    patch_gauss_and_jacobi_ode dev W.toShrinkingVacuumEndWindow4 A.a
      A.h𝒟_open A.hZ_cd A.hZ_zero A.hZ_star A.hZ_ode A.hZ_orth
  have hsync_symm_D : ∀ (i j : Fin 3), ∀ q ∈ A.𝒟_open,
      patchSyncMetric3 g4 A.Z q i j = patchSyncMetric3 g4 A.Z q j i := by
    intro i j q hq
    rw [hsync_eq q hq, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun A_idx _ => by
      dsimp only [Matrix.transpose_apply]; ring
  -- Core properties of `patchSyncJetExt` for arbitrary `(i, j, m, α)`.
  have hjet_core : ∀ (i j : Fin 3) (m : ℕ) (α : List (Fin 3)),
      (∀ y ∈ Metric.closedBall (0 : Vec3) ρ_mid, ∀ s₁ s₂ : ℝ,
        0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ L y →
          IntervalIntegrable
            (fun τ => iterTimeDeriv (m + 1) (iterSpatialDeriv3 α
              (fun q => patchSyncMetric3 g4 A.Z q i j)) (τ, y)) volume s₁ s₂) ∧
      (∀ p ∈ 𝒟_closed, p ∈ A.𝒟_open →
        patchSyncJetExt g4 A.Z i j m α p =
          iterTimeDeriv m (iterSpatialDeriv3 α
            (fun q => patchSyncMetric3 g4 A.Z q i j)) p) ∧
      (∀ p ∈ 𝒟_closed,
        patchSyncJetExt g4 A.Z i j m α p = patchSyncJetExt g4 A.Z j i m α p) ∧
      (∃ B_jet L_jet : ℝ, 0 ≤ B_jet ∧ 0 ≤ L_jet ∧
        (∀ p ∈ 𝒟_closed, |patchSyncJetExt g4 A.Z i j m α p| ≤ B_jet) ∧
        (∀ p₁ ∈ 𝒟_closed, ∀ p₂ ∈ 𝒟_closed,
          |patchSyncJetExt g4 A.Z i j m α p₁ - patchSyncJetExt g4 A.Z i j m α p₂| ≤
            L_jet * (|p₁.1 - p₂.1| + ‖p₁.2 - p₂.2‖)) ∧
        ContinuousOn (patchSyncJetExt g4 A.Z i j m α) 𝒟_closed) := by
    intro i j m α
    let g_fn := iterTimeDeriv m (iterSpatialDeriv3 α (fun q => patchSyncMetric3 g4 A.Z q i j))
    let dg_fn := iterTimeDeriv (m + 1) (iterSpatialDeriv3 α
      (fun q => patchSyncMetric3 g4 A.Z q i j))
    have hdg_eq : dg_fn = pderivS g_fn := iterTimeDeriv_succ_right m _
    obtain ⟨hg_cd, ⟨B_g, hBg_nn, hg_bd⟩⟩ := hmixed_all i j m α
    obtain ⟨hdg_cd, ⟨B_dg, hBdg_nn, hdg_bd⟩⟩ := hmixed_all i j (m + 1) α
    obtain ⟨M_y, hMy_nn, hdy_bd⟩ :=
      exists_uniform_bound_on_finset (Finset.univ : Finset (Fin 3))
        (P := fun k b_val => ∀ p ∈ 𝒟_sub, |pderivY3 k g_fn p| ≤ b_val)
        (fun _ _ _ _ hle hP p hp => le_trans (hP p hp) hle)
        (fun k _ => by
          obtain ⟨_, ⟨Bk, hBk_nn, hk_bd⟩⟩ := hmixed_all i j m (α ++ [k])
          have hsync_cd_k : ContDiffOn ℝ (⊤ : ℕ∞)
              (fun q => patchSyncMetric3 g4 A.Z q i j) A.𝒟_open :=
            (hmixed_all i j 0 []).1
          refine ⟨Bk, hBk_nn, fun p hp => ?_⟩
          have hpD := hsub_in_D p hp
          have hcomm : pderivY3 k g_fn p =
              iterTimeDeriv m (iterSpatialDeriv3 (α ++ [k])
                (fun q => patchSyncMetric3 g4 A.Z q i j)) p := by
            rw [iterTimeDeriv_congr_open A.h𝒟_open m
              (fun q _ => congrFun (iterSpatialDeriv3_append_singleton α k _) q) p hpD]
            have hbase_cd : ContDiffOn ℝ (⊤ : ℕ∞)
                (iterSpatialDeriv3 α (fun q => patchSyncMetric3 g4 A.Z q i j)) A.𝒟_open :=
              contDiffOn_iterSpatialDeriv3_top A.h𝒟_open α hsync_cd_k
            have hm_comm : ∀ r : ℕ, ∀ f : ℝ × Vec3 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f A.𝒟_open →
                ∀ q ∈ A.𝒟_open, pderivY3 k (iterTimeDeriv r f) q =
                  iterTimeDeriv r (pderivY3 k f) q := by
              intro r; induction r with
              | zero => intro _ _ _ _; rfl
              | succ r ihr =>
                  intro f hf q hq
                  rw [iterTimeDeriv, ihr (pderivS f) (contDiffOn_pderivS_top A.h𝒟_open hf).2.2 q hq,
                    iterTimeDeriv]
                  exact (iterTimeDeriv_congr_open A.h𝒟_open r
                    (fun s hs => ((pderivS_pderivY3_comm A.h𝒟_open hf k).2 s hs).symm) q hq)
            exact hm_comm m _ hbase_cd p hpD
          rw [hcomm]
          exact hk_bd p hp)
    -- 1. IntervalIntegrable of `dg_fn (·, y)` on `s₁..s₂` (`0 ≤ s₁ ≤ s₂ ≤ L y`).
    have hint_dg : ∀ y ∈ Metric.closedBall (0 : Vec3) ρ_mid, ∀ s₁ s₂ : ℝ,
        0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ L y →
          IntervalIntegrable (fun τ => dg_fn (τ, y)) volume s₁ s₂ := by
      intro y hy s₁ s₂ hs₁ hs12 hs₂
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs12]
      have hsub_oo : ∀ τ ∈ Ioo s₁ s₂, (τ, y) ∈ 𝒟_sub := fun τ hτ =>
        ⟨hy, le_trans hs₁ hτ.1.le, lt_of_lt_of_le hτ.2 hs₂⟩
      have hcont_oo : ContinuousOn (fun τ => dg_fn (τ, y)) (Ioo s₁ s₂) :=
        hdg_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun τ hτ => hsub_in_D _ (hsub_oo τ hτ)
      have hint_oo : IntegrableOn (fun τ => dg_fn (τ, y)) (Ioo s₁ s₂) volume :=
        (integrableOn_const (C := B_dg) (hs := measure_Ioo_lt_top.ne)).mono'
          (hcont_oo.aestronglyMeasurable measurableSet_Ioo)
          (ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ => by
            rw [Real.norm_eq_abs]; exact hdg_bd (τ, y) (hsub_oo τ hτ))
      dsimp only [IntegrableOn] at hint_oo ⊢
      rwa [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    -- 2. Exact agreement on `𝒟_closed ∩ A.𝒟_open` (including all of `𝒟_sub` and off-tip `L y`).
    have hagree : ∀ p ∈ 𝒟_closed, p ∈ A.𝒟_open →
        patchSyncJetExt g4 A.Z i j m α p = g_fn p := by
      intro p hp hpD
      have hseg_D : ∀ τ ∈ Set.uIcc (0 : ℝ) p.1, (τ, p.2) ∈ A.𝒟_open := by
        rw [Set.uIcc_of_le hp.2.1]
        intro τ hτ
        rcases eq_or_lt_of_le hp.2.1 with hs0 | hs_pos
        · have hτ0 : τ = 0 := le_antisymm (le_trans hτ.2 hs0.symm.le) hτ.1
          subst hτ0
          exact (hsub_props (0, p.2) ⟨hp.1, le_rfl, (hint_ball p.2 (hy_sub_ball p.2 hp.1)).1⟩).1
        · have hθ : τ / p.1 ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg hτ.1 hs_pos.le, (div_le_one hs_pos).mpr hτ.2⟩
          have hst := (A.hZ_star p hpD).2.2 (τ / p.1) hθ
          simpa only [div_mul_cancel₀ τ hs_pos.ne'] using hst
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun τ => g_fn (τ, p.2))
        (f' := fun τ => dg_fn (τ, p.2))
        (fun τ hτ => by
          rw [hdg_eq]
          exact (contDiffOn_pderivS_top A.h𝒟_open hg_cd).1 (τ, p.2) (hseg_D τ hτ))
        (hint_dg p.2 hp.1 0 p.1 le_rfl hp.2.1 hp.2.2)
      dsimp only [patchSyncJetExt]
      change g_fn (0, p.2) + ∫ τ in (0 : ℝ)..p.1, dg_fn (τ, p.2) = g_fn p
      rw [hftc, add_sub_cancel, Prod.mk.eta]
    -- 3. Symmetry in `(i, j)` on `𝒟_closed`.
    have hsymm_ij : ∀ p ∈ 𝒟_closed,
        patchSyncJetExt g4 A.Z i j m α p = patchSyncJetExt g4 A.Z j i m α p := by
      intro p hp
      have h0_D : ((0 : ℝ), p.2) ∈ A.𝒟_open :=
        (hsub_props (0, p.2) ⟨hp.1, le_rfl, (hint_ball p.2 (hy_sub_ball p.2 hp.1)).1⟩).1
      have hbase_eq : ∀ (r : ℕ), ∀ q ∈ A.𝒟_open,
          iterTimeDeriv r (iterSpatialDeriv3 α
            (fun q' => patchSyncMetric3 g4 A.Z q' i j)) q =
          iterTimeDeriv r (iterSpatialDeriv3 α
            (fun q' => patchSyncMetric3 g4 A.Z q' j i)) q :=
        fun r => iterTimeDeriv_congr_open A.h𝒟_open r
          (iterSpatialDeriv3_congr_open A.h𝒟_open α (hsync_symm_D i j))
      dsimp only [patchSyncJetExt]
      refine congrArg₂ (· + ·) (hbase_eq m (0, p.2) h0_D) ?_
      rw [intervalIntegral.integral_of_le hp.2.1, intervalIntegral.integral_of_le hp.2.1,
        ← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun τ hτ =>
        hbase_eq (m + 1) (τ, p.2)
          (hsub_in_D _ ⟨hp.1, hτ.1.le, lt_of_lt_of_le hτ.2 hp.2.2⟩)
    -- 4. Vertical increment bound on `𝒟_closed`: `|J_jet (s₂, y) - J_jet (s₁, y)| ≤ B_dg * (s₂ - s₁)`.
    have hvert_closed : ∀ y ∈ Metric.closedBall (0 : Vec3) ρ_mid, ∀ s₁ s₂ : ℝ,
        0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ L y →
          |patchSyncJetExt g4 A.Z i j m α (s₂, y) -
            patchSyncJetExt g4 A.Z i j m α (s₁, y)| ≤ B_dg * (s₂ - s₁) := by
      intro y hy s₁ s₂ hs₁ hs12 hs₂
      have hdiff_int : patchSyncJetExt g4 A.Z i j m α (s₂, y) -
          patchSyncJetExt g4 A.Z i j m α (s₁, y) =
          ∫ τ in s₁..s₂, dg_fn (τ, y) := by
        dsimp only [patchSyncJetExt]
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hint_dg y hy 0 s₁ le_rfl hs₁ (le_trans hs12 hs₂))
          (hint_dg y hy s₁ s₂ hs₁ hs12 hs₂)
        change (g_fn (0, y) + ∫ τ in (0 : ℝ)..s₂, dg_fn (τ, y)) -
          (g_fn (0, y) + ∫ τ in (0 : ℝ)..s₁, dg_fn (τ, y)) = _
        linarith only [hadj]
      rw [hdiff_int, intervalIntegral.integral_of_le hs12,
        ← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        ← Real.norm_eq_abs]
      calc ‖∫ τ in Ioo s₁ s₂, dg_fn (τ, y)‖
          ≤ B_dg * (volume : Measure ℝ).real (Ioo s₁ s₂) :=
            MeasureTheory.norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top fun τ hτ => by
              rw [Real.norm_eq_abs]
              exact hdg_bd (τ, y) ⟨hy, le_trans hs₁ hτ.1.le, lt_of_lt_of_le hτ.2 hs₂⟩
        _ = B_dg * (s₂ - s₁) := by
            simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hs12)]
    -- 5. Global Lipschitzness, uniform bound, and continuity on `𝒟_closed`.
    have hsub_lip := subgraphMid_three_segment_lipschitz dev hΛ W A hρ_bounds.2 hsub_in_D
      hg_cd hBdg_nn hMy_nn
      (fun p hp => by rw [← hdg_eq]; exact hdg_bd p hp)
      (fun p hp k => hdy_bd k (Finset.mem_univ k) p hp)
    let L_jet : ℝ := max B_dg (4 * Real.sqrt Λ * B_dg + 3 * M_y)
    have hLjet_nn : 0 ≤ L_jet := le_max_of_le_left hBdg_nn
    have hclosed_lip : ∀ p₁ ∈ 𝒟_closed, ∀ p₂ ∈ 𝒟_closed,
        |patchSyncJetExt g4 A.Z i j m α p₁ - patchSyncJetExt g4 A.Z i j m α p₂| ≤
          L_jet * (|p₁.1 - p₂.1| + ‖p₁.2 - p₂.2‖) := by
      intro p₁ hp₁ p₂ hp₂
      refine le_of_forall_pos_le_add fun ε hε => ?_
      let δ : ℝ := ε / (2 * (L_jet + B_dg + 1))
      have hδ_pos : 0 < δ := div_pos hε (by positivity)
      let s₁' : ℝ := max 0 (p₁.1 - δ)
      let s₂' : ℝ := max 0 (p₂.1 - δ)
      have hs₁'_sub : (s₁', p₁.2) ∈ 𝒟_sub := by
        refine ⟨hp₁.1, le_max_left _ _, ?_⟩
        change max 0 (p₁.1 - δ) < L p₁.2
        rcases le_or_gt (p₁.1 - δ) 0 with hle0 | hgt0
        · rw [max_eq_left hle0]; exact (hint_ball p₁.2 (hy_sub_ball p₁.2 hp₁.1)).1
        · rw [max_eq_right hgt0.le]; linarith only [hp₁.2.2, hδ_pos]
      have hs₂'_sub : (s₂', p₂.2) ∈ 𝒟_sub := by
        refine ⟨hp₂.1, le_max_left _ _, ?_⟩
        change max 0 (p₂.1 - δ) < L p₂.2
        rcases le_or_gt (p₂.1 - δ) 0 with hle0 | hgt0
        · rw [max_eq_left hle0]; exact (hint_ball p₂.2 (hy_sub_ball p₂.2 hp₂.1)).1
        · rw [max_eq_right hgt0.le]; linarith only [hp₂.2.2, hδ_pos]
      have hs₁'_le : s₁' ≤ p₁.1 := max_le hp₁.2.1 (by linarith only [hδ_pos])
      have hs₂'_le : s₂' ≤ p₂.1 := max_le hp₂.2.1 (by linarith only [hδ_pos])
      have hgap1 : p₁.1 - s₁' ≤ δ := by
        have h : p₁.1 - δ ≤ s₁' := le_max_right _ _
        linarith only [h]
      have hgap2 : p₂.1 - s₂' ≤ δ := by
        have h : p₂.1 - δ ≤ s₂' := le_max_right _ _
        linarith only [h]
      have hv1 := le_trans (hvert_closed p₁.2 hp₁.1 s₁' p₁.1 (le_max_left _ _) hs₁'_le hp₁.2.2)
        (mul_le_mul_of_nonneg_left hgap1 hBdg_nn)
      have hv2 := le_trans (hvert_closed p₂.2 hp₂.1 s₂' p₂.1 (le_max_left _ _) hs₂'_le hp₂.2.2)
        (mul_le_mul_of_nonneg_left hgap2 hBdg_nn)
      have hmid : |g_fn (s₁', p₁.2) - g_fn (s₂', p₂.2)| ≤
          B_dg * |s₁' - s₂'| + (4 * Real.sqrt Λ * B_dg + 3 * M_y) * ‖p₁.2 - p₂.2‖ :=
        hsub_lip (s₁', p₁.2) hs₁'_sub (s₂', p₂.2) hs₂'_sub
      rw [← hagree (s₁', p₁.2) ⟨hp₁.1, hs₁'_sub.2.1, hs₁'_sub.2.2.le⟩ (hsub_in_D _ hs₁'_sub),
        ← hagree (s₂', p₂.2) ⟨hp₂.1, hs₂'_sub.2.1, hs₂'_sub.2.2.le⟩ (hsub_in_D _ hs₂'_sub)] at hmid
      have hmid_L : |patchSyncJetExt g4 A.Z i j m α (s₁', p₁.2) -
          patchSyncJetExt g4 A.Z i j m α (s₂', p₂.2)| ≤
          L_jet * (|s₁' - s₂'| + ‖p₁.2 - p₂.2‖) := by
        have hm1 : B_dg * |s₁' - s₂'| ≤ L_jet * |s₁' - s₂'| :=
          mul_le_mul_of_nonneg_right (le_max_left B_dg (4 * Real.sqrt Λ * B_dg + 3 * M_y))
            (abs_nonneg (s₁' - s₂'))
        have hm2 : (4 * Real.sqrt Λ * B_dg + 3 * M_y) * ‖p₁.2 - p₂.2‖ ≤ L_jet * ‖p₁.2 - p₂.2‖ :=
          mul_le_mul_of_nonneg_right (le_max_right B_dg (4 * Real.sqrt Λ * B_dg + 3 * M_y))
            (norm_nonneg (p₁.2 - p₂.2))
        linarith only [hmid, hm1, hm2]
      have habs_s' : |s₁' - s₂'| ≤ |p₁.1 - p₂.1| + 2 * δ := by
        have h1 : (s₁' - s₂') = (p₁.1 - p₂.1) - (p₁.1 - s₁') + (p₂.1 - s₂') := by ring
        rw [h1]
        have ha : |(p₁.1 - p₂.1) - (p₁.1 - s₁') + (p₂.1 - s₂')| ≤
            |p₁.1 - p₂.1| + |p₁.1 - s₁'| + |p₂.1 - s₂'| :=
          le_trans (abs_add_le _ _) (add_le_add (abs_sub _ _) le_rfl)
        rw [abs_of_nonneg (sub_nonneg.mpr hs₁'_le),
          abs_of_nonneg (sub_nonneg.mpr hs₂'_le)] at ha
        linarith only [ha, hgap1, hgap2]
      have hm_abs := mul_le_mul_of_nonneg_left
        (add_le_add habs_s' (le_rfl : ‖p₁.2 - p₂.2‖ ≤ ‖p₁.2 - p₂.2‖)) hLjet_nn
      have hp1_eta : p₁ = (p₁.1, p₁.2) := Prod.mk.eta.symm
      have hp2_eta : p₂ = (p₂.1, p₂.2) := Prod.mk.eta.symm
      have htri : |patchSyncJetExt g4 A.Z i j m α p₁ - patchSyncJetExt g4 A.Z i j m α p₂| ≤
          |patchSyncJetExt g4 A.Z i j m α (p₁.1, p₁.2) -
              patchSyncJetExt g4 A.Z i j m α (s₁', p₁.2)| +
            |patchSyncJetExt g4 A.Z i j m α (s₁', p₁.2) -
              patchSyncJetExt g4 A.Z i j m α (s₂', p₂.2)| +
            |patchSyncJetExt g4 A.Z i j m α (p₂.1, p₂.2) -
              patchSyncJetExt g4 A.Z i j m α (s₂', p₂.2)| := by
        nth_rw 1 [hp1_eta, hp2_eta]
        calc |patchSyncJetExt g4 A.Z i j m α (p₁.1, p₁.2) -
                patchSyncJetExt g4 A.Z i j m α (p₂.1, p₂.2)|
            = |(patchSyncJetExt g4 A.Z i j m α (p₁.1, p₁.2) -
                  patchSyncJetExt g4 A.Z i j m α (s₁', p₁.2)) +
                (patchSyncJetExt g4 A.Z i j m α (s₁', p₁.2) -
                  patchSyncJetExt g4 A.Z i j m α (s₂', p₂.2)) +
                (patchSyncJetExt g4 A.Z i j m α (s₂', p₂.2) -
                  patchSyncJetExt g4 A.Z i j m α (p₂.1, p₂.2))| := by ring_nf
          _ ≤ |patchSyncJetExt g4 A.Z i j m α (p₁.1, p₁.2) -
                  patchSyncJetExt g4 A.Z i j m α (s₁', p₁.2)| +
                |patchSyncJetExt g4 A.Z i j m α (s₁', p₁.2) -
                  patchSyncJetExt g4 A.Z i j m α (s₂', p₂.2)| +
                |patchSyncJetExt g4 A.Z i j m α (s₂', p₂.2) -
                  patchSyncJetExt g4 A.Z i j m α (p₂.1, p₂.2)| :=
              le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
          _ = _ := by rw [abs_sub_comm (patchSyncJetExt g4 A.Z i j m α (s₂', p₂.2))]
      have hδ_err : 2 * B_dg * δ + 2 * L_jet * δ ≤ ε := by
        have hpos_d : 0 < L_jet + B_dg + 1 := by positivity
        have heq_d : 2 * (L_jet + B_dg) * δ = (L_jet + B_dg) / (L_jet + B_dg + 1) * ε := by
          dsimp only [δ]; field_simp [hpos_d.ne']
        have hdiv_le1 : (L_jet + B_dg) / (L_jet + B_dg + 1) ≤ 1 :=
          (div_le_one hpos_d).mpr (by linarith)
        have hm_e := mul_le_of_le_one_left hε.le hdiv_le1
        linarith [heq_d, hm_e]
      linarith [htri, hv1, hv2, hmid_L, hm_abs, hδ_err]
    have hclosed_cont : ContinuousOn (patchSyncJetExt g4 A.Z i j m α) 𝒟_closed := by
      rw [Metric.continuousOn_iff]
      intro p₁ hp₁ ε hε
      refine ⟨ε / (2 * (L_jet + 1)), div_pos hε (by linarith only [hLjet_nn]),
        fun p₂ hp₂ hdist => ?_⟩
      rw [Real.dist_eq]
      have hd1 : |p₂.1 - p₁.1| ≤ dist p₂ p₁ := by
        rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
      have hd2 : ‖p₂.2 - p₁.2‖ ≤ dist p₂ p₁ := by
        rw [Prod.dist_eq, ← dist_eq_norm]; exact le_max_right _ _
      have hlip12 := hclosed_lip p₂ hp₂ p₁ hp₁
      have hm := mul_le_mul_of_nonneg_left (add_le_add hd1 hd2) hLjet_nn
      have hlt : L_jet * (dist p₂ p₁ + dist p₂ p₁) < ε := by
        have hpos_d : 0 < L_jet + 1 := by linarith only [hLjet_nn]
        have hm2 := mul_lt_mul_of_pos_left hdist
          (by linarith only [hLjet_nn] : (0 : ℝ) < 2 * (L_jet + 1))
        have hrhs : 2 * (L_jet + 1) * (ε / (2 * (L_jet + 1))) = ε := by
          field_simp [hpos_d.ne']
        rw [hrhs] at hm2
        have hle_d : L_jet * (dist p₂ p₁ + dist p₂ p₁) ≤ 2 * (L_jet + 1) * dist p₂ p₁ := by
          have hd_nn : 0 ≤ dist p₂ p₁ := dist_nonneg
          linarith [hd_nn]
        exact lt_of_le_of_lt hle_d hm2
      exact lt_of_le_of_lt (le_trans hlip12 hm) hlt
    have hclosed_bd : ∃ B_jet : ℝ, 0 ≤ B_jet ∧
        ∀ p ∈ 𝒟_closed, |patchSyncJetExt g4 A.Z i j m α p| ≤ B_jet := by
      refine ⟨B_g + B_dg * (Λ * A.a),
        add_nonneg hBg_nn (mul_nonneg hBdg_nn (mul_nonneg hΛ_pos.le A.ha_pos.le)),
        fun p hp => ?_⟩
      have h0_sub : ((0 : ℝ), p.2) ∈ 𝒟_sub :=
        ⟨hp.1, le_rfl, (hint_ball p.2 (hy_sub_ball p.2 hp.1)).1⟩
      have h0_val : |patchSyncJetExt g4 A.Z i j m α (0, p.2)| ≤ B_g := by
        rw [hagree (0, p.2) ⟨hp.1, le_rfl, h0_sub.2.2.le⟩ (hsub_in_D _ h0_sub)]
        exact hg_bd (0, p.2) h0_sub
      have hv := hvert_closed p.2 hp.1 0 p.1 le_rfl hp.2.1 hp.2.2
      rw [sub_zero] at hv
      have hs_le : p.1 ≤ Λ * A.a :=
        le_trans hp.2.2 (hbasic p.2 (Metric.ball_subset_closedBall (hy_sub_ball p.2 hp.1))).2.2.2.2
      have hm_s := mul_le_mul_of_nonneg_left hs_le hBdg_nn
      have hp_eta : p = (p.1, p.2) := Prod.mk.eta.symm
      rw [hp_eta]
      have htri : |patchSyncJetExt g4 A.Z i j m α (p.1, p.2)| ≤
          |patchSyncJetExt g4 A.Z i j m α (0, p.2)| +
            |patchSyncJetExt g4 A.Z i j m α (p.1, p.2) -
              patchSyncJetExt g4 A.Z i j m α (0, p.2)| := by
        calc |patchSyncJetExt g4 A.Z i j m α (p.1, p.2)|
            = |patchSyncJetExt g4 A.Z i j m α (0, p.2) +
                (patchSyncJetExt g4 A.Z i j m α (p.1, p.2) -
                  patchSyncJetExt g4 A.Z i j m α (0, p.2))| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      linarith only [htri, h0_val, hv, hm_s]
    obtain ⟨B_jet, hBjet_nn, hBjet_bd⟩ := hclosed_bd
    exact ⟨hint_dg, hagree, hsymm_ij,
      ⟨B_jet, L_jet, hBjet_nn, hLjet_nn, hBjet_bd, hclosed_lip, hclosed_cont⟩⟩
  -- Assemble all 5 jet properties + tip PosDef.
  refine ⟨⟨hρ_bounds.1, hρ_bounds.2, htip_mem_closed⟩, fun i j m α => ?_, ?_⟩
  · obtain ⟨hint_dg, hagree, hsymm_ij, hlip_pack⟩ := hjet_core i j m α
    obtain ⟨_, hagree_next, _, _, _, _, _, _, _, hcont_next⟩ := hjet_core i j (m + 1) α
    refine ⟨hagree, hsymm_ij, hlip_pack, ?_, ?_⟩
    · -- Vertical FTC on `[s₁, s₂] ⊆ [0, L y]`.
      intro y hy s₁ s₂ hs₁ hs12 hs₂
      have hseg_cl : ∀ τ ∈ Set.uIcc s₁ s₂, (τ, y) ∈ 𝒟_closed := by
        rw [Set.uIcc_of_le hs12]
        exact fun τ hτ => ⟨hy, le_trans hs₁ hτ.1, le_trans hτ.2 hs₂⟩
      have hint_ext : IntervalIntegrable
          (fun τ => patchSyncJetExt g4 A.Z i j (m + 1) α (τ, y)) volume s₁ s₂ :=
        (hcont_next.comp (continuous_id.prodMk continuous_const).continuousOn
          hseg_cl).intervalIntegrable
      refine ⟨hint_ext, ?_⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hint_dg y hy 0 s₁ le_rfl hs₁ (le_trans hs12 hs₂))
        (hint_dg y hy s₁ s₂ hs₁ hs12 hs₂)
      have hsub_eq : patchSyncJetExt g4 A.Z i j m α (s₂, y) -
          patchSyncJetExt g4 A.Z i j m α (s₁, y) =
          ∫ τ in s₁..s₂,
            iterTimeDeriv (m + 1) (iterSpatialDeriv3 α
              (fun q => patchSyncMetric3 g4 A.Z q i j)) (τ, y) := by
        dsimp only [patchSyncJetExt]
        linarith only [hadj]
      rw [hsub_eq, intervalIntegral.integral_of_le hs12, intervalIntegral.integral_of_le hs12,
        ← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun τ hτ => by
        have hτ_sub : (τ, y) ∈ 𝒟_sub :=
          ⟨hy, le_trans hs₁ hτ.1.le, lt_of_lt_of_le hτ.2 hs₂⟩
        exact (hagree_next (τ, y) ⟨hy, hτ_sub.2.1, hτ_sub.2.2.le⟩ (hsub_in_D _ hτ_sub)).symm
    · -- Horizontal FTC across any spatial segment in `𝒟_closed` via `s' = max 0 (s - ε)`.
      intro s y₁ y₂ hs hy₁ hy₂ hseg_L
      obtain ⟨_, L_0, _, hL0_nn, _, hlip_0, _⟩ := hlip_pack
      obtain ⟨L_k_max, hLk_nn, hLk_all⟩ :=
        exists_uniform_bound_on_finset (Finset.univ : Finset (Fin 3))
          (P := fun k b_val =>
            (∀ p₁ ∈ 𝒟_closed, ∀ p₂ ∈ 𝒟_closed,
              |patchSyncJetExt g4 A.Z i j m (α ++ [k]) p₁ -
                patchSyncJetExt g4 A.Z i j m (α ++ [k]) p₂| ≤
                b_val * (|p₁.1 - p₂.1| + ‖p₁.2 - p₂.2‖)) ∧
            ContinuousOn (patchSyncJetExt g4 A.Z i j m (α ++ [k])) 𝒟_closed ∧
            (∀ p ∈ 𝒟_closed, p ∈ A.𝒟_open →
              patchSyncJetExt g4 A.Z i j m (α ++ [k]) p =
                iterTimeDeriv m (iterSpatialDeriv3 (α ++ [k])
                  (fun q => patchSyncMetric3 g4 A.Z q i j)) p))
          (fun k _ _ _ hle hP =>
            ⟨fun p₁ hp₁ p₂ hp₂ => le_trans (hP.1 p₁ hp₁ p₂ hp₂)
              (mul_le_mul_of_nonneg_right hle (by positivity)), hP.2⟩)
          (fun k _ => by
            obtain ⟨_, hag_k, _, _, Lk, _, hLk_nn, _, hlip_k, hcont_k⟩ :=
              hjet_core i j m (α ++ [k])
            exact ⟨Lk, hLk_nn, hlip_k, hcont_k, hag_k⟩)
      let y_seg : ℝ → Vec3 := fun θ => (1 - θ) • y₁ + θ • y₂
      have hy_seg_cont : Continuous y_seg :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hy_seg_mid : ∀ θ ∈ Icc (0 : ℝ) 1, y_seg θ ∈ Metric.closedBall (0 : Vec3) ρ_mid :=
        fun θ hθ => convex_closedBall 0 ρ_mid hy₁ hy₂ (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
      let LHS := patchSyncJetExt g4 A.Z i j m α (s, y₂) -
        patchSyncJetExt g4 A.Z i j m α (s, y₁)
      let RHS := ∫ θ in (0 : ℝ)..1,
        ∑ k : Fin 3, (y₂ k - y₁ k) *
          patchSyncJetExt g4 A.Z i j m (α ++ [k]) (s, y_seg θ)
      suffices hzero : |LHS - RHS| ≤ 0 by
        exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      let K_err : ℝ := 2 * L_0 + 3 * ‖y₂ - y₁‖ * L_k_max + 1
      have hKerr_pos : 0 < K_err := by dsimp only [K_err]; positivity
      let δ : ℝ := ε / K_err
      have hδ_pos : 0 < δ := div_pos hε hKerr_pos
      let s' : ℝ := max 0 (s - δ)
      have hs'_nn : 0 ≤ s' := le_max_left _ _
      have hs'_le_s : s' ≤ s := max_le hs (by linarith only [hδ_pos])
      have hs_gap : |s - s'| ≤ δ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hs'_le_s)]
        have h1 : s - δ ≤ s' := le_max_right _ _
        linarith only [h1]
      have hseg_s'_sub : ∀ θ ∈ Icc (0 : ℝ) 1, (s', y_seg θ) ∈ 𝒟_sub := by
        intro θ hθ
        refine ⟨hy_seg_mid θ hθ, hs'_nn, ?_⟩
        change max 0 (s - δ) < L (y_seg θ)
        rcases le_or_gt (s - δ) 0 with hle0 | hgt0
        · rw [max_eq_left hle0]
          exact (hint_ball (y_seg θ) (hy_sub_ball _ (hy_seg_mid θ hθ))).1
        · rw [max_eq_right hgt0.le]
          linarith only [hseg_L θ hθ, hδ_pos]
      -- Ordinary 1D FTC at height `s'` inside `A.𝒟_open`.
      let g_fn := iterTimeDeriv m (iterSpatialDeriv3 α (fun q => patchSyncMetric3 g4 A.Z q i j))
      have hg_cd := (hmixed_all i j m α).1
      have hsync_cd_base : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun q => patchSyncMetric3 g4 A.Z q i j) A.𝒟_open := (hmixed_all i j 0 []).1
      have hm_comm_k : ∀ k : Fin 3, ∀ q ∈ A.𝒟_open,
          pderivY3 k g_fn q =
            iterTimeDeriv m (iterSpatialDeriv3 (α ++ [k])
              (fun q' => patchSyncMetric3 g4 A.Z q' i j)) q := by
        intro k q hq
        rw [iterTimeDeriv_congr_open A.h𝒟_open m
          (fun r _ => congrFun (iterSpatialDeriv3_append_singleton α k _) r) q hq]
        have hbase_cd : ContDiffOn ℝ (⊤ : ℕ∞)
            (iterSpatialDeriv3 α (fun q' => patchSyncMetric3 g4 A.Z q' i j)) A.𝒟_open :=
          contDiffOn_iterSpatialDeriv3_top A.h𝒟_open α hsync_cd_base
        have hm_c : ∀ r : ℕ, ∀ f : ℝ × Vec3 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f A.𝒟_open →
            ∀ x ∈ A.𝒟_open, pderivY3 k (iterTimeDeriv r f) x =
              iterTimeDeriv r (pderivY3 k f) x := by
          intro r; induction r with
          | zero => intro _ _ _ _; rfl
          | succ r ihr =>
              intro f hf x hx
              rw [iterTimeDeriv, ihr (pderivS f) (contDiffOn_pderivS_top A.h𝒟_open hf).2.2 x hx,
                iterTimeDeriv]
              exact iterTimeDeriv_congr_open A.h𝒟_open r
                (fun z hz => ((pderivS_pderivY3_comm A.h𝒟_open hf k).2 z hz).symm) x hx
        exact hm_c m _ hbase_cd q hq
      have hθ_hd : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun r => g_fn (s', y_seg r))
            (∑ k : Fin 3, (y₂ k - y₁ k) *
              patchSyncJetExt g4 A.Z i j m (α ++ [k]) (s', y_seg θ)) θ := by
        rw [Set.uIcc_of_le zero_le_one]
        intro θ hθ
        have hpθ_sub := hseg_s'_sub θ hθ
        have hpθ_D := hsub_in_D _ hpθ_sub
        have hdiff_g : DifferentiableAt ℝ g_fn (s', y_seg θ) :=
          (hg_cd.contDiffAt (A.h𝒟_open.mem_nhds hpθ_D)).differentiableAt (by simp)
        have hseg_eq : y_seg = fun r => ∑ k : Fin 3, ((1 - r) * y₁ k + r * y₂ k) • basisVec3 k := by
          ext r m₀
          rw [piLp_sum_apply, Finset.sum_eq_single m₀]
          · simp [y_seg]
          · intro k _ hne; simp [Ne.symm hne]
          · intro h; exact (h (Finset.mem_univ m₀)).elim
        have hy_d : HasDerivAt y_seg (∑ k : Fin 3, (y₂ k - y₁ k) • basisVec3 k) θ := by
          rw [hseg_eq]
          refine HasDerivAt.fun_sum fun k _ => ?_
          have h1a : HasDerivAt (fun r : ℝ => (1 - r) * y₁ k) ((0 - 1) * y₁ k) θ :=
            ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id' θ)).mul_const (y₁ k)
          have h1b : HasDerivAt (fun r : ℝ => r * y₂ k) (1 * y₂ k) θ :=
            (hasDerivAt_id' θ).mul_const (y₂ k)
          exact ((h1a.add h1b).congr_deriv (by ring)).smul_const (basisVec3 k)
        have hfd_z : HasFDerivAt (fun z : Vec3 => g_fn (s', z))
            ((fderiv ℝ g_fn (s', y_seg θ)).comp (ContinuousLinearMap.inr ℝ ℝ Vec3)) (y_seg θ) :=
          show HasFDerivAt (g_fn ∘ Prod.mk s') _ (y_seg θ) from
            HasFDerivAt.comp (y_seg θ) hdiff_g.hasFDerivAt
              (hasFDerivAt_prodMk_right s' (y_seg θ))
        have hcomp : HasDerivAt (fun r => g_fn (s', y_seg r))
            (((fderiv ℝ g_fn (s', y_seg θ)).comp (ContinuousLinearMap.inr ℝ ℝ Vec3))
              (∑ k : Fin 3, (y₂ k - y₁ k) • basisVec3 k)) θ :=
          hfd_z.comp_hasDerivAt θ hy_d
        refine hcomp.congr_deriv ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, smul_eq_mul]
        change (y₂ k - y₁ k) * fderiv ℝ g_fn (s', y_seg θ) ((0 : ℝ), basisVec3 k) = _
        rw [← (contDiffOn_pderivY3_top A.h𝒟_open hg_cd k).2.1 (s', y_seg θ) hpθ_D,
          hm_comm_k k (s', y_seg θ) hpθ_D,
          ← (hLk_all k (Finset.mem_univ k)).2.2 (s', y_seg θ)
            ⟨hpθ_sub.1, hpθ_sub.2.1, hpθ_sub.2.2.le⟩ hpθ_D]
      have hint_s' : IntervalIntegrable
          (fun θ => ∑ k : Fin 3, (y₂ k - y₁ k) *
            patchSyncJetExt g4 A.Z i j m (α ++ [k]) (s', y_seg θ)) volume 0 1 :=
        (continuousOn_finset_sum_real Finset.univ fun k _ =>
          continuousOn_const.mul ((hLk_all k (Finset.mem_univ k)).2.1.comp
            (continuous_const.prodMk hy_seg_cont).continuousOn
            (by rw [Set.uIcc_of_le zero_le_one]
                exact fun θ hθ => ⟨hy_seg_mid θ hθ, hs'_nn, (hseg_s'_sub θ hθ).2.2.le⟩))).intervalIntegrable
      have hint_s : IntervalIntegrable
          (fun θ => ∑ k : Fin 3, (y₂ k - y₁ k) *
            patchSyncJetExt g4 A.Z i j m (α ++ [k]) (s, y_seg θ)) volume 0 1 :=
        (continuousOn_finset_sum_real Finset.univ fun k _ =>
          continuousOn_const.mul ((hLk_all k (Finset.mem_univ k)).2.1.comp
            (continuous_const.prodMk hy_seg_cont).continuousOn
            (by rw [Set.uIcc_of_le zero_le_one]
                exact fun θ hθ => ⟨hy_seg_mid θ hθ, hs, hseg_L θ hθ⟩))).intervalIntegrable
      have hftc_s' := intervalIntegral.integral_eq_sub_of_hasDerivAt hθ_hd hint_s'
      have hy0_eq : y_seg 0 = y₁ := by dsimp only [y_seg]; simp
      have hy1_eq : y_seg 1 = y₂ := by dsimp only [y_seg]; simp
      dsimp only [g_fn] at hftc_s'
      rw [hy0_eq, hy1_eq,
        ← hagree (s', y₂) ⟨hy₂, hs'_nn, (hy1_eq ▸ (hseg_s'_sub 1 ⟨zero_le_one, le_rfl⟩).2.2).le⟩
          (hsub_in_D _ (hy1_eq ▸ hseg_s'_sub 1 ⟨zero_le_one, le_rfl⟩)),
        ← hagree (s', y₁) ⟨hy₁, hs'_nn, (hy0_eq ▸ (hseg_s'_sub 0 ⟨le_rfl, zero_le_one⟩).2.2).le⟩
          (hsub_in_D _ (hy0_eq ▸ hseg_s'_sub 0 ⟨le_rfl, zero_le_one⟩))] at hftc_s'
      -- Bound LHS error and RHS integral error between `s` and `s'`.
      have herr_y2 : |patchSyncJetExt g4 A.Z i j m α (s, y₂) -
          patchSyncJetExt g4 A.Z i j m α (s', y₂)| ≤ L_0 * δ := by
        have h1 := hlip_0 (s, y₂) ⟨hy₂, hs, hy1_eq ▸ hseg_L 1 ⟨zero_le_one, le_rfl⟩⟩
          (s', y₂) ⟨hy₂, hs'_nn, (hy1_eq ▸ (hseg_s'_sub 1 ⟨zero_le_one, le_rfl⟩).2.2).le⟩
        simp only [sub_self, norm_zero, add_zero] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_left hs_gap hL0_nn)
      have herr_y1 : |patchSyncJetExt g4 A.Z i j m α (s, y₁) -
          patchSyncJetExt g4 A.Z i j m α (s', y₁)| ≤ L_0 * δ := by
        have h1 := hlip_0 (s, y₁) ⟨hy₁, hs, hy0_eq ▸ hseg_L 0 ⟨le_rfl, zero_le_one⟩⟩
          (s', y₁) ⟨hy₁, hs'_nn, (hy0_eq ▸ (hseg_s'_sub 0 ⟨le_rfl, zero_le_one⟩).2.2).le⟩
        simp only [sub_self, norm_zero, add_zero] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_left hs_gap hL0_nn)
      have herr_int :
          |RHS - ∫ θ in (0 : ℝ)..1,
            ∑ k : Fin 3, (y₂ k - y₁ k) *
              patchSyncJetExt g4 A.Z i j m (α ++ [k]) (s', y_seg θ)| ≤
            (3 * ‖y₂ - y₁‖ * L_k_max) * δ := by
        dsimp only [RHS]
        rw [← intervalIntegral.integral_sub hint_s hint_s',
          intervalIntegral.integral_of_le zero_le_one, ← Real.norm_eq_abs]
        calc ‖∫ θ in Ioc (0 : ℝ) 1,
              ((∑ k : Fin 3, (y₂ k - y₁ k) *
                  patchSyncJetExt g4 A.Z i j m (α ++ [k]) (s, y_seg θ)) -
               (∑ k : Fin 3, (y₂ k - y₁ k) *
                  patchSyncJetExt g4 A.Z i j m (α ++ [k]) (s', y_seg θ)))‖
            ≤ ((3 * ‖y₂ - y₁‖ * L_k_max) * δ) *
                (volume : Measure ℝ).real (Ioc (0 : ℝ) 1) :=
              MeasureTheory.norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun θ hθ => by
                have hθ_cc : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2⟩
                rw [Real.norm_eq_abs, ← Finset.sum_sub_distrib]
                have hsum_k := abs_finset_sum_le (Finset.univ : Finset (Fin 3))
                  (fun k => (y₂ k - y₁ k) * patchSyncJetExt g4 A.Z i j m (α ++ [k]) (s, y_seg θ) -
                    (y₂ k - y₁ k) * patchSyncJetExt g4 A.Z i j m (α ++ [k]) (s', y_seg θ))
                  (B := ‖y₂ - y₁‖ * (L_k_max * δ))
                  (by positivity)
                  (fun k _ => by
                    rw [← mul_sub, abs_mul]
                    have hk_le : |y₂ k - y₁ k| ≤ ‖y₂ - y₁‖ := by
                      have heq : |y₂ k - y₁ k| = ‖(y₂ - y₁) k‖ := by
                        rw [PiLp.sub_apply, Real.norm_eq_abs]
                      rw [heq]; exact PiLp.norm_apply_le (y₂ - y₁) k
                    have hlk := (hLk_all k (Finset.mem_univ k)).1
                      (s, y_seg θ) ⟨hy_seg_mid θ hθ_cc, hs, hseg_L θ hθ_cc⟩
                      (s', y_seg θ) ⟨hy_seg_mid θ hθ_cc, hs'_nn, (hseg_s'_sub θ hθ_cc).2.2.le⟩
                    simp only [sub_self, norm_zero, add_zero] at hlk
                    have hlk' := le_trans hlk (mul_le_mul_of_nonneg_left hs_gap hLk_nn)
                    exact mul_le_mul hk_le hlk' (abs_nonneg _) (norm_nonneg _))
                have hrew : ((Finset.univ : Finset (Fin 3)).card : ℝ) *
                    (‖y₂ - y₁‖ * (L_k_max * δ)) = (3 * ‖y₂ - y₁‖ * L_k_max) * δ := by
                  simp; ring
                rwa [hrew] at hsum_k
          _ = (3 * ‖y₂ - y₁‖ * L_k_max) * δ := by
              simp [Measure.real, Real.volume_Ioc]
      have htri : |LHS - RHS| ≤
          |patchSyncJetExt g4 A.Z i j m α (s, y₂) - patchSyncJetExt g4 A.Z i j m α (s', y₂)| +
            |patchSyncJetExt g4 A.Z i j m α (s, y₁) - patchSyncJetExt g4 A.Z i j m α (s', y₁)| +
            |RHS - ∫ θ in (0 : ℝ)..1,
              ∑ k : Fin 3, (y₂ k - y₁ k) *
                patchSyncJetExt g4 A.Z i j m (α ++ [k]) (s', y_seg θ)| := by
        dsimp only [LHS]
        rw [hftc_s']
        calc |(patchSyncJetExt g4 A.Z i j m α (s, y₂) -
                patchSyncJetExt g4 A.Z i j m α (s, y₁)) - RHS|
            = |(patchSyncJetExt g4 A.Z i j m α (s, y₂) -
                  patchSyncJetExt g4 A.Z i j m α (s', y₂)) +
                ((patchSyncJetExt g4 A.Z i j m α (s', y₁) -
                    patchSyncJetExt g4 A.Z i j m α (s, y₁)) +
                  ((patchSyncJetExt g4 A.Z i j m α (s', y₂) -
                      patchSyncJetExt g4 A.Z i j m α (s', y₁)) - RHS))| := by ring_nf
          _ ≤ |patchSyncJetExt g4 A.Z i j m α (s, y₂) -
                  patchSyncJetExt g4 A.Z i j m α (s', y₂)| +
                (|patchSyncJetExt g4 A.Z i j m α (s', y₁) -
                    patchSyncJetExt g4 A.Z i j m α (s, y₁)| +
                  |(patchSyncJetExt g4 A.Z i j m α (s', y₂) -
                      patchSyncJetExt g4 A.Z i j m α (s', y₁)) - RHS|) :=
              le_trans (abs_add_le _ _) (add_le_add le_rfl (abs_add_le _ _))
          _ = _ := by
              rw [abs_sub_comm (patchSyncJetExt g4 A.Z i j m α (s', y₁)),
                abs_sub_comm _ RHS, ← hftc_s', add_assoc]
      have htot_δ : 2 * L_0 * δ + (3 * ‖y₂ - y₁‖ * L_k_max) * δ ≤ ε := by
        have heq_d : (2 * L_0 + 3 * ‖y₂ - y₁‖ * L_k_max) * δ =
            ((2 * L_0 + 3 * ‖y₂ - y₁‖ * L_k_max) / K_err) * ε := by
          dsimp only [δ]; field_simp [hKerr_pos.ne']
        have hdiv1 : (2 * L_0 + 3 * ‖y₂ - y₁‖ * L_k_max) / K_err ≤ 1 :=
          (div_le_one hKerr_pos).mpr (by dsimp only [K_err]; linarith)
        have hm := mul_le_of_le_one_left hε.le hdiv1
        linarith [heq_d, hm]
      linarith [htri, herr_y2, herr_y1, herr_int, htot_δ]
  · -- Tip spatial metric `H_tip`: symmetry, `(4 Λ)⁻¹ ≤ H_tip ≤ 4 Λ`, and `PosDef`.
    have hH_symm : H_tip.IsSymm := by
      ext i j
      dsimp only [H_tip, Matrix.transpose_apply, Matrix.of_apply]
      exact (hjet_core j i 0 []).2.2.1 (L y_tip, y_tip) htip_mem_closed
    obtain ⟨L_max0, hLmax0_nn, hLmax0_all⟩ :=
      exists_uniform_bound_on_finset (Finset.univ : Finset (Fin 3 × Fin 3))
        (P := fun x b_val =>
          (∀ p ∈ 𝒟_closed, p ∈ A.𝒟_open →
            patchSyncJetExt g4 A.Z x.1 x.2 0 [] p = patchSyncMetric3 g4 A.Z p x.1 x.2) ∧
          (∀ p₁ ∈ 𝒟_closed, ∀ p₂ ∈ 𝒟_closed,
            |patchSyncJetExt g4 A.Z x.1 x.2 0 [] p₁ -
              patchSyncJetExt g4 A.Z x.1 x.2 0 [] p₂| ≤
              b_val * (|p₁.1 - p₂.1| + ‖p₁.2 - p₂.2‖)))
        (fun _ _ _ _ hle hP =>
          ⟨hP.1, fun p₁ hp₁ p₂ hp₂ => le_trans (hP.2 p₁ hp₁ p₂ hp₂)
            (mul_le_mul_of_nonneg_right hle (by positivity))⟩)
        (fun x _ => by
          obtain ⟨_, hag, _, _, Lx, _, hLx_nn, _, hlip_x, _⟩ := hjet_core x.1 x.2 0 []
          exact ⟨Lx, hLx_nn, hag, hlip_x⟩)
    have hH_spec : ∀ w : Fin 3 → ℝ,
        (4 * Λ)⁻¹ * (∑ i : Fin 3, (w i) ^ 2) ≤ dotProduct w (H_tip.mulVec w) ∧
        dotProduct w (H_tip.mulVec w) ≤ 4 * Λ * (∑ i : Fin 3, (w i) ^ 2) := by
      intro w
      let W_sum : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, |w i| * |w j|
      have hW_nn : 0 ≤ W_sum :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have happrox : ∀ ε : ℝ, 0 < ε →
          |(dotProduct w (H_tip.mulVec w)) -
            dotProduct w
              ((patchSyncMetric3 g4 A.Z (max 0 (L y_tip - ε), y_tip)).mulVec w)| ≤
            (L_max0 * W_sum) * ε ∧
          ((4 * Λ)⁻¹ * (∑ i : Fin 3, (w i) ^ 2) ≤
            dotProduct w
              ((patchSyncMetric3 g4 A.Z (max 0 (L y_tip - ε), y_tip)).mulVec w) ∧
           dotProduct w
              ((patchSyncMetric3 g4 A.Z (max 0 (L y_tip - ε), y_tip)).mulVec w) ≤
            4 * Λ * (∑ i : Fin 3, (w i) ^ 2)) := by
        intro ε hε
        let s' := max 0 (L y_tip - ε)
        have hs'_nn : 0 ≤ s' := le_max_left _ _
        have hs'_lt : s' < L y_tip :=
          max_lt hL_tip_pos (by linarith only [hε])
        have hp'_sub : (s', y_tip) ∈ 𝒟_sub := ⟨hy_tip_mid, hs'_nn, hs'_lt⟩
        have hp'_D : (s', y_tip) ∈ A.𝒟_open := hsub_in_D _ hp'_sub
        have hs_gap : |L y_tip - s'| ≤ ε := by
          rw [abs_of_nonneg (sub_nonneg.mpr hs'_lt.le)]
          have h1 : L y_tip - ε ≤ s' := le_max_right _ _
          linarith only [h1]
        have hray_adm : ∀ τ ∈ Icc 0 s',
            (τ, y_tip) ∈ A.𝒟_open ∧ patchPos4 A.Z (τ, y_tip) ∈ shrinkingCone4 R :=
          fun τ hτ =>
            ((hint_ball y_tip hy_tip).2.1 s' ⟨hs'_nn, hs'_lt⟩).2 τ hτ
        have hspec_s' := (A.hray_bounds (Metric.ball_subset_closedBall hy_tip) hs'_nn
          hray_adm).2.2.2.2.2.1 w
        refine ⟨?_, hspec_s'⟩
        have hquad_diff :
            dotProduct w (H_tip.mulVec w) -
              dotProduct w ((patchSyncMetric3 g4 A.Z (s', y_tip)).mulVec w) =
            ∑ i : Fin 3, ∑ j : Fin 3,
              w i * w j *
                (patchSyncJetExt g4 A.Z i j 0 [] (L y_tip, y_tip) -
                  patchSyncJetExt g4 A.Z i j 0 [] (s', y_tip)) := by
          simp only [dotProduct, Matrix.mulVec, H_tip, Matrix.of_apply, Finset.mul_sum,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [← (hLmax0_all (i, j) (Finset.mem_univ _)).1 (s', y_tip)
            ⟨hy_tip_mid, hs'_nn, hs'_lt.le⟩ hp'_D]
          ring
        rw [hquad_diff]
        calc |∑ i : Fin 3, ∑ j : Fin 3,
                w i * w j *
                  (patchSyncJetExt g4 A.Z i j 0 [] (L y_tip, y_tip) -
                    patchSyncJetExt g4 A.Z i j 0 [] (s', y_tip))|
            ≤ ∑ i : Fin 3, ∑ j : Fin 3,
                |w i * w j *
                  (patchSyncJetExt g4 A.Z i j 0 [] (L y_tip, y_tip) -
                    patchSyncJetExt g4 A.Z i j 0 [] (s', y_tip))| :=
              le_trans (Finset.abs_sum_le_sum_abs _ _)
                (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, (|w i| * |w j|) * (L_max0 * ε) := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul, abs_mul]
              have hlip_ij := (hLmax0_all (i, j) (Finset.mem_univ _)).2
                (L y_tip, y_tip) htip_mem_closed (s', y_tip) ⟨hy_tip_mid, hs'_nn, hs'_lt.le⟩
              simp only [sub_self, norm_zero, add_zero] at hlip_ij
              exact mul_le_mul_of_nonneg_left
                (le_trans hlip_ij (mul_le_mul_of_nonneg_left hs_gap hLmax0_nn))
                (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = (L_max0 * W_sum) * ε := by
              dsimp only [W_sum]
              simp only [← Finset.sum_mul]
              ring
      constructor
      · refine le_of_forall_pos_le_add fun δ hδ => ?_
        let ε := δ / (L_max0 * W_sum + 1)
        have hε : 0 < ε := div_pos hδ (by positivity)
        obtain ⟨herr, hlow, _⟩ := happrox ε hε
        have herr_le : (L_max0 * W_sum) * ε ≤ δ := by
          have hd : 0 < L_max0 * W_sum + 1 := by positivity
          have heq : (L_max0 * W_sum) * ε = ((L_max0 * W_sum) / (L_max0 * W_sum + 1)) * δ := by
            dsimp only [ε]; field_simp [hd.ne']
          have hdiv1 : (L_max0 * W_sum) / (L_max0 * W_sum + 1) ≤ 1 :=
            (div_le_one hd).mpr (by linarith)
          linarith [heq, mul_le_of_le_one_left hδ.le hdiv1]
        linarith [(abs_le.mp herr).1, hlow, herr_le]
      · refine le_of_forall_pos_le_add fun δ hδ => ?_
        let ε := δ / (L_max0 * W_sum + 1)
        have hε : 0 < ε := div_pos hδ (by positivity)
        obtain ⟨herr, _, hup⟩ := happrox ε hε
        have herr_le : (L_max0 * W_sum) * ε ≤ δ := by
          have hd : 0 < L_max0 * W_sum + 1 := by positivity
          have heq : (L_max0 * W_sum) * ε = ((L_max0 * W_sum) / (L_max0 * W_sum + 1)) * δ := by
            dsimp only [ε]; field_simp [hd.ne']
          have hdiv1 : (L_max0 * W_sum) / (L_max0 * W_sum + 1) ≤ 1 :=
            (div_le_one hd).mpr (by linarith)
          linarith [heq, mul_le_of_le_one_left hδ.le hdiv1]
        linarith [(abs_le.mp herr).2, hup, herr_le]
    have hH_posDef : H_tip.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      have hH_herm : H_tip.IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        exact hH_symm
      refine ⟨hH_herm, fun w hw => ?_⟩
      have hsum_pos : 0 < ∑ i : Fin 3, (w i) ^ 2 := by
        by_contra hnot
        have h0 : ∑ i : Fin 3, (w i) ^ 2 = 0 :=
          le_antisymm (le_of_not_gt hnot) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        apply hw; ext i
        have hi0 : (w i) ^ 2 = 0 :=
          le_antisymm
            (by rw [← h0]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
            (sq_nonneg _)
        exact sq_eq_zero_iff.mp hi0
      rw [star_trivial]
      exact lt_of_lt_of_le (by positivity) (hH_spec w).1
    exact ⟨hH_symm, hH_posDef, hH_spec⟩

end TruthMines.VacuumShrinkingEndContinuation
end
