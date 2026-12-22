module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import TruthMines.DegenerateErgoregionKillingExtension.TwistPotentialAndCircularity4

/-!
# Invariant Horizon Cross-Section, Induced Metric, and Outward Null Normal at `κ = 0`

Constructs the `S¹`-invariant horizon cross-section geometry on any smooth (`C^∞`, non-analytic)
4D stationary pure-vacuum exterior spacetime `S : RotatingDegenerateVacuumExterior4`:

1. **Smooth (`C^∞`) Parametric Interval Integration on `Fin d → ℝ`**:
   Direct Fréchet differentiability (`hasFDerivAt_intervalIntegral_fin`) and `C^∞` regularity
   (`contDiffOn_top_intervalIntegral_fin`) of parametric interval integrals on open subsets of
   `Fin d → ℝ`, plus periodic translation invariance (`intervalIntegral_periodic_add`).
2. **`S¹`-Invariant Horizon Cross-Section `Σ_H`, Induced Metric, and Outward Null Normal `L`**:
   Trivializes the stationary time-shift 1-cocycle of `S.Φ_col` by `S¹`-averaging over `[0, 2π]`
   to build the `S.Φ_col`-equivariant smooth horizon section embedding `S.horizonEmbed4`,
   establishes the constant generator orientation `S.ε_K ∈ {+1, -1}`, positive-definiteness of the
   ambient `3 × 3` Riemannian extension `S.sphereMetric3` on `unitSphere3`, finite isometry of
   `S.Φ_col`, and the global algebraic `C^∞` `S¹`-equivariant outward null normal `S.outwardNull4`.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory Metric Set Topology
open scoped ContDiff Interval NNReal

namespace TruthMines.DegenerateErgoregionKillingExtension

/-! ### 1. Smooth (`C^∞`) parametric interval integrals on open subsets of `Fin d → ℝ` -/

/-- Standard `i`-th coordinate basis vector in `Fin d → ℝ`. -/
def basisVecFin (d : ℕ) (i : Fin d) : Fin d → ℝ :=
  fun j => if j = i then 1 else 0

lemma vecFin_eq_sum_basisVecFin {d : ℕ} (v : Fin d → ℝ) :
    v = ∑ i : Fin d, v i • basisVecFin d i := by
  ext j
  simp [basisVecFin]

def coordCLMFin (d : ℕ) (i : Fin d) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

/-- Differentiation under the interval integral `x ↦ ∫ t in a..b, F (t, x)` on an open subset
`U ⊆ (Fin d → ℝ)` for any `C^1` integrand `F` on `univ ×ˢ U`, proved directly via uniform
continuity on compact `uIcc a b ×ˢ closedBall` and the convex Mean Value Inequality (avoiding
`RCLike` normed-space diamonds). -/
lemma hasFDerivAt_intervalIntegral_fin {d : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {F : ℝ × (Fin d → ℝ) → ℝ} (hF : ContDiffOn ℝ 1 F ((Set.univ : Set ℝ) ×ˢ U))
    (a b : ℝ) {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ U) :
    HasFDerivAt (fun x => ∫ t in a..b, F (t, x))
      (∑ i : Fin d,
        (∫ t in a..b, fderiv ℝ F (t, x₀) ((0 : ℝ), basisVecFin d i)) •
          coordCLMFin d i) x₀ := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hr2_pos : 0 < r / 2 := half_pos hr_pos
  have hcb_sub : Metric.closedBall x₀ (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  let F' : (Fin d → ℝ) → ℝ → ((Fin d → ℝ) →L[ℝ] ℝ) :=
    fun x t => ∑ i : Fin d,
      (fderiv ℝ F (t, x) ((0 : ℝ), basisVecFin d i)) • coordCLMFin d i
  let L₀ : (Fin d → ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin d,
      (∫ t in a..b, fderiv ℝ F (t, x₀) ((0 : ℝ), basisVecFin d i)) • coordCLMFin d i
  have hU_prod : IsOpen ((Set.univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
  have hF_cont : ContinuousOn F ((Set.univ : Set ℝ) ×ˢ U) := hF.continuousOn
  have hdf_cont : ContinuousOn (fderiv ℝ F) ((Set.univ : Set ℝ) ×ˢ U) :=
    hF.continuousOn_fderiv_of_isOpen hU_prod le_rfl
  have hF'_cont : ContinuousOn (fun p : ℝ × (Fin d → ℝ) => F' p.2 p.1) ((Set.univ : Set ℝ) ×ˢ U) := by
    refine continuousOn_finsetSum Finset.univ fun i _ => ?_
    have hci : ContinuousOn (fun p : ℝ × (Fin d → ℝ) =>
        fderiv ℝ F p ((0 : ℝ), basisVecFin d i)) ((Set.univ : Set ℝ) ×ˢ U) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basisVecFin d i)).continuous.comp_continuousOn hdf_cont
    exact hci.smul continuousOn_const
  have h_diff_pt : ∀ t : ℝ, ∀ x ∈ U, HasFDerivAt (fun y => F (t, y)) (F' x t) x := by
    intro t x hx
    have hFx : DifferentiableAt ℝ F (t, x) :=
      (hF.contDiffAt (hU_prod.mem_nhds ⟨trivial, hx⟩)).differentiableAt one_ne_zero
    have hin : HasFDerivAt (fun y : Fin d → ℝ => (t, y))
        (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ)) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have hcomp := hFx.hasFDerivAt.comp x hin
    have hL : (fderiv ℝ F (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ)) = F' x t := by
      ext v
      conv_lhs => rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        vecFin_eq_sum_basisVecFin v]
      have hpair : ((0 : ℝ), ∑ i : Fin d, v i • basisVecFin d i) =
          ∑ i : Fin d, v i • ((0 : ℝ), basisVecFin d i) := by
        ext
        · simp [Prod.fst_sum]
        · simp [Prod.snd_sum]
      rw [hpair, map_sum]
      simp only [F', _root_.sum_apply, _root_.smul_apply, coordCLMFin,
        ContinuousLinearMap.proj_apply, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rwa [hL] at hcomp
  let K : Set (ℝ × (Fin d → ℝ)) := uIcc a b ×ˢ Metric.closedBall x₀ (r / 2)
  have hK_compact : IsCompact K := isCompact_uIcc.prod (isCompact_closedBall x₀ (r / 2))
  have hK_sub : K ⊆ (Set.univ : Set ℝ) ×ˢ U :=
    fun p hp => ⟨trivial, hcb_sub hp.2⟩
  have huc : UniformContinuousOn (fun p : ℝ × (Fin d → ℝ) => F' p.2 p.1) K :=
    hK_compact.uniformContinuousOn_of_continuous (hF'_cont.mono hK_sub)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc_pos
  have hc'_pos : 0 < c / (|b - a| + 1) :=
    div_pos hc_pos (by positivity)
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (c / (|b - a| + 1)) hc'_pos
  let δ₀ : ℝ := min (r / 2) (δ / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min hr2_pos (half_pos hδ_pos)
  filter_upwards [Metric.ball_mem_nhds (0 : Fin d → ℝ) hδ₀_pos] with h hh
  have hh_norm_lt : ‖h‖ < δ₀ := by simpa using hh
  have hh_r : ‖h‖ ≤ r / 2 := le_of_lt (lt_of_lt_of_le hh_norm_lt (min_le_left _ _))
  have hh_δ : ‖h‖ < δ := lt_of_lt_of_le hh_norm_lt
    ((min_le_right _ _).trans (le_of_lt (half_lt_self hδ_pos)))
  have hx_mem : x₀ + h ∈ Metric.closedBall x₀ (r / 2) := by
    rw [Metric.mem_closedBall, dist_self_add_left]
    exact hh_r
  have hint_x : IntervalIntegrable (fun t : ℝ => F (t, x₀ + h)) volume a b := by
    have hc1 : Continuous (fun t : ℝ => F (t, x₀ + h)) :=
      hF_cont.comp_continuous (continuous_id.prodMk continuous_const)
        fun t => ⟨trivial, hcb_sub hx_mem⟩
    exact hc1.intervalIntegrable a b
  have hint_x0 : IntervalIntegrable (fun t : ℝ => F (t, x₀)) volume a b := by
    have hc1 : Continuous (fun t : ℝ => F (t, x₀)) :=
      hF_cont.comp_continuous (continuous_id.prodMk continuous_const)
        fun t => ⟨trivial, hx₀⟩
    exact hc1.intervalIntegrable a b
  have hint_L : IntervalIntegrable (fun t : ℝ => F' x₀ t h) volume a b := by
    have hc1 : Continuous (fun t : ℝ => F' x₀ t h) := by
      have hc2 : Continuous (fun t : ℝ => F' x₀ t) :=
        hF'_cont.comp_continuous (continuous_id.prodMk continuous_const)
          fun t => ⟨trivial, hx₀⟩
      exact (ContinuousLinearMap.apply ℝ ℝ h).continuous.comp hc2
    exact hc1.intervalIntegrable a b
  have hL₀_apply : L₀ h = ∫ t in a..b, F' x₀ t h := by
    have hv_decomp : ∀ t : ℝ,
        F' x₀ t h = ∑ i : Fin d, h i * fderiv ℝ F (t, x₀) ((0 : ℝ), basisVecFin d i) := by
      intro t
      simp only [F', _root_.sum_apply, _root_.smul_apply, coordCLMFin,
        ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
    simp_rw [hv_decomp]
    rw [intervalIntegral.integral_finsetSum]
    · simp only [L₀, _root_.sum_apply, _root_.smul_apply,
        coordCLMFin, ContinuousLinearMap.proj_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_const_mul, mul_comm]
    · intro i _
      have hc1 : Continuous (fun t : ℝ => h i * fderiv ℝ F (t, x₀) ((0 : ℝ), basisVecFin d i)) := by
        have hc2 : Continuous (fun t : ℝ => fderiv ℝ F (t, x₀) ((0 : ℝ), basisVecFin d i)) :=
          ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basisVecFin d i)).continuous.comp_continuousOn
            hdf_cont).comp_continuous (continuous_id.prodMk continuous_const) fun t => ⟨trivial, hx₀⟩
        exact continuous_const.mul hc2
      exact hc1.intervalIntegrable a b
  have hcomb :
      (∫ t in a..b, F (t, x₀ + h)) - (∫ t in a..b, F (t, x₀)) - L₀ h =
        ∫ t in a..b, (F (t, x₀ + h) - F (t, x₀) - F' x₀ t h) := by
    rw [hL₀_apply, ← intervalIntegral.integral_sub hint_x hint_x0,
        ← intervalIntegral.integral_sub (hint_x.sub hint_x0) hint_L]
  change ‖(∫ t in a..b, F (t, x₀ + h)) - (∫ t in a..b, F (t, x₀)) - L₀ h‖ ≤ c * ‖h‖
  rw [hcomb]
  let B : Set (Fin d → ℝ) := Metric.closedBall x₀ ‖h‖
  have hB_conv : Convex ℝ B := convex_closedBall x₀ ‖h‖
  have hB_sub_cb : B ⊆ Metric.closedBall x₀ (r / 2) :=
    Metric.closedBall_subset_closedBall hh_r
  have hpt_bound : ∀ t ∈ uIoc a b,
      ‖F (t, x₀ + h) - F (t, x₀) - F' x₀ t h‖ ≤ (c / (|b - a| + 1)) * ‖h‖ := by
    intro t ht
    have ht_cc : t ∈ uIcc a b := uIoc_subset_uIcc ht
    let g_t : (Fin d → ℝ) → ℝ := fun y => F (t, y) - F' x₀ t y
    have hg_diff : ∀ y ∈ B,
        HasFDerivWithinAt g_t (F' y t - F' x₀ t) B y := by
      intro y hy
      exact ((h_diff_pt t y (hcb_sub (hB_sub_cb hy))).sub (F' x₀ t).hasFDerivAt).hasFDerivWithinAt
    have hg_norm : ∀ y ∈ B, ‖F' y t - F' x₀ t‖ ≤ c / (|b - a| + 1) := by
      intro y hy
      have hy_K : (t, y) ∈ K := ⟨ht_cc, hB_sub_cb hy⟩
      have hx0_K : (t, x₀) ∈ K := ⟨ht_cc, Metric.mem_closedBall_self hr2_pos.le⟩
      have hdist : dist (t, y) (t, x₀) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        exact lt_of_le_of_lt (Metric.mem_closedBall.mp hy) hh_δ
      exact le_of_lt (by simpa [dist_eq_norm] using hδ_uc (t, y) hy_K (t, x₀) hx0_K hdist)
    have hx0_B : x₀ ∈ B := Metric.mem_closedBall_self (norm_nonneg h)
    have hxh_B : x₀ + h ∈ B := by
      rw [Metric.mem_closedBall, dist_self_add_left]
    have hmvt := hB_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le hg_diff hg_norm hx0_B hxh_B
    have hrew : g_t (x₀ + h) - g_t x₀ = F (t, x₀ + h) - F (t, x₀) - F' x₀ t h := by
      simp only [g_t, map_add]
      ring
    simpa [hrew] using hmvt
  have hint_bound := intervalIntegral.norm_integral_le_of_norm_le_const hpt_bound
  have hab_le : |b - a| ≤ |b - a| + 1 := by linarith
  calc
    ‖∫ t in a..b, (F (t, x₀ + h) - F (t, x₀) - F' x₀ t h)‖
        ≤ (c / (|b - a| + 1)) * ‖h‖ * |b - a| := hint_bound
    _ = c * (|b - a| / (|b - a| + 1)) * ‖h‖ := by ring
    _ ≤ c * 1 * ‖h‖ := by
          gcongr
          rw [div_le_one (by positivity)]
          exact hab_le
    _ = c * ‖h‖ := by ring

/-- Smoothness (`C^∞`) of the parametric interval integral `x ↦ ∫ t in a..b, F (t, x)` on any
open subset `U ⊆ (Fin d → ℝ)`. -/
lemma contDiffOn_top_intervalIntegral_fin {d : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {F : ℝ × (Fin d → ℝ) → ℝ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F ((Set.univ : Set ℝ) ×ˢ U)) (a b : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∫ t in a..b, F (t, x)) U := by
  have hU_prod : IsOpen ((Set.univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
  have h1_le : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp
  have h_nat : ∀ (k : ℕ) (G : ℝ × (Fin d → ℝ) → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) G ((Set.univ : Set ℝ) ×ˢ U) →
      ContDiffOn ℝ k (fun x => ∫ t in a..b, G (t, x)) U := by
    intro k
    induction k with
    | zero =>
      intro G hG
      change ContDiffOn ℝ 0 (fun x => ∫ t in a..b, G (t, x)) U
      rw [contDiffOn_zero]
      intro x hx
      exact (hasFDerivAt_intervalIntegral_fin hU (hG.of_le h1_le) a b hx).continuousAt.continuousWithinAt
    | succ k ih =>
      intro G hG x hx
      have hd : ∀ y ∈ U,
          HasFDerivAt (fun z => ∫ t in a..b, G (t, z))
            (∑ i : Fin d,
              (∫ t in a..b, fderiv ℝ G (t, y) ((0 : ℝ), basisVecFin d i)) •
                coordCLMFin d i) y :=
        fun y hy => hasFDerivAt_intervalIntegral_fin hU (hG.of_le h1_le) a b hy
      have hL_smooth : ContDiffOn ℝ k
          (fun y => ∑ i : Fin d,
            (∫ t in a..b, fderiv ℝ G (t, y) ((0 : ℝ), basisVecFin d i)) •
              coordCLMFin d i) U := by
        refine ContDiffOn.sum fun i _ => ?_
        have hGi : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun p : ℝ × (Fin d → ℝ) => fderiv ℝ G p ((0 : ℝ), basisVecFin d i))
            ((Set.univ : Set ℝ) ×ˢ U) := by
          have hdfG : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ G) ((Set.univ : Set ℝ) ×ˢ U) :=
            hG.fderiv_of_isOpen hU_prod (by simp)
          exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basisVecFin d i)).contDiff.comp_contDiffOn hdfG
        exact (ih _ hGi).smul contDiffOn_const
      have h_at : ContDiffAt ℝ (k + 1) (fun z => ∫ t in a..b, G (t, z)) x :=
        contDiffAt_succ_iff_hasFDerivAt.mpr
          ⟨_, ⟨U, hU.mem_nhds hx, hd⟩, hL_smooth.contDiffAt (hU.mem_nhds hx)⟩
      exact h_at.contDiffWithinAt
  rw [contDiffOn_infty]
  intro k
  exact h_nat k F hF

/-- Periodicity shift invariance `∫_0^P g(t + c) dt = ∫_0^P g(t) dt` for any continuous
`P`-periodic scalar function `g : ℝ → ℝ`. -/
lemma intervalIntegral_periodic_add {g : ℝ → ℝ} {P : ℝ}
    (hg : Continuous g) (hper : Function.Periodic g P) (c : ℝ) :
    (∫ t in (0 : ℝ)..P, g (t + c)) = ∫ t in (0 : ℝ)..P, g t := by
  have hi : ∀ x y : ℝ, IntervalIntegrable g volume x y :=
    fun x y => hg.intervalIntegrable x y
  have h1 : (∫ t in (0 : ℝ)..P, g (t + c)) = ∫ t in c..(P + c), g t := by
    simp [zero_add, intervalIntegral.integral_comp_add_right]
  have h2 : (∫ t in (0 : ℝ)..c, g t) + (∫ t in c..(P + c), g t) =
      ∫ t in (0 : ℝ)..(P + c), g t :=
    intervalIntegral.integral_add_adjacent_intervals (hi 0 c) (hi c (P + c))
  have h3 : (∫ t in (0 : ℝ)..P, g t) + (∫ t in P..(P + c), g t) =
      ∫ t in (0 : ℝ)..(P + c), g t :=
    intervalIntegral.integral_add_adjacent_intervals (hi 0 P) (hi P (P + c))
  have h4 : (∫ t in P..(P + c), g t) = ∫ t in (0 : ℝ)..c, g t := by
    have h4a : (∫ t in (0 : ℝ)..c, g (t + P)) = ∫ t in P..(c + P), g t := by
      simp [zero_add, intervalIntegral.integral_comp_add_right]
    have h4b : (∫ t in (0 : ℝ)..c, g (t + P)) = ∫ t in (0 : ℝ)..c, g t :=
      intervalIntegral.integral_congr fun t _ => hper t
    rw [add_comm P c, ← h4a, h4b]
  linarith

/-! ### 2. Spatial `S¹` quotient action, invariant horizon section `Σ_H`, and induced `S²` metric -/

/-- Bilinear pairing `∑_{i,j} u_i M_{ij} v_j` on `ℝ³`. -/
def bilinForm3 (M : Matrix (Fin 3) (Fin 3) ℝ) (u v : Vec3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, u i * M i j * v j

/-- Quadratic form `∑_{i,j} v_i M_{ij} v_j` on `ℝ³`. -/
def quadForm3 (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Vec3) : ℝ :=
  bilinForm3 M v v

/-- If a covector `α ∈ ℝ⁴` vanishes on the hyperplane `{v | ∑_μ v_μ β_μ = 0}` of a nonzero
covector `β ≠ 0`, then `α` is an explicit scalar multiple of `β`. -/
lemma covec4_eq_smul_of_ker_sub {α β : Vec4} (hβ : ∃ μ : Fin 4, β μ ≠ 0)
    (hker : ∀ v : Vec4, (∑ μ : Fin 4, v μ * β μ) = 0 → (∑ μ : Fin 4, v μ * α μ) = 0) :
    let c := (∑ μ : Fin 4, α μ * β μ) / (∑ μ : Fin 4, (β μ) ^ 2)
    α = c • β := by
  have hnorm_pos : 0 < ∑ μ : Fin 4, (β μ) ^ 2 := by
    obtain ⟨μ₀, hμ₀⟩ := hβ
    have hnonneg : ∀ μ ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ (β μ) ^ 2 :=
      fun μ _ => sq_nonneg _
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hμ₀)
      (Finset.single_le_sum hnonneg (Finset.mem_univ μ₀))
  have hnorm_ne : (∑ μ : Fin 4, (β μ) ^ 2) ≠ 0 := ne_of_gt hnorm_pos
  intro c
  ext ν
  let v : Vec4 := (∑ μ : Fin 4, (β μ) ^ 2) • basisVec4 ν - (β ν) • β
  have hv_ker : (∑ μ : Fin 4, v μ * β μ) = 0 := by
    simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, basisVec4, sub_mul,
      Finset.sum_sub_distrib]
    have h1 : (∑ μ : Fin 4, ((∑ ρ : Fin 4, (β ρ) ^ 2) * (if μ = ν then 1 else 0)) * β μ) =
        (∑ ρ : Fin 4, (β ρ) ^ 2) * β ν := by
      simp
    have h2 : (∑ μ : Fin 4, (β ν * β μ) * β μ) = β ν * (∑ μ : Fin 4, (β μ) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => by ring
    rw [h1, h2]
    ring
  have hv_α : (∑ μ : Fin 4, v μ * α μ) = 0 := hker v hv_ker
  simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, basisVec4, sub_mul,
    Finset.sum_sub_distrib] at hv_α
  have h1 : (∑ μ : Fin 4, ((∑ ρ : Fin 4, (β ρ) ^ 2) * (if μ = ν then 1 else 0)) * α μ) =
      (∑ ρ : Fin 4, (β ρ) ^ 2) * α ν := by
    simp
  have h2 : (∑ μ : Fin 4, (β ν * β μ) * α μ) = β ν * (∑ μ : Fin 4, α μ * β μ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => by ring
  rw [h1, h2] at hv_α
  simp only [Pi.smul_apply, smul_eq_mul, c]
  rw [div_mul_eq_mul_div, eq_div_iff hnorm_ne]
  linarith

namespace RotatingDegenerateVacuumExterior4

/-- Spatial `S¹` flow `Φ̄_α(q) = π(Φ_col(α, (0, q)))` on `S.W_col ⊆ ℝ³`. -/
def spatialFlow3 (S : RotatingDegenerateVacuumExterior4) (α : ℝ) (q : Vec3) : Vec3 :=
  spatialProj4 (S.Φ_col α (spacetimePoint4 0 q))

/-- Spatial `1`-cocycle `c(α, q) = (Φ_col(α, (0, q)))₀` on `S.W_col`. -/
def flowTimeCocycle3 (S : RotatingDegenerateVacuumExterior4) (α : ℝ) (q : Vec3) : ℝ :=
  S.Φ_col α (spacetimePoint4 0 q) 0

lemma spacetimePoint4_eq_stationaryFlow4 (t : ℝ) (q : Vec3) :
    spacetimePoint4 t q = stationaryFlow4 t (spacetimePoint4 0 q) := by
  ext μ
  cases μ using Fin.cases with
  | zero => simp [spacetimePoint4, stationaryFlow4]
  | succ i => simp [spacetimePoint4, stationaryFlow4]

lemma Φ_col_spacetimePoint4 (S : RotatingDegenerateVacuumExterior4)
    (α t : ℝ) {q : Vec3} (hq : q ∈ S.W_col) :
    S.Φ_col α (spacetimePoint4 t q) =
      spacetimePoint4 (S.flowTimeCocycle3 α q + t) (S.spatialFlow3 α q) := by
  have h0 : spacetimePoint4 0 q ∈ stationaryCylinder4 S.W_col := by
    rwa [mem_stationaryCylinder4_spacetimePoint4]
  rw [spacetimePoint4_eq_stationaryFlow4 t q,
      S.periodic_collar_flow.flow_stationary α t (spacetimePoint4 0 q) h0]
  rfl

lemma spatialProj4_Φ_col (S : RotatingDegenerateVacuumExterior4)
    (α : ℝ) {x : Vec4} (hx : x ∈ stationaryCylinder4 S.W_col) :
    spatialProj4 (S.Φ_col α x) = S.spatialFlow3 α (spatialProj4 x) := by
  conv_lhs => rw [← spacetimePoint4_eta x]
  rw [S.Φ_col_spacetimePoint4 α (x 0) hx, spatialProj4_spacetimePoint4]

lemma spatialFlow3_maps (S : RotatingDegenerateVacuumExterior4)
    (α : ℝ) {q : Vec3} (hq : q ∈ S.W_col) :
    S.spatialFlow3 α q ∈ S.W_col := by
  have h0 : spacetimePoint4 0 q ∈ stationaryCylinder4 S.W_col := by
    rwa [mem_stationaryCylinder4_spacetimePoint4]
  exact S.periodic_collar_flow.flow_maps α _ h0

lemma spatialFlow3_zero (S : RotatingDegenerateVacuumExterior4)
    {q : Vec3} (hq : q ∈ S.W_col) :
    S.spatialFlow3 0 q = q := by
  have h0 : spacetimePoint4 0 q ∈ stationaryCylinder4 S.W_col := by
    rwa [mem_stationaryCylinder4_spacetimePoint4]
  unfold spatialFlow3
  rw [S.periodic_collar_flow.flow_zero _ h0, spatialProj4_spacetimePoint4]

lemma spatialFlow3_add (S : RotatingDegenerateVacuumExterior4)
    (α β : ℝ) {q : Vec3} (hq : q ∈ S.W_col) :
    S.spatialFlow3 (α + β) q = S.spatialFlow3 α (S.spatialFlow3 β q) := by
  have h0 : spacetimePoint4 0 q ∈ stationaryCylinder4 S.W_col := by
    rwa [mem_stationaryCylinder4_spacetimePoint4]
  unfold spatialFlow3
  rw [S.periodic_collar_flow.flow_add α β _ h0,
      S.spatialProj4_Φ_col α (S.periodic_collar_flow.flow_maps β _ h0)]
  rfl

lemma spatialFlow3_period (S : RotatingDegenerateVacuumExterior4)
    {q : Vec3} (hq : q ∈ S.W_col) :
    S.spatialFlow3 (2 * Real.pi) q = q := by
  have h0 : spacetimePoint4 0 q ∈ stationaryCylinder4 S.W_col := by
    rwa [mem_stationaryCylinder4_spacetimePoint4]
  unfold spatialFlow3
  rw [S.periodic_collar_flow.flow_period _ h0, spatialProj4_spacetimePoint4]

lemma spatialFlow3_preserves_horizon (S : RotatingDegenerateVacuumExterior4)
    (α : ℝ) {q : Vec3} (hq : q ∈ S.horizonSection3) :
    S.spatialFlow3 α q ∈ S.horizonSection3 := by
  have h0 : spacetimePoint4 0 q ∈ stationaryCylinder4 S.horizonSection3 := by
    rwa [mem_stationaryCylinder4_spacetimePoint4]
  exact S.flow_preserves_horizon α _ h0

lemma flowTimeCocycle3_add (S : RotatingDegenerateVacuumExterior4)
    (α β : ℝ) {q : Vec3} (hq : q ∈ S.W_col) :
    S.flowTimeCocycle3 (α + β) q =
      S.flowTimeCocycle3 α (S.spatialFlow3 β q) + S.flowTimeCocycle3 β q := by
  have h0 : spacetimePoint4 0 q ∈ stationaryCylinder4 S.W_col := by
    rwa [mem_stationaryCylinder4_spacetimePoint4]
  unfold flowTimeCocycle3
  rw [S.periodic_collar_flow.flow_add α β _ h0]
  have hβ := S.Φ_col_spacetimePoint4 β 0 hq
  rw [add_zero] at hβ
  rw [hβ, S.Φ_col_spacetimePoint4 α _ (S.spatialFlow3_maps β hq), spacetimePoint4_zero_coord]
  rfl

lemma flowTimeCocycle3_period (S : RotatingDegenerateVacuumExterior4)
    {q : Vec3} (hq : q ∈ S.W_col) :
    S.flowTimeCocycle3 (2 * Real.pi) q = 0 := by
  have h0 : spacetimePoint4 0 q ∈ stationaryCylinder4 S.W_col := by
    rwa [mem_stationaryCylinder4_spacetimePoint4]
  unfold flowTimeCocycle3
  rw [S.periodic_collar_flow.flow_period _ h0, spacetimePoint4_zero_coord]

lemma contDiffOn_flow_spacetimePoint4_zero (S : RotatingDegenerateVacuumExterior4) (μ : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => S.Φ_col p.1 (spacetimePoint4 0 p.2) μ)
      ((Set.univ : Set ℝ) ×ˢ S.W_col) := by
  have hlift : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => (p.1, spacetimePoint4 0 p.2)) :=
    contDiff_fst.prodMk (contDiff_spacetimePoint4.comp (contDiff_const.prodMk contDiff_snd))
  have hmaps : MapsTo (fun p : ℝ × Vec3 => (p.1, spacetimePoint4 0 p.2))
      ((Set.univ : Set ℝ) ×ˢ S.W_col)
      ((Set.univ : Set ℝ) ×ˢ stationaryCylinder4 S.W_col) := by
    intro p hp
    exact ⟨trivial, (mem_stationaryCylinder4_spacetimePoint4 S.W_col 0 p.2).mpr hp.2⟩
  exact (S.periodic_collar_flow.flow_smooth μ).comp hlift.contDiffOn hmaps

lemma contDiffOn_spatialFlow3 (S : RotatingDegenerateVacuumExterior4) (i : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => S.spatialFlow3 p.1 p.2 i)
      ((Set.univ : Set ℝ) ×ˢ S.W_col) :=
  S.contDiffOn_flow_spacetimePoint4_zero i.succ

lemma contDiffOn_flowTimeCocycle3 (S : RotatingDegenerateVacuumExterior4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => S.flowTimeCocycle3 p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ S.W_col) :=
  S.contDiffOn_flow_spacetimePoint4_zero 0

/-- `S¹`-averaged time shift `τ₃(q) = -(2π)⁻¹ ∫_0^{2π} (Φ_col(β, (0, q)))₀ dβ` on `S.W_col`
trivializing `flowTimeCocycle3`. -/
def sectionTimeShift3 (S : RotatingDegenerateVacuumExterior4) (q : Vec3) : ℝ :=
  -(1 / (2 * Real.pi)) * ∫ β in (0 : ℝ)..(2 * Real.pi), S.flowTimeCocycle3 β q

/-- `S.Φ_col`-equivariant smooth lift `ι_H(q) = (τ₃(q), q)` of `S.W_col` into `ℝ⁴`. -/
def sectionLift4 (S : RotatingDegenerateVacuumExterior4) (q : Vec3) : Vec4 :=
  spacetimePoint4 (S.sectionTimeShift3 q) q

lemma contDiffOn_sectionTimeShift3 (S : RotatingDegenerateVacuumExterior4) :
    ContDiffOn ℝ (⊤ : ℕ∞) S.sectionTimeShift3 S.W_col := by
  unfold sectionTimeShift3
  exact contDiffOn_const.mul
    (contDiffOn_top_intervalIntegral_fin S.W_col_open S.contDiffOn_flowTimeCocycle3 0 (2 * Real.pi))

lemma contDiffOn_sectionLift4 (S : RotatingDegenerateVacuumExterior4) :
    ContDiffOn ℝ (⊤ : ℕ∞) S.sectionLift4 S.W_col :=
  contDiff_spacetimePoint4.comp_contDiffOn (S.contDiffOn_sectionTimeShift3.prodMk contDiffOn_id)

lemma sectionTimeShift3_spatialFlow3 (S : RotatingDegenerateVacuumExterior4)
    (α : ℝ) {q : Vec3} (hq : q ∈ S.W_col) :
    S.sectionTimeShift3 (S.spatialFlow3 α q) =
      S.sectionTimeShift3 q + S.flowTimeCocycle3 α q := by
  have hg_cont : Continuous (fun β : ℝ => S.flowTimeCocycle3 β q) :=
    S.contDiffOn_flowTimeCocycle3.continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const) fun β => ⟨trivial, hq⟩
  have hg_per : Function.Periodic (fun β : ℝ => S.flowTimeCocycle3 β q) (2 * Real.pi) := by
    intro β
    dsimp only
    rw [S.flowTimeCocycle3_add β (2 * Real.pi) hq, S.spatialFlow3_period hq,
        S.flowTimeCocycle3_period hq, add_zero]
  have hrel : ∀ β : ℝ,
      S.flowTimeCocycle3 β (S.spatialFlow3 α q) =
        S.flowTimeCocycle3 (β + α) q - S.flowTimeCocycle3 α q := by
    intro β
    have := S.flowTimeCocycle3_add β α hq
    linarith
  have hshift_int : IntervalIntegrable (fun β : ℝ => S.flowTimeCocycle3 (β + α) q)
      volume 0 (2 * Real.pi) := by
    have hc : Continuous (fun β : ℝ => S.flowTimeCocycle3 (β + α) q) :=
      hg_cont.comp (continuous_id.add continuous_const)
    exact hc.intervalIntegrable 0 (2 * Real.pi)
  unfold sectionTimeShift3
  simp_rw [hrel]
  rw [intervalIntegral.integral_sub hshift_int intervalIntegrable_const]
  rw [intervalIntegral_periodic_add hg_cont hg_per α, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  field_simp [h2pi_ne]
  ring

lemma Φ_col_sectionLift4 (S : RotatingDegenerateVacuumExterior4)
    (α : ℝ) {q : Vec3} (hq : q ∈ S.W_col) :
    S.Φ_col α (S.sectionLift4 q) = S.sectionLift4 (S.spatialFlow3 α q) := by
  unfold sectionLift4
  rw [S.Φ_col_spacetimePoint4 α (S.sectionTimeShift3 q) hq,
      S.sectionTimeShift3_spatialFlow3 α hq, add_comm]

lemma Z_col_stationaryFlow4_eq (S : RotatingDegenerateVacuumExterior4)
    (s : ℝ) {x : Vec4} (hx : x ∈ stationaryCylinder4 S.W_col) :
    S.Z_col (stationaryFlow4 s x) = S.Z_col x := by
  have hxs : stationaryFlow4 s x ∈ stationaryCylinder4 S.W_col := by
    simpa [stationaryCylinder4, stationaryFlow4, spatialProj4_spacetimePoint4] using hx
  ext μ
  rw [← S.periodic_collar_flow.flow_generator _ hxs μ,
      ← S.periodic_collar_flow.flow_generator _ hx μ]
  have heq : (fun θ : ℝ => S.Φ_col θ (stationaryFlow4 s x) μ) =
      fun θ : ℝ => stationaryFlow4 s (S.Φ_col θ x) μ := by
    ext θ
    rw [S.periodic_collar_flow.flow_stationary θ s x hx]
  rw [heq]
  cases μ using Fin.cases with
  | zero =>
    have h0 : (fun θ : ℝ => stationaryFlow4 s (S.Φ_col θ x) 0) =
        fun θ : ℝ => S.Φ_col θ x 0 + s := by
      ext θ; simp [stationaryFlow4, spacetimePoint4]
    rw [h0, deriv_add_const]
  | succ i =>
    have hi : (fun θ : ℝ => stationaryFlow4 s (S.Φ_col θ x) i.succ) =
        fun θ : ℝ => S.Φ_col θ x i.succ := by
      ext θ; simp [stationaryFlow4, spacetimePoint4, spatialProj4]
    rw [hi]

lemma Z_col_spacetimePoint4_eq (S : RotatingDegenerateVacuumExterior4)
    (t : ℝ) {q : Vec3} (hq : q ∈ S.W_col) :
    S.Z_col (spacetimePoint4 t q) = S.Z_col (spacetimePoint4 0 q) := by
  rw [spacetimePoint4_eq_stationaryFlow4 t q]
  exact S.Z_col_stationaryFlow4_eq t ((mem_stationaryCylinder4_spacetimePoint4 S.W_col 0 q).mpr hq)

/-- Open spherical shell neighborhood `{u ∈ exteriorBall3 r_in | Ψ₃(u) ∈ W_col}` of `S²` in `ℝ³`. -/
def sphereShell3 (S : RotatingDegenerateVacuumExterior4) : Set Vec3 :=
  {u ∈ exteriorBall3 S.r_in | S.Ψ₃ u ∈ S.W_col}

lemma isOpen_sphereShell3 (S : RotatingDegenerateVacuumExterior4) :
    IsOpen S.sphereShell3 :=
  S.continuousOn_Ψ₃.isOpen_inter_preimage (isOpen_exteriorBall3 S.r_in) S.W_col_open

lemma unitSphere3_sub_sphereShell3 (S : RotatingDegenerateVacuumExterior4) :
    unitSphere3 ⊆ S.sphereShell3 :=
  fun u hu => ⟨S.unitSphere3_sub_exteriorBall3_r_in hu, S.horizon_sub_collar ⟨u, hu, rfl⟩⟩

lemma mem_unitSphere3_iff_Ψ₃_mem_horizon (S : RotatingDegenerateVacuumExterior4)
    {u : Vec3} (hu : u ∈ exteriorBall3 S.r_in) :
    u ∈ unitSphere3 ↔ S.Ψ₃ u ∈ S.horizonSection3 := by
  constructor
  · intro hu1
    exact ⟨u, hu1, rfl⟩
  · rintro ⟨u', hu', heq⟩
    have hu'_ext : u' ∈ exteriorBall3 S.r_in := S.unitSphere3_sub_exteriorBall3_r_in hu'
    have := congr_arg S.Ψ₃_inv heq
    rw [S.Ψ₃_left_inv u' hu'_ext, S.Ψ₃_left_inv u hu] at this
    rwa [← this]

/-- Pulled-back `S¹` flow `Φ̂_α(u) = Ψ₃⁻¹(Φ̄_α(Ψ₃(u)))` on `S.sphereShell3 ⊆ ℝ³`. -/
def sphereFlow3 (S : RotatingDegenerateVacuumExterior4) (α : ℝ) (u : Vec3) : Vec3 :=
  S.Ψ₃_inv (S.spatialFlow3 α (S.Ψ₃ u))

lemma sphereFlow3_maps_shell (S : RotatingDegenerateVacuumExterior4)
    (α : ℝ) {u : Vec3} (hu : u ∈ S.sphereShell3) :
    S.sphereFlow3 α u ∈ S.sphereShell3 := by
  have hq : S.spatialFlow3 α (S.Ψ₃ u) ∈ S.W_col := S.spatialFlow3_maps α hu.2
  have hq_Ω : S.spatialFlow3 α (S.Ψ₃ u) ∈ S.Ω₃ := S.W_col_sub hq
  refine ⟨S.Ψ₃_inv_maps_ambient hq_Ω, ?_⟩
  unfold sphereFlow3
  rwa [S.Ψ₃_right_inv _ hq_Ω]

lemma Ψ₃_sphereFlow3 (S : RotatingDegenerateVacuumExterior4)
    (α : ℝ) {u : Vec3} (hu : u ∈ S.sphereShell3) :
    S.Ψ₃ (S.sphereFlow3 α u) = S.spatialFlow3 α (S.Ψ₃ u) :=
  S.Ψ₃_right_inv _ (S.W_col_sub (S.spatialFlow3_maps α hu.2))

lemma sphereFlow3_preserves_unitSphere3 (S : RotatingDegenerateVacuumExterior4)
    (α : ℝ) {u : Vec3} (hu : u ∈ unitSphere3) :
    S.sphereFlow3 α u ∈ unitSphere3 := by
  have hsh : u ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hu
  have hsh' : S.sphereFlow3 α u ∈ S.sphereShell3 := S.sphereFlow3_maps_shell α hsh
  rw [S.mem_unitSphere3_iff_Ψ₃_mem_horizon hsh'.1, S.Ψ₃_sphereFlow3 α hsh]
  exact S.spatialFlow3_preserves_horizon α ⟨u, hu, rfl⟩

lemma sphereFlow3_zero (S : RotatingDegenerateVacuumExterior4)
    {u : Vec3} (hu : u ∈ S.sphereShell3) :
    S.sphereFlow3 0 u = u := by
  unfold sphereFlow3
  rw [S.spatialFlow3_zero hu.2, S.Ψ₃_left_inv u hu.1]

lemma sphereFlow3_add (S : RotatingDegenerateVacuumExterior4)
    (α β : ℝ) {u : Vec3} (hu : u ∈ S.sphereShell3) :
    S.sphereFlow3 (α + β) u = S.sphereFlow3 α (S.sphereFlow3 β u) := by
  unfold sphereFlow3
  rw [S.spatialFlow3_add α β hu.2,
      S.Ψ₃_right_inv _ (S.W_col_sub (S.spatialFlow3_maps β hu.2))]

lemma sphereFlow3_period (S : RotatingDegenerateVacuumExterior4)
    {u : Vec3} (hu : u ∈ S.sphereShell3) :
    S.sphereFlow3 (2 * Real.pi) u = u := by
  unfold sphereFlow3
  rw [S.spatialFlow3_period hu.2, S.Ψ₃_left_inv u hu.1]

lemma contDiffOn_sphereFlow3 (S : RotatingDegenerateVacuumExterior4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => S.sphereFlow3 p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ S.sphereShell3) := by
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => (p.1, S.Ψ₃ p.2))
      ((Set.univ : Set ℝ) ×ˢ S.sphereShell3) := by
    refine contDiffOn_fst.prodMk ?_
    exact (S.contDiffOn_Ψ₃.mono fun u hu => hu.1).comp contDiffOn_snd (fun p hp => hp.2)
  have hm1 : MapsTo (fun p : ℝ × Vec3 => (p.1, S.Ψ₃ p.2))
      ((Set.univ : Set ℝ) ×ˢ S.sphereShell3) ((Set.univ : Set ℝ) ×ˢ S.W_col) :=
    fun p hp => ⟨trivial, hp.2.2⟩
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => S.spatialFlow3 p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ S.W_col) :=
    contDiffOn_pi.mpr fun i => S.contDiffOn_spatialFlow3 i
  have hm2 : MapsTo (fun p : ℝ × Vec3 => S.spatialFlow3 p.1 (S.Ψ₃ p.2))
      ((Set.univ : Set ℝ) ×ˢ S.sphereShell3) S.Ω₃ :=
    fun p hp => S.W_col_sub (S.spatialFlow3_maps p.1 hp.2.2)
  exact S.contDiffOn_Ψ₃_inv.comp (h2.comp h1 hm1) hm2

/-- Pulled-back `S¹` generator `Ẑ(u) = (d/dα)|_{α=0} Φ̂_α(u)` on `S.sphereShell3`. -/
def sphereGen3 (S : RotatingDegenerateVacuumExterior4) (u : Vec3) : Vec3 :=
  fun i => deriv (fun α : ℝ => S.sphereFlow3 α u i) 0

lemma hasDerivAt_sphereFlow3 (S : RotatingDegenerateVacuumExterior4)
    {u : Vec3} (hu : u ∈ S.sphereShell3) (α₀ : ℝ) :
    HasDerivAt (fun α : ℝ => S.sphereFlow3 α u)
      (fderiv ℝ (fun p : ℝ × Vec3 => S.sphereFlow3 p.1 p.2) (α₀, u) ((1 : ℝ), (0 : Vec3))) α₀ := by
  have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ S.sphereShell3) :=
    isOpen_univ.prod S.isOpen_sphereShell3
  have hd : DifferentiableAt ℝ (fun p : ℝ × Vec3 => S.sphereFlow3 p.1 p.2) (α₀, u) :=
    ((S.contDiffOn_sphereFlow3.contDiffAt (hopen.mem_nhds ⟨trivial, hu⟩)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hin : HasDerivAt (fun α : ℝ => (α, u)) ((1 : ℝ), (0 : Vec3)) α₀ :=
    (hasDerivAt_id α₀).prodMk (hasDerivAt_const α₀ u)
  exact hd.hasFDerivAt.comp_hasDerivAt α₀ hin

lemma sphereGen3_eq_fderiv (S : RotatingDegenerateVacuumExterior4)
    {u : Vec3} (hu : u ∈ S.sphereShell3) :
    S.sphereGen3 u =
      fderiv ℝ (fun p : ℝ × Vec3 => S.sphereFlow3 p.1 p.2) (0, u) ((1 : ℝ), (0 : Vec3)) := by
  have hd := S.hasDerivAt_sphereFlow3 hu 0
  ext i
  have hdi : HasDerivAt (fun α : ℝ => S.sphereFlow3 α u i)
      ((fderiv ℝ (fun p : ℝ × Vec3 => S.sphereFlow3 p.1 p.2) (0, u) ((1 : ℝ), (0 : Vec3))) i) 0 :=
    (coordCLM3 i).hasFDerivAt.comp_hasDerivAt 0 hd
  exact hdi.deriv

lemma contDiffOn_sphereGen3 (S : RotatingDegenerateVacuumExterior4) :
    ContDiffOn ℝ (⊤ : ℕ∞) S.sphereGen3 S.sphereShell3 := by
  have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ S.sphereShell3) :=
    isOpen_univ.prod S.isOpen_sphereShell3
  have hdf : ContDiffOn ℝ (⊤ : ℕ∞)
      (fderiv ℝ (fun p : ℝ × Vec3 => S.sphereFlow3 p.1 p.2))
      ((Set.univ : Set ℝ) ×ˢ S.sphereShell3) :=
    S.contDiffOn_sphereFlow3.fderiv_of_isOpen hopen (by simp)
  have hcomp : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : Vec3 =>
        fderiv ℝ (fun p : ℝ × Vec3 => S.sphereFlow3 p.1 p.2) (0, u) ((1 : ℝ), (0 : Vec3)))
      S.sphereShell3 := by
    have hin : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : Vec3 => ((0 : ℝ), u)) S.sphereShell3 :=
      contDiffOn_const.prodMk contDiffOn_id
    have hm : MapsTo (fun u : Vec3 => ((0 : ℝ), u)) S.sphereShell3
        ((Set.univ : Set ℝ) ×ˢ S.sphereShell3) := fun u hu => ⟨trivial, hu⟩
    exact (ContinuousLinearMap.apply ℝ Vec3 ((1 : ℝ), (0 : Vec3))).contDiff.comp_contDiffOn
      (hdf.comp hin hm)
  exact hcomp.congr fun u hu => S.sphereGen3_eq_fderiv hu

lemma sphereGen3_tangent_unitSphere3 (S : RotatingDegenerateVacuumExterior4)
    {u : Vec3} (hu : u ∈ unitSphere3) :
    (∑ i : Fin 3, u i * S.sphereGen3 u i) = 0 := by
  have hsh : u ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hu
  have hd : ∀ i : Fin 3, HasDerivAt (fun α : ℝ => S.sphereFlow3 α u i) (S.sphereGen3 u i) 0 := by
    intro i
    have h0 := (coordCLM3 i).hasFDerivAt.comp_hasDerivAt 0 (S.hasDerivAt_sphereFlow3 hsh 0)
    rwa [← S.sphereGen3_eq_fderiv hsh] at h0
  have hsq : HasDerivAt (fun α : ℝ => euclidNormSq3 (S.sphereFlow3 α u))
      (∑ i : Fin 3, 2 * u i * S.sphereGen3 u i) 0 := by
    unfold euclidNormSq3
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        HasDerivAt (fun α : ℝ => (S.sphereFlow3 α u i) ^ 2)
          (2 * u i * S.sphereGen3 u i) 0 := by
      intro i _
      have hp := (hd i).pow 2
      rw [S.sphereFlow3_zero hsh] at hp
      convert hp using 1
      ring
    exact HasDerivAt.fun_sum hterm
  have hconst : (fun α : ℝ => euclidNormSq3 (S.sphereFlow3 α u)) = fun _ => (1 : ℝ) := by
    ext α
    exact S.sphereFlow3_preserves_unitSphere3 α hu
  rw [hconst] at hsq
  have h0 : (∑ i : Fin 3, 2 * u i * S.sphereGen3 u i) = 0 :=
    hsq.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  have htwo : (∑ i : Fin 3, 2 * u i * S.sphereGen3 u i) =
      2 * (∑ i : Fin 3, u i * S.sphereGen3 u i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- Smooth `S.Φ_col`-equivariant embedding `p_H(u) = ι_H(Ψ₃(u))` of `S.sphereShell3` into `ℝ⁴`
sending `unitSphere3` onto the `S.Φ_col`-invariant horizon section `Σ_H`. -/
def horizonEmbed4 (S : RotatingDegenerateVacuumExterior4) (u : Vec3) : Vec4 :=
  S.sectionLift4 (S.Ψ₃ u)

lemma contDiffOn_horizonEmbed4 (S : RotatingDegenerateVacuumExterior4) :
    ContDiffOn ℝ (⊤ : ℕ∞) S.horizonEmbed4 S.sphereShell3 :=
  S.contDiffOn_sectionLift4.comp
    (S.contDiffOn_Ψ₃.mono fun _ hu => hu.1)
    (fun _ hu => hu.2)

lemma spatialProj4_horizonEmbed4 (S : RotatingDegenerateVacuumExterior4) (u : Vec3) :
    spatialProj4 (S.horizonEmbed4 u) = S.Ψ₃ u :=
  spatialProj4_spacetimePoint4 (S.sectionTimeShift3 (S.Ψ₃ u)) (S.Ψ₃ u)

lemma horizonEmbed4_maps_collar (S : RotatingDegenerateVacuumExterior4)
    {u : Vec3} (hu : u ∈ S.sphereShell3) :
    S.horizonEmbed4 u ∈ stationaryCylinder4 S.W_col := by
  change spatialProj4 (S.horizonEmbed4 u) ∈ S.W_col
  rw [S.spatialProj4_horizonEmbed4]
  exact hu.2

lemma horizonEmbed4_maps_horizon (S : RotatingDegenerateVacuumExterior4)
    {u : Vec3} (hu : u ∈ unitSphere3) :
    S.horizonEmbed4 u ∈ stationaryCylinder4 S.horizonSection3 := by
  change spatialProj4 (S.horizonEmbed4 u) ∈ S.horizonSection3
  rw [S.spatialProj4_horizonEmbed4]
  exact ⟨u, hu, rfl⟩

lemma Φ_col_horizonEmbed4 (S : RotatingDegenerateVacuumExterior4)
    (α : ℝ) {u : Vec3} (hu : u ∈ S.sphereShell3) :
    S.Φ_col α (S.horizonEmbed4 u) = S.horizonEmbed4 (S.sphereFlow3 α u) := by
  unfold horizonEmbed4
  rw [S.Φ_col_sectionLift4 α hu.2, S.Ψ₃_sphereFlow3 α hu]

lemma Z_col_horizonEmbed4 (S : RotatingDegenerateVacuumExterior4)
    {u : Vec3} (hu : u ∈ S.sphereShell3) :
    S.Z_col (S.horizonEmbed4 u) = fderiv ℝ S.horizonEmbed4 u (S.sphereGen3 u) := by
  have hp_col : S.horizonEmbed4 u ∈ stationaryCylinder4 S.W_col :=
    S.horizonEmbed4_maps_collar hu
  have hemb_diff : DifferentiableAt ℝ S.horizonEmbed4 u :=
    ((S.contDiffOn_horizonEmbed4.contDiffAt (S.isOpen_sphereShell3.mem_nhds hu)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hflow_deriv : HasDerivAt (fun α : ℝ => S.sphereFlow3 α u) (S.sphereGen3 u) 0 := by
    have h0 := S.hasDerivAt_sphereFlow3 hu 0
    rwa [← S.sphereGen3_eq_fderiv hu] at h0
  have hrhs : HasDerivAt (fun α : ℝ => S.horizonEmbed4 (S.sphereFlow3 α u))
      (fderiv ℝ S.horizonEmbed4 u (S.sphereGen3 u)) 0 := by
    have hemb_at : HasFDerivAt S.horizonEmbed4 (fderiv ℝ S.horizonEmbed4 u) (S.sphereFlow3 0 u) := by
      rw [S.sphereFlow3_zero hu]
      exact hemb_diff.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt 0 (l := S.horizonEmbed4)
      (f := fun α : ℝ => S.sphereFlow3 α u) hemb_at hflow_deriv
  ext μ
  rw [← S.periodic_collar_flow.flow_generator _ hp_col μ]
  have heq : (fun α : ℝ => S.Φ_col α (S.horizonEmbed4 u) μ) =
      fun α : ℝ => S.horizonEmbed4 (S.sphereFlow3 α u) μ := by
    ext α
    rw [S.Φ_col_horizonEmbed4 α hu]
  rw [heq]
  exact ((coordCLM4 μ).hasFDerivAt.comp_hasDerivAt 0 hrhs).deriv

/-- Smooth boundary defining function `ρ₄(x) = ½ (‖Ψ₃⁻¹(π(x))‖² - 1)` on `ℝ × S.Ω₃`:
`ρ₄ = 0` on `ℋ = ℝ × ∂Q` and `ρ₄ > 0` on `E = ℝ × Q`. -/
def horizonDef4 (S : RotatingDegenerateVacuumExterior4) (x : Vec4) : ℝ :=
  (1 / 2 : ℝ) * (euclidNormSq3 (S.Ψ₃_inv (spatialProj4 x)) - 1)

lemma contDiffOn_horizonDef4 (S : RotatingDegenerateVacuumExterior4) :
    ContDiffOn ℝ (⊤ : ℕ∞) S.horizonDef4 (stationaryCylinder4 S.Ω₃) := by
  unfold horizonDef4
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => S.Ψ₃_inv (spatialProj4 x))
      (stationaryCylinder4 S.Ω₃) :=
    S.contDiffOn_Ψ₃_inv.comp contDiff_spatialProj4.contDiffOn (fun x hx => hx)
  exact contDiffOn_const.mul ((contDiff_euclidNormSq3.comp_contDiffOn h1).sub contDiffOn_const)

lemma horizonDef4_eq_zero_on_horizon (S : RotatingDegenerateVacuumExterior4)
    {x : Vec4} (hx : x ∈ stationaryCylinder4 S.horizonSection3) :
    S.horizonDef4 x = 0 := by
  rcases hx with ⟨u, hu, heq⟩
  unfold horizonDef4
  change (1 / 2 : ℝ) * (euclidNormSq3 (S.Ψ₃_inv (spatialProj4 x)) - 1) = 0
  rw [← heq, S.Ψ₃_left_inv u (S.unitSphere3_sub_exteriorBall3_r_in hu)]
  have hu1 : euclidNormSq3 u = 1 := hu
  rw [hu1, sub_self, mul_zero]

lemma horizonDef4_pos_iff_mem_Q (S : RotatingDegenerateVacuumExterior4)
    {x : Vec4} (hx : x ∈ stationaryCylinder4 S.Ω₃) :
    0 < S.horizonDef4 x ↔ spatialProj4 x ∈ S.Q := by
  rw [S.mem_Q_iff]
  unfold horizonDef4 exteriorBall3
  change (0 < (1 / 2 : ℝ) * (euclidNormSq3 (S.Ψ₃_inv (spatialProj4 x)) - 1)) ↔
    spatialProj4 x ∈ S.Ω₃ ∧ (1 : ℝ) ^ 2 < euclidNormSq3 (S.Ψ₃_inv (spatialProj4 x))
  constructor
  · intro hpos
    exact ⟨hx, by linarith⟩
  · rintro ⟨_, hgt⟩
    linarith

/-- Raw horizon null generator `K(x) = T(x) - Ω_rot Z_col(x)`. -/
def rawGen4 (S : RotatingDegenerateVacuumExterior4) (x : Vec4) : Vec4 :=
  stationaryVec4 x - S.Ω_rot • S.Z_col x

/-- Proportionality factor `λ(x)` satisfying `K_♭(x) = λ(x) dρ₄(x)` along `ℋ`. -/
def genScale4 (S : RotatingDegenerateVacuumExterior4) (x : Vec4) : ℝ :=
  (∑ μ : Fin 4, covectorLower4 S.g S.rawGen4 x μ * pderiv4 μ S.horizonDef4 x) /
    (∑ μ : Fin 4, (pderiv4 μ S.horizonDef4 x) ^ 2)

lemma dirDeriv4_horizonDef4_radial (S : RotatingDegenerateVacuumExterior4)
    {u : Vec3} (hu : u ∈ unitSphere3) (t : ℝ) :
    dirDeriv4 S.horizonDef4 (spacetimePoint4 t (S.Ψ₃ u))
      (spacetimePoint4 0 (fderiv ℝ S.Ψ₃ u u)) = 1 := by
  have hu_ext : u ∈ exteriorBall3 S.r_in := S.unitSphere3_sub_exteriorBall3_r_in hu
  have hΨ_diff : DifferentiableAt ℝ S.Ψ₃ u :=
    ((S.contDiffOn_Ψ₃.contDiffAt ((isOpen_exteriorBall3 S.r_in).mem_nhds hu_ext)).of_le
      (by simp)).differentiableAt one_ne_zero
  let x₀ : Vec4 := spacetimePoint4 t (S.Ψ₃ u)
  have hx₀_Ω : x₀ ∈ stationaryCylinder4 S.Ω₃ := by
    rw [mem_stationaryCylinder4_spacetimePoint4]
    exact S.Ψ₃_maps_ambient hu_ext
  have hρ_diff : DifferentiableAt ℝ S.horizonDef4 x₀ :=
    ((S.contDiffOn_horizonDef4.contDiffAt
      ((isOpen_stationaryCylinder4 S.isOpen_Ω₃).mem_nhds hx₀_Ω)).of_le
      (by simp)).differentiableAt one_ne_zero
  let γ : ℝ → Vec4 := fun s => spacetimePoint4 t (S.Ψ₃ ((1 + s) • u))
  have hγ_deriv : HasDerivAt γ (spacetimePoint4 0 (fderiv ℝ S.Ψ₃ u u)) 0 := by
    have hlin : HasDerivAt (fun s : ℝ => (1 + s) • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const u
    have hΨ_s : HasDerivAt (fun s : ℝ => S.Ψ₃ ((1 + s) • u)) (fderiv ℝ S.Ψ₃ u u) 0 := by
      have hat : HasFDerivAt S.Ψ₃ (fderiv ℝ S.Ψ₃ u) ((1 + (0 : ℝ)) • u) := by
        simpa using hΨ_diff.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt 0 (l := S.Ψ₃) (f := fun s : ℝ => (1 + s) • u) hat hlin
    have hγ_eq : γ = fun s : ℝ =>
        t • basisVec4 0 + ∑ i : Fin 3, (S.Ψ₃ ((1 + s) • u) i) • basisVec4 i.succ := by
      ext s μ
      cases μ using Fin.cases with
      | zero => simp [γ, basisVec4, Fin.sum_univ_three]
      | succ j =>
        simp [γ, basisVec4, Fin.sum_univ_three]
        fin_cases j <;> simp
    have hv_eq : spacetimePoint4 0 (fderiv ℝ S.Ψ₃ u u) =
        (0 : Vec4) + ∑ i : Fin 3, (fderiv ℝ S.Ψ₃ u u i) • basisVec4 i.succ := by
      ext μ
      cases μ using Fin.cases with
      | zero => simp [spacetimePoint4, basisVec4, Fin.sum_univ_three]
      | succ j =>
        simp [spacetimePoint4, basisVec4, Fin.sum_univ_three]
        fin_cases j <;> simp
    rw [hγ_eq, hv_eq]
    refine (hasDerivAt_const (0 : ℝ) (t • basisVec4 0)).add ?_
    refine HasDerivAt.fun_sum fun i _ => ?_
    exact ((coordCLM3 i).hasFDerivAt.comp_hasDerivAt 0 hΨ_s).smul_const (basisVec4 i.succ)
  have hcomp_deriv : HasDerivAt (fun s : ℝ => S.horizonDef4 (γ s))
      (fderiv ℝ S.horizonDef4 x₀ (spacetimePoint4 0 (fderiv ℝ S.Ψ₃ u u))) 0 := by
    have hγ0 : γ 0 = x₀ := by simp [γ, x₀]
    have hat : HasFDerivAt S.horizonDef4 (fderiv ℝ S.horizonDef4 x₀) (γ 0) := by
      rw [hγ0]; exact hρ_diff.hasFDerivAt
    exact hat.comp_hasDerivAt 0 hγ_deriv
  have hev : (fun s : ℝ => S.horizonDef4 (γ s)) =ᶠ[nhds 0]
      fun s : ℝ => (1 / 2 : ℝ) * ((1 + s) ^ 2 - 1) := by
    have hpre : ContinuousAt (fun s : ℝ => (1 + s) • u) 0 :=
      ((continuous_const.add continuous_id).smul continuous_const).continuousAt
    have hnhds : {s : ℝ | (1 + s) • u ∈ exteriorBall3 S.r_in} ∈ nhds (0 : ℝ) := by
      apply hpre.preimage_mem_nhds
      simpa using (isOpen_exteriorBall3 S.r_in).mem_nhds hu_ext
    filter_upwards [hnhds] with s hs
    simp only [γ, horizonDef4, spatialProj4_spacetimePoint4, S.Ψ₃_left_inv _ hs,
      euclidNormSq3_smul]
    have hu1 : euclidNormSq3 u = 1 := hu
    rw [hu1, mul_one]
  have hexact : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * ((1 + s) ^ 2 - 1)) 1 0 := by
    have h1 : HasDerivAt (fun s : ℝ => ((1 + s) ^ 2 - 1)) (2 * (1 + (0 : ℝ)) * 1) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).sub_const 1
    have h2 := h1.const_mul (1 / 2 : ℝ)
    convert h2 using 1
    norm_num
  have h1 := (hexact.congr_of_eventuallyEq hev).unique hcomp_deriv
  rw [dirDeriv4, ← fderiv_apply_eq_sum_pderiv4]
  exact h1.symm

lemma horizonDef4_grad_ne_zero (S : RotatingDegenerateVacuumExterior4)
    {x : Vec4} (hx : x ∈ stationaryCylinder4 S.horizonSection3) :
    ∃ μ : Fin 4, pderiv4 μ S.horizonDef4 x ≠ 0 := by
  rcases hx with ⟨u, hu, heq⟩
  have hx_eq : x = spacetimePoint4 (x 0) (S.Ψ₃ u) := by
    rw [heq, spacetimePoint4_eta]
  have hdir : dirDeriv4 S.horizonDef4 x (spacetimePoint4 0 (fderiv ℝ S.Ψ₃ u u)) = 1 := by
    rw [hx_eq]
    exact S.dirDeriv4_horizonDef4_radial hu (x 0)
  by_contra hzero
  push Not at hzero
  simp only [dirDeriv4, hzero, mul_zero, Finset.sum_const_zero] at hdir
  norm_num at hdir

lemma rawGen4_lower_eq_genScale4_smul (S : RotatingDegenerateVacuumExterior4)
    {x : Vec4} (hx : x ∈ stationaryCylinder4 S.horizonSection3) :
    covectorLower4 S.g S.rawGen4 x =
      S.genScale4 x • (fun μ : Fin 4 => pderiv4 μ S.horizonDef4 x) := by
  have hx_Ω : x ∈ stationaryCylinder4 S.Ω₃ :=
    S.horizonSection3_sub_Ω₃ hx
  apply covec4_eq_smul_of_ker_sub (S.horizonDef4_grad_ne_zero hx)
  intro v hv
  have hdir : dirDeriv4 (fun y => euclidNormSq3 (S.Ψ₃_inv (spatialProj4 y))) x v = 0 := by
    have hf_diff : DifferentiableAt ℝ (fun y => euclidNormSq3 (S.Ψ₃_inv (spatialProj4 y))) x := by
      have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec4 => euclidNormSq3 (S.Ψ₃_inv (spatialProj4 y)))
          (stationaryCylinder4 S.Ω₃) :=
        contDiff_euclidNormSq3.comp_contDiffOn
          (S.contDiffOn_Ψ₃_inv.comp contDiff_spatialProj4.contDiffOn fun y hy => hy)
      exact ((h1.contDiffAt ((isOpen_stationaryCylinder4 S.isOpen_Ω₃).mem_nhds hx_Ω)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hrel : ∀ μ : Fin 4,
        pderiv4 μ S.horizonDef4 x =
          (1 / 2 : ℝ) * pderiv4 μ (fun y => euclidNormSq3 (S.Ψ₃_inv (spatialProj4 y))) x := by
      intro μ
      change pderiv4 μ
        (fun y => (1 / 2 : ℝ) * (euclidNormSq3 (S.Ψ₃_inv (spatialProj4 y)) - 1)) x = _
      rw [pderiv4_const_mul (hf_diff.fun_sub (differentiableAt_const 1)) (1 / 2) μ,
          pderiv4_sub hf_diff (differentiableAt_const 1) μ, pderiv4_const, sub_zero]
    unfold dirDeriv4
    have h2 : (∑ μ : Fin 4, v μ * pderiv4 μ S.horizonDef4 x) =
        (1 / 2 : ℝ) * (∑ μ : Fin 4,
          v μ * pderiv4 μ (fun y => euclidNormSq3 (S.Ψ₃_inv (spatialProj4 y))) x) := by
      simp_rw [hrel]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => by ring
    linarith
  have horth := S.generator_normal_to_horizon x hx v hdir
  have hgs : ∀ a b : Fin 4, S.g x a b = S.g x b a := fun a b => by
    have := congr_fun (congr_fun (S.vacuum.lorentzian x hx_Ω).symm b) a
    simpa [Matrix.transpose_apply] using this
  have hbilin : bilinForm4 (S.g x) (S.rawGen4 x) v =
      ∑ μ : Fin 4, v μ * covectorLower4 S.g S.rawGen4 x μ := by
    unfold bilinForm4 covectorLower4
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hgs ν μ]
    ring
  rw [← hbilin]
  exact horth

lemma genScale4_ne_zero_on_horizon (S : RotatingDegenerateVacuumExterior4)
    {x : Vec4} (hx : x ∈ stationaryCylinder4 S.horizonSection3) :
    S.genScale4 x ≠ 0 := by
  intro hzero
  have hlow := S.rawGen4_lower_eq_genScale4_smul hx
  rw [hzero, zero_smul] at hlow
  have hx_Ω : x ∈ stationaryCylinder4 S.Ω₃ := S.horizonSection3_sub_Ω₃ hx
  have hu : IsUnit (S.g x).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt (S.vacuum.lorentzian x hx_Ω).det_neg)
  have hK0 : S.rawGen4 x = 0 := by
    ext σ
    have hmul : ∑ α : Fin 4, (S.g x)⁻¹ σ α * covectorLower4 S.g S.rawGen4 x α = 0 := by
      simp [hlow]
    unfold covectorLower4 at hmul
    have hswap : (∑ α : Fin 4, (S.g x)⁻¹ σ α * ∑ μ : Fin 4, S.g x α μ * S.rawGen4 x μ) =
        ∑ μ : Fin 4, (∑ α : Fin 4, (S.g x)⁻¹ σ α * S.g x α μ) * S.rawGen4 x μ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => by ring
    rw [hswap] at hmul
    have hinv : ∀ μ : Fin 4,
        (∑ α : Fin 4, (S.g x)⁻¹ σ α * S.g x α μ) = if σ = μ then 1 else 0 := fun μ => by
      have := congr_fun (congr_fun (Matrix.nonsing_inv_mul (S.g x) hu) σ) μ
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    simp_rw [hinv] at hmul
    simpa using hmul
  exact S.generator_nonvanishing x hx hK0

lemma genScale4_spacetimePoint4_eq (S : RotatingDegenerateVacuumExterior4)
    (t : ℝ) {q : Vec3} (hq : q ∈ S.W_col) :
    S.genScale4 (spacetimePoint4 t q) = S.genScale4 (spacetimePoint4 0 q) := by
  have hq_Ω : q ∈ S.Ω₃ := S.W_col_sub hq
  have hg_eq : S.g (spacetimePoint4 t q) = S.g (spacetimePoint4 0 q) :=
    S.metric_spacetimePoint4_eq hq_Ω t
  have hK_eq : S.rawGen4 (spacetimePoint4 t q) = S.rawGen4 (spacetimePoint4 0 q) := by
    unfold rawGen4 stationaryVec4
    rw [S.Z_col_spacetimePoint4_eq t hq]
  have hdρ_eq : ∀ μ : Fin 4,
      pderiv4 μ S.horizonDef4 (spacetimePoint4 t q) =
        pderiv4 μ S.horizonDef4 (spacetimePoint4 0 q) := by
    intro μ
    let f₃ : Vec3 → ℝ := fun q' => (1 / 2 : ℝ) * (euclidNormSq3 (S.Ψ₃_inv q') - 1)
    have hf4 : S.horizonDef4 = fun y : Vec4 => f₃ (spatialProj4 y) := rfl
    have hdiff_s : ∀ s : ℝ, DifferentiableAt ℝ S.horizonDef4 (spacetimePoint4 s q) := fun s => by
      have hs : spacetimePoint4 s q ∈ stationaryCylinder4 S.Ω₃ :=
        (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ s q).mpr hq_Ω
      exact ((S.contDiffOn_horizonDef4.contDiffAt
        ((isOpen_stationaryCylinder4 S.isOpen_Ω₃).mem_nhds hs)).of_le
        (by simp)).differentiableAt one_ne_zero
    cases μ using Fin.cases with
    | zero =>
      have h0 : ∀ s : ℝ, pderiv4 0 S.horizonDef4 (spacetimePoint4 s q) = 0 := fun s =>
        pderiv4_eq_zero_of_indep (hdiff_s s) fun r => by
          have hsp : spatialProj4 (spacetimePoint4 s q + r • basisVec4 0) =
              spatialProj4 (spacetimePoint4 s q) := by
            ext j; simp [spatialProj4, basisVec4]
          change f₃ (spatialProj4 (spacetimePoint4 s q + r • basisVec4 0)) =
            f₃ (spatialProj4 (spacetimePoint4 s q))
          rw [hsp]
      rw [h0 t, h0 0]
    | succ i =>
      have hshift : ∀ s : ℝ,
          (fun r : ℝ => S.horizonDef4 (spacetimePoint4 s q + r • basisVec4 i.succ)) =
            fun r : ℝ => f₃ (q + r • basisVec3 i) := by
        intro s
        ext r
        have hsp : spatialProj4 (spacetimePoint4 s q + r • basisVec4 i.succ) =
            q + r • basisVec3 i := by
          ext j
          simp [spatialProj4, spacetimePoint4, basisVec4, basisVec3, Fin.succ_inj]
        change f₃ (spatialProj4 (spacetimePoint4 s q + r • basisVec4 i.succ)) = _
        rw [hsp]
      have hderiv : ∀ s : ℝ,
          pderiv4 i.succ S.horizonDef4 (spacetimePoint4 s q) =
            deriv (fun r : ℝ => f₃ (q + r • basisVec3 i)) 0 := by
        intro s
        have h0_eq : spacetimePoint4 s q + (0 : ℝ) • basisVec4 i.succ = spacetimePoint4 s q := by
          simp
        have hat : HasFDerivAt S.horizonDef4
            (fderiv ℝ S.horizonDef4 (spacetimePoint4 s q))
            (spacetimePoint4 s q + (0 : ℝ) • basisVec4 i.succ) := by
          rw [h0_eq]; exact (hdiff_s s).hasFDerivAt
        have hcomp := HasFDerivAt.comp_hasDerivAt 0 (l := S.horizonDef4)
          (f := fun r : ℝ => spacetimePoint4 s q + r • basisVec4 i.succ) hat
          (hasDerivAt_shift_basisVec4 (spacetimePoint4 s q) i.succ 0)
        have hd1 := hcomp.deriv
        have hfn_eq : (S.horizonDef4 ∘ fun r : ℝ => spacetimePoint4 s q + r • basisVec4 i.succ) =
            fun r : ℝ => f₃ (q + r • basisVec3 i) := hshift s
        rw [hfn_eq] at hd1
        exact hd1.symm
      rw [hderiv t, hderiv 0]
  unfold genScale4 covectorLower4
  simp_rw [hg_eq, hK_eq, hdρ_eq]

lemma contDiffOn_genScale4_shell (S : RotatingDegenerateVacuumExterior4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u : Vec3 => S.genScale4 (S.horizonEmbed4 u))
      {u ∈ S.sphereShell3 | (∑ μ : Fin 4, (pderiv4 μ S.horizonDef4 (S.horizonEmbed4 u)) ^ 2) ≠ 0} := by
  let U : Set Vec3 :=
    {u ∈ S.sphereShell3 | (∑ μ : Fin 4, (pderiv4 μ S.horizonDef4 (S.horizonEmbed4 u)) ^ 2) ≠ 0}
  have hU_sub : U ⊆ S.sphereShell3 := fun u hu => hu.1
  have hemb : ContDiffOn ℝ (⊤ : ℕ∞) S.horizonEmbed4 U := S.contDiffOn_horizonEmbed4.mono hU_sub
  have hm_col : MapsTo S.horizonEmbed4 U (stationaryCylinder4 S.W_col) :=
    fun u hu => S.horizonEmbed4_maps_collar hu.1
  have hm_Ω : MapsTo S.horizonEmbed4 U (stationaryCylinder4 S.Ω₃) :=
    fun u hu => S.W_col_sub (hm_col hu)
  have hpρ : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : Vec3 => pderiv4 μ S.horizonDef4 (S.horizonEmbed4 u)) U := fun μ =>
    (contDiffOn_pderiv4_top μ (isOpen_stationaryCylinder4 S.isOpen_Ω₃)
      S.contDiffOn_horizonDef4).comp hemb hm_Ω
  have hK : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : Vec3 => covectorLower4 S.g S.rawGen4 (S.horizonEmbed4 u) α) U := by
    intro α
    unfold covectorLower4 rawGen4
    refine ContDiffOn.sum fun ν _ => ?_
    have hg_α : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : Vec3 => S.g (S.horizonEmbed4 u) α ν) U :=
      (S.vacuum.smooth α ν).comp hemb hm_Ω
    have hZ_ν : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : Vec3 => S.Z_col (S.horizonEmbed4 u) ν) U :=
      (S.periodic_collar_flow.killing.smooth ν).comp hemb hm_col
    exact hg_α.mul (contDiffOn_const.sub (contDiffOn_const.mul hZ_ν))
  have hnum : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : Vec3 => ∑ μ : Fin 4,
        covectorLower4 S.g S.rawGen4 (S.horizonEmbed4 u) μ *
          pderiv4 μ S.horizonDef4 (S.horizonEmbed4 u)) U :=
    ContDiffOn.sum fun μ _ => (hK μ).mul (hpρ μ)
  have hden : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : Vec3 => ∑ μ : Fin 4, (pderiv4 μ S.horizonDef4 (S.horizonEmbed4 u)) ^ 2) U :=
    ContDiffOn.sum fun μ _ => (hpρ μ).pow 2
  exact hnum.div hden fun u hu => hu.2

/-- Constant time-orientation sign `ε_K ∈ {+1, -1}` of the horizon generator on `ℋ`, normalized so
that `K̃_♭ = |λ| dρ₄` points strictly toward the exterior `S.Q`. -/
def ε_K (S : RotatingDegenerateVacuumExterior4) : ℝ :=
  if 0 < S.genScale4 (S.horizonEmbed4 (mkVec3 1 0 0)) then 1 else -1

lemma ε_K_sq (S : RotatingDegenerateVacuumExterior4) : S.ε_K ^ 2 = 1 := by
  unfold ε_K
  split_ifs <;> norm_num

lemma ε_K_ne_zero (S : RotatingDegenerateVacuumExterior4) : S.ε_K ≠ 0 := by
  unfold ε_K
  split_ifs <;> norm_num

lemma ε_K_mul_genScale4_pos (S : RotatingDegenerateVacuumExterior4)
    {x : Vec4} (hx : x ∈ stationaryCylinder4 S.horizonSection3) :
    0 < S.ε_K * S.genScale4 x := by
  have hu0_mem : mkVec3 1 0 0 ∈ unitSphere3 := by
    change euclidNormSq3 (mkVec3 1 0 0) = 1
    simp [euclidNormSq3, mkVec3, Fin.sum_univ_three]
  have hcont_sph : ContinuousOn (fun u : Vec3 => S.genScale4 (S.horizonEmbed4 u)) unitSphere3 := by
    refine S.contDiffOn_genScale4_shell.continuousOn.mono fun u hu => ?_
    refine ⟨S.unitSphere3_sub_sphereShell3 hu, ?_⟩
    obtain ⟨μ₀, hμ₀⟩ := S.horizonDef4_grad_ne_zero (S.horizonEmbed4_maps_horizon hu)
    exact ne_of_gt (lt_of_lt_of_le (sq_pos_of_ne_zero hμ₀)
      (Finset.single_le_sum
        (f := fun μ : Fin 4 => (pderiv4 μ S.horizonDef4 (S.horizonEmbed4 u)) ^ 2)
        (fun μ _ => sq_nonneg _) (Finset.mem_univ μ₀)))
  have hprec : IsPreconnected ((fun u : Vec3 => S.genScale4 (S.horizonEmbed4 u)) '' unitSphere3) :=
    isPathConnected_unitSphere3.isConnected.isPreconnected.image _ hcont_sph
  have hord : OrdConnected ((fun u : Vec3 => S.genScale4 (S.horizonEmbed4 u)) '' unitSphere3) :=
    isPreconnected_iff_ordConnected.mp hprec
  have h0_not_mem : (0 : ℝ) ∉ (fun u : Vec3 => S.genScale4 (S.horizonEmbed4 u)) '' unitSphere3 := by
    rintro ⟨u, hu, h0⟩
    exact S.genScale4_ne_zero_on_horizon (S.horizonEmbed4_maps_horizon hu) h0
  rcases hx with ⟨u, hu, heq⟩
  have hscale_eq : S.genScale4 x = S.genScale4 (S.horizonEmbed4 u) := by
    have hq_col : S.Ψ₃ u ∈ S.W_col := S.horizon_sub_collar ⟨u, hu, rfl⟩
    have hx_sp : x = spacetimePoint4 (x 0) (S.Ψ₃ u) := by
      rw [heq, spacetimePoint4_eta]
    rw [hx_sp, S.genScale4_spacetimePoint4_eq (x 0) hq_col]
    unfold horizonEmbed4 sectionLift4
    exact (S.genScale4_spacetimePoint4_eq (S.sectionTimeShift3 (S.Ψ₃ u)) hq_col).symm
  rw [hscale_eq]
  let a₀ := S.genScale4 (S.horizonEmbed4 (mkVec3 1 0 0))
  let a_u := S.genScale4 (S.horizonEmbed4 u)
  have ha₀_mem : a₀ ∈ (fun w : Vec3 => S.genScale4 (S.horizonEmbed4 w)) '' unitSphere3 :=
    ⟨mkVec3 1 0 0, hu0_mem, rfl⟩
  have hau_mem : a_u ∈ (fun w : Vec3 => S.genScale4 (S.horizonEmbed4 w)) '' unitSphere3 :=
    ⟨u, hu, rfl⟩
  have ha₀_ne : a₀ ≠ 0 :=
    S.genScale4_ne_zero_on_horizon (S.horizonEmbed4_maps_horizon hu0_mem)
  have hau_ne : a_u ≠ 0 :=
    S.genScale4_ne_zero_on_horizon (S.horizonEmbed4_maps_horizon hu)
  unfold ε_K
  change 0 < (if 0 < a₀ then (1 : ℝ) else -1) * a_u
  split_ifs with hpos
  · rw [one_mul]
    by_contra hle
    push Not at hle
    have hlt : a_u < 0 := lt_of_le_of_ne hle hau_ne
    exact h0_not_mem (hord.out hau_mem ha₀_mem ⟨hle, le_of_lt hpos⟩)
  · rw [neg_one_mul, neg_pos]
    have hlt₀ : a₀ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) ha₀_ne
    by_contra hge
    push Not at hge
    exact h0_not_mem (hord.out ha₀_mem hau_mem ⟨le_of_lt hlt₀, hge⟩)

/-- Outward-oriented horizon Killing generator `K̃(x) = ε_K (T(x) - Ω_rot Z_col(x))`. -/
def orientedGen4 (S : RotatingDegenerateVacuumExterior4) (x : Vec4) : Vec4 :=
  S.ε_K • S.rawGen4 x

lemma orientedGen4_lower_on_horizon (S : RotatingDegenerateVacuumExterior4)
    {x : Vec4} (hx : x ∈ stationaryCylinder4 S.horizonSection3) :
    covectorLower4 S.g S.orientedGen4 x =
      (S.ε_K * S.genScale4 x) • (fun μ : Fin 4 => pderiv4 μ S.horizonDef4 x) := by
  have hraw := S.rawGen4_lower_eq_genScale4_smul hx
  ext α
  have hlin : covectorLower4 S.g S.orientedGen4 x α =
      S.ε_K * covectorLower4 S.g S.rawGen4 x α := by
    unfold covectorLower4 orientedGen4
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => by ring
  rw [hlin, hraw]
  simp [mul_assoc]

lemma orientedGen4_null_on_horizon (S : RotatingDegenerateVacuumExterior4)
    {x : Vec4} (hx : x ∈ stationaryCylinder4 S.horizonSection3) :
    quadForm4 (S.g x) (S.orientedGen4 x) = 0 := by
  unfold orientedGen4 rawGen4
  rw [quadForm4_smul, S.generator_null_on_horizon x hx, mul_zero]

lemma orientedGen4_ne_zero_on_horizon (S : RotatingDegenerateVacuumExterior4)
    {x : Vec4} (hx : x ∈ stationaryCylinder4 S.horizonSection3) :
    S.orientedGen4 x ≠ 0 :=
  smul_ne_zero S.ε_K_ne_zero (S.generator_nonvanishing x hx)

/-- Every `3 × 3` symmetric positive-definite real matrix has strictly positive determinant. -/
lemma det_pos_of_posDef_symm3 {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hSymm : M.IsSymm) (hPos : ∀ v : Vec3, v ≠ 0 → 0 < quadForm3 M v) :
    0 < M.det := by
  have h10 : M 1 0 = M 0 1 := by
    have := congr_fun (congr_fun hSymm 0) 1
    simpa [Matrix.transpose_apply] using this
  have h20 : M 2 0 = M 0 2 := by
    have := congr_fun (congr_fun hSymm 0) 2
    simpa [Matrix.transpose_apply] using this
  have h21 : M 2 1 = M 1 2 := by
    have := congr_fun (congr_fun hSymm 1) 2
    simpa [Matrix.transpose_apply] using this
  have h00 : 0 < M 0 0 := by
    let v₀ : Vec3 := mkVec3 1 0 0
    have hv₀ : v₀ ≠ 0 := fun h => by
      have := congr_fun h 0; simp [v₀, mkVec3] at this
    have hq₀ := hPos v₀ hv₀
    have heq₀ : quadForm3 M v₀ = M 0 0 := by
      simp [quadForm3, bilinForm3, v₀, mkVec3, Fin.sum_univ_three]
    linarith
  have hd2 : 0 < M 0 0 * M 1 1 - (M 0 1) ^ 2 := by
    let v₁ : Vec3 := mkVec3 (M 0 1) (-M 0 0) 0
    have hv₁ : v₁ ≠ 0 := fun h => by
      have := congr_fun h 1; simp [v₁, mkVec3] at this; linarith
    have hq₁ := hPos v₁ hv₁
    have heq₁ : quadForm3 M v₁ = M 0 0 * (M 0 0 * M 1 1 - (M 0 1) ^ 2) := by
      simp only [quadForm3, bilinForm3, v₁, mkVec3, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, h10]
      have hc2 : (![M 0 1, -M 0 0, (0 : ℝ)] : Vec3) 2 = 0 := rfl
      rw [hc2]
      ring
    nlinarith
  let d₂ := M 0 0 * M 1 1 - (M 0 1) ^ 2
  let v₂ : Vec3 := mkVec3
    (M 0 1 * M 1 2 - M 1 1 * M 0 2)
    (M 0 1 * M 0 2 - M 0 0 * M 1 2)
    d₂
  have hv₂ : v₂ ≠ 0 := fun h => by
    have := congr_fun h 2
    have hv2_val : v₂ 2 = d₂ := rfl
    rw [hv2_val, Pi.zero_apply] at this
    linarith
  have hq₂ := hPos v₂ hv₂
  have heq₂ : quadForm3 M v₂ = d₂ * M.det := by
    have hv20 : v₂ 0 = M 0 1 * M 1 2 - M 1 1 * M 0 2 := rfl
    have hv21 : v₂ 1 = M 0 1 * M 0 2 - M 0 0 * M 1 2 := rfl
    have hv22 : v₂ 2 = d₂ := rfl
    simp only [quadForm3, bilinForm3, Matrix.det_fin_three, Fin.sum_univ_three,
      hv20, hv21, hv22, d₂, h10, h20, h21]
    ring
  nlinarith

/-- Finite isometry property of `S.Φ_col α` on `stationaryCylinder4 S.W_col` integrated from
`ℒ_{Z_col} g = 0`. -/
lemma Φ_col_isometry (S : RotatingDegenerateVacuumExterior4)
    (α : ℝ) {x : Vec4} (hx : x ∈ stationaryCylinder4 S.W_col) (v w : Vec4) :
    bilinForm4 (S.g (S.Φ_col α x))
      (fderiv ℝ (S.Φ_col α) x v) (fderiv ℝ (S.Φ_col α) x w) =
      bilinForm4 (S.g x) v w := by
  let Ucol : Set Vec4 := stationaryCylinder4 S.W_col
  have hUcol_open : IsOpen Ucol := isOpen_stationaryCylinder4 S.W_col_open
  have hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => S.Φ_col p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ Ucol) :=
    contDiffOn_pi.mpr fun μ => S.periodic_collar_flow.flow_smooth μ
  have hΦ_diff_α : ∀ β : ℝ, ∀ y ∈ Ucol, DifferentiableAt ℝ (S.Φ_col β) y := by
    intro β y hy
    have hp : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => S.Φ_col p.1 p.2) (β, y) :=
      hΦ_smooth.contDiffAt ((isOpen_univ.prod hUcol_open).mem_nhds ⟨trivial, hy⟩)
    have hcomp : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => S.Φ_col β z) y :=
      hp.comp y (contDiffAt_const.prodMk contDiffAt_id)
    exact (hcomp.of_le (by simp)).differentiableAt one_ne_zero
  let H : ℝ → ℝ := fun β =>
    bilinForm4 (S.g (S.Φ_col β x))
      (fderiv ℝ (S.Φ_col β) x v) (fderiv ℝ (S.Φ_col β) x w)
  have hH_zero_deriv : ∀ β₀ : ℝ, DifferentiableAt ℝ H β₀ ∧ deriv H β₀ = 0 := by
    intro β₀
    let y₀ : Vec4 := S.Φ_col β₀ x
    have hy₀ : y₀ ∈ Ucol := S.periodic_collar_flow.flow_maps β₀ x hx
    have hy₀_Ω : y₀ ∈ stationaryCylinder4 S.Ω₃ := S.W_col_sub hy₀
    let v₀ : Vec4 := fderiv ℝ (S.Φ_col β₀) x v
    let w₀ : Vec4 := fderiv ℝ (S.Φ_col β₀) x w
    have hH_shift : (fun s : ℝ => H (β₀ + s)) =ᶠ[nhds 0]
        fun s : ℝ => bilinForm4 (S.g (S.Φ_col s y₀))
          (fderiv ℝ (S.Φ_col s) y₀ v₀) (fderiv ℝ (S.Φ_col s) y₀ w₀) := by
      refine Filter.Eventually.of_forall fun s => ?_
      have hev_y : S.Φ_col (β₀ + s) =ᶠ[nhds x] fun z => S.Φ_col s (S.Φ_col β₀ z) := by
        filter_upwards [hUcol_open.mem_nhds hx] with z hz
        rw [add_comm β₀ s, S.periodic_collar_flow.flow_add s β₀ z hz]
      have hfd_eq : fderiv ℝ (S.Φ_col (β₀ + s)) x =
          (fderiv ℝ (S.Φ_col s) y₀).comp (fderiv ℝ (S.Φ_col β₀) x) := by
        have h1 : HasFDerivAt (fun z => S.Φ_col s (S.Φ_col β₀ z))
            ((fderiv ℝ (S.Φ_col s) y₀).comp (fderiv ℝ (S.Φ_col β₀) x)) x :=
          (hΦ_diff_α s y₀ hy₀).hasFDerivAt.comp x (hΦ_diff_α β₀ x hx).hasFDerivAt
        exact (h1.congr_of_eventuallyEq hev_y).fderiv
      have hy_eq : S.Φ_col (β₀ + s) x = S.Φ_col s y₀ := by
        rw [add_comm β₀ s, S.periodic_collar_flow.flow_add s β₀ x hx]
      dsimp only [H]
      rw [hy_eq, hfd_eq]
      rfl
    -- Compute `(d/ds)|_{s=0} (fderiv (Φ_col s) y₀ u) σ = ∑_μ u_μ ∂_μ Z_col^σ(y₀)`
    have hfd_deriv : ∀ (u : Vec4) (σ : Fin 4),
        HasDerivAt (fun s : ℝ => fderiv ℝ (S.Φ_col s) y₀ u σ)
          (∑ μ : Fin 4, u μ * pderiv4 μ (fun z => S.Z_col z σ) y₀) 0 := by
      intro u σ
      have h2_at : ContDiffAt ℝ 2 (fun p : ℝ × Vec4 => S.Φ_col p.1 p.2 σ) (0, y₀) :=
        ((S.periodic_collar_flow.flow_smooth σ).contDiffAt
          ((isOpen_univ.prod hUcol_open).mem_nhds ⟨trivial, hy₀⟩)).of_le (by simp)
      -- Symmetry of second derivative of `Ψ(s, z) = Φ_col s z σ` at `(0, y₀)` along `(1, 0)` and `(0, u)`
      let Ψ : ℝ × Vec4 → ℝ := fun p => S.Φ_col p.1 p.2 σ
      have hΨ_open : IsOpen ((Set.univ : Set ℝ) ×ˢ Ucol) := isOpen_univ.prod hUcol_open
      have hΨ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Ψ ((Set.univ : Set ℝ) ×ˢ Ucol) :=
        S.periodic_collar_flow.flow_smooth σ
      have hdfΨ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ Ψ) ((Set.univ : Set ℝ) ×ˢ Ucol) :=
        hΨ_smooth.fderiv_of_isOpen hΨ_open (by simp)
      have hdfΨ_diff : DifferentiableAt ℝ (fderiv ℝ Ψ) (0, y₀) :=
        ((hdfΨ_smooth.contDiffAt
          (hΨ_open.mem_nhds ⟨trivial, hy₀⟩)).of_le (by simp)).differentiableAt one_ne_zero
      have hsymm : fderiv ℝ (fderiv ℝ Ψ) (0, y₀) ((1 : ℝ), (0 : Vec4)) ((0 : ℝ), u) =
          fderiv ℝ (fderiv ℝ Ψ) (0, y₀) ((0 : ℝ), u) ((1 : ℝ), (0 : Vec4)) := by
        refine second_derivative_symmetric_of_eventually (f := Ψ) ?_ hdfΨ_diff.hasFDerivAt _ _
        filter_upwards [hΨ_open.mem_nhds ⟨trivial, hy₀⟩] with p hp
        exact (((hΨ_smooth.contDiffAt (hΨ_open.mem_nhds hp)).of_le
          (by simp)).differentiableAt one_ne_zero).hasFDerivAt
      have hlhs : HasDerivAt (fun s : ℝ => fderiv ℝ Ψ (s, y₀) ((0 : ℝ), u))
          (fderiv ℝ (fderiv ℝ Ψ) (0, y₀) ((1 : ℝ), (0 : Vec4)) ((0 : ℝ), u)) 0 := by
        have hin : HasDerivAt (fun s : ℝ => (s, y₀)) ((1 : ℝ), (0 : Vec4)) 0 :=
          (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y₀)
        have hcomp1 := HasFDerivAt.comp_hasDerivAt 0 (l := fderiv ℝ Ψ)
          (f := fun s : ℝ => (s, y₀)) hdfΨ_diff.hasFDerivAt hin
        exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), u)).hasFDerivAt.comp_hasDerivAt 0 hcomp1
      have hlhs_eq : (fun s : ℝ => fderiv ℝ (S.Φ_col s) y₀ u σ) =ᶠ[nhds 0]
          fun s : ℝ => fderiv ℝ Ψ (s, y₀) ((0 : ℝ), u) := by
        refine Filter.Eventually.of_forall fun s => ?_
        have hΨ_at : DifferentiableAt ℝ Ψ (s, y₀) :=
          ((hΨ_smooth.contDiffAt (hΨ_open.mem_nhds ⟨trivial, hy₀⟩)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hin_y : HasFDerivAt (fun z : Vec4 => (s, z))
            (ContinuousLinearMap.inr ℝ ℝ Vec4) y₀ :=
          (hasFDerivAt_const s y₀).prodMk (hasFDerivAt_id y₀)
        have hc1 : HasFDerivAt (fun z : Vec4 => S.Φ_col s z σ)
            ((fderiv ℝ Ψ (s, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ Vec4)) y₀ :=
          hΨ_at.hasFDerivAt.comp y₀ hin_y
        have hc2 : HasFDerivAt (fun z : Vec4 => S.Φ_col s z σ)
            ((coordCLM4 σ).comp (fderiv ℝ (S.Φ_col s) y₀)) y₀ :=
          (coordCLM4 σ).hasFDerivAt.comp y₀ (hΦ_diff_α s y₀ hy₀).hasFDerivAt
        have heq_clm := hc2.unique hc1
        simpa using congr_arg (fun L : Vec4 →L[ℝ] ℝ => L u) heq_clm
      have hrhs_Z : fderiv ℝ (fderiv ℝ Ψ) (0, y₀) ((0 : ℝ), u) ((1 : ℝ), (0 : Vec4)) =
          ∑ μ : Fin 4, u μ * pderiv4 μ (fun z => S.Z_col z σ) y₀ := by
        have hin_z : HasFDerivAt (fun z : Vec4 => ((0 : ℝ), z))
            (ContinuousLinearMap.inr ℝ ℝ Vec4) y₀ :=
          (hasFDerivAt_const (0 : ℝ) y₀).prodMk (hasFDerivAt_id y₀)
        have hc1 : HasFDerivAt (fun z : Vec4 => fderiv ℝ Ψ (0, z) ((1 : ℝ), (0 : Vec4)))
            (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec4))).comp
              (fderiv ℝ (fderiv ℝ Ψ) (0, y₀))).comp (ContinuousLinearMap.inr ℝ ℝ Vec4)) y₀ :=
          ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec4))).hasFDerivAt.comp (0, y₀)
            hdfΨ_diff.hasFDerivAt).comp y₀ hin_z
        have hev_Z : (fun z : Vec4 => fderiv ℝ Ψ (0, z) ((1 : ℝ), (0 : Vec4))) =ᶠ[nhds y₀]
            fun z : Vec4 => S.Z_col z σ := by
          filter_upwards [hUcol_open.mem_nhds hy₀] with z hz
          have hΨ_z : DifferentiableAt ℝ Ψ (0, z) :=
            ((hΨ_smooth.contDiffAt (hΨ_open.mem_nhds ⟨trivial, hz⟩)).of_le
              (by simp)).differentiableAt one_ne_zero
          have hd_z : HasDerivAt (fun s : ℝ => S.Φ_col s z σ)
              (fderiv ℝ Ψ (0, z) ((1 : ℝ), (0 : Vec4))) 0 :=
            HasFDerivAt.comp_hasDerivAt 0 (l := Ψ) (f := fun s : ℝ => (s, z))
              hΨ_z.hasFDerivAt ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z))
          rw [← S.periodic_collar_flow.flow_generator z hz σ]
          exact hd_z.deriv.symm
        have hcZ := hc1.congr_of_eventuallyEq hev_Z.symm
        have hfdZ := congr_arg (fun L : Vec4 →L[ℝ] ℝ => L u) hcZ.fderiv
        rw [fderiv_apply_eq_sum_pderiv4 (fun z => S.Z_col z σ) y₀ u] at hfdZ
        simpa using hfdZ.symm
      rw [hsymm, hrhs_Z] at hlhs
      exact hlhs.congr_of_eventuallyEq hlhs_eq
    have hfd_zero : ∀ u : Vec4, fderiv ℝ (S.Φ_col 0) y₀ u = u := by
      intro u
      have hev0 : S.Φ_col 0 =ᶠ[nhds y₀] id := by
        filter_upwards [hUcol_open.mem_nhds hy₀] with z hz
        exact S.periodic_collar_flow.flow_zero z hz
      have h1 : HasFDerivAt (S.Φ_col 0) (ContinuousLinearMap.id ℝ Vec4) y₀ :=
        (hasFDerivAt_id y₀).congr_of_eventuallyEq hev0
      rw [h1.fderiv]
      rfl
    have hΦ0_y : S.Φ_col 0 y₀ = y₀ := S.periodic_collar_flow.flow_zero y₀ hy₀
    have hg_deriv : ∀ a b : Fin 4,
        HasDerivAt (fun s : ℝ => S.g (S.Φ_col s y₀) a b)
          (∑ ρ : Fin 4, S.Z_col y₀ ρ * pderiv4 ρ (fun z => S.g z a b) y₀) 0 := by
      intro a b
      have hg_diff : DifferentiableAt ℝ (fun z => S.g z a b) y₀ :=
        (((S.vacuum.smooth a b).contDiffAt
          ((isOpen_stationaryCylinder4 S.isOpen_Ω₃).mem_nhds hy₀_Ω)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hγ_d : ∀ ρ : Fin 4, HasDerivAt (fun s : ℝ => S.Φ_col s y₀ ρ) (S.Z_col y₀ ρ) 0 := by
        intro ρ
        have hΨ_y : DifferentiableAt ℝ (fun p : ℝ × Vec4 => S.Φ_col p.1 p.2 ρ) (0, y₀) :=
          (((S.periodic_collar_flow.flow_smooth ρ).contDiffAt
            ((isOpen_univ.prod hUcol_open).mem_nhds ⟨trivial, hy₀⟩)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hin_s : HasDerivAt (fun s : ℝ => (s, y₀)) ((1 : ℝ), (0 : Vec4)) 0 :=
          (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y₀)
        have hd1 : HasDerivAt (fun s : ℝ => S.Φ_col s y₀ ρ)
            (fderiv ℝ (fun p : ℝ × Vec4 => S.Φ_col p.1 p.2 ρ) (0, y₀) ((1 : ℝ), (0 : Vec4))) 0 :=
          HasFDerivAt.comp_hasDerivAt 0
            (l := fun p : ℝ × Vec4 => S.Φ_col p.1 p.2 ρ) (f := fun s : ℝ => (s, y₀))
            hΨ_y.hasFDerivAt hin_s
        have hd2 := S.periodic_collar_flow.flow_generator y₀ hy₀ ρ
        have hd_eq : fderiv ℝ (fun p : ℝ × Vec4 => S.Φ_col p.1 p.2 ρ) (0, y₀) ((1 : ℝ), (0 : Vec4)) =
            S.Z_col y₀ ρ := by
          rw [← hd1.deriv, hd2]
        rwa [hd_eq] at hd1
      have hc := hasDerivAt_comp_vec4_curve (by rwa [hΦ0_y]) hγ_d
      rwa [hΦ0_y] at hc
    have hsum_deriv : HasDerivAt
        (fun s : ℝ => bilinForm4 (S.g (S.Φ_col s y₀))
          (fderiv ℝ (S.Φ_col s) y₀ v₀) (fderiv ℝ (S.Φ_col s) y₀ w₀))
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          ((∑ α : Fin 4, v₀ α * pderiv4 α (fun z => S.Z_col z μ) y₀) * S.g y₀ μ ν * w₀ ν +
           v₀ μ * (∑ ρ : Fin 4, S.Z_col y₀ ρ * pderiv4 ρ (fun z => S.g z μ ν) y₀) * w₀ ν +
           v₀ μ * S.g y₀ μ ν * (∑ α : Fin 4, w₀ α * pderiv4 α (fun z => S.Z_col z ν) y₀))) 0 := by
      unfold bilinForm4
      refine HasDerivAt.fun_sum fun μ _ => HasDerivAt.fun_sum fun ν _ => ?_
      have hv_d := hfd_deriv v₀ μ
      have hw_d := hfd_deriv w₀ ν
      have hg_d := hg_deriv μ ν
      have h12 := hv_d.fun_mul hg_d
      rw [hfd_zero v₀, hΦ0_y] at h12
      have h123 := h12.fun_mul hw_d
      rw [hfd_zero v₀, hfd_zero w₀, hΦ0_y] at h123
      convert h123 using 1
      ring
    have hlie_zero :
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          ((∑ α : Fin 4, v₀ α * pderiv4 α (fun z => S.Z_col z μ) y₀) * S.g y₀ μ ν * w₀ ν +
           v₀ μ * (∑ ρ : Fin 4, S.Z_col y₀ ρ * pderiv4 ρ (fun z => S.g z μ ν) y₀) * w₀ ν +
           v₀ μ * S.g y₀ μ ν * (∑ α : Fin 4, w₀ α * pderiv4 α (fun z => S.Z_col z ν) y₀))) =
        ∑ μ : Fin 4, ∑ ν : Fin 4, v₀ μ * w₀ ν * lieDerivMetric4 S.Z_col S.g y₀ μ ν := by
      unfold lieDerivMetric4
      simp only [Fin.sum_univ_four]
      ring
    have hzero_val :
        (∑ μ : Fin 4, ∑ ν : Fin 4, v₀ μ * w₀ ν * lieDerivMetric4 S.Z_col S.g y₀ μ ν) = 0 := by
      refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
      rw [S.periodic_collar_flow.killing.killing y₀ hy₀ μ ν, mul_zero]
    rw [hlie_zero, hzero_val] at hsum_deriv
    have hshift0 := hsum_deriv.congr_of_eventuallyEq hH_shift
    have hsub : HasDerivAt (fun t : ℝ => t - β₀) 1 β₀ := by
      simpa using (hasDerivAt_id β₀).sub_const β₀
    have h0 : β₀ - β₀ = 0 := sub_self β₀
    have hsh' : HasDerivAt (fun s : ℝ => H (β₀ + s)) 0 (β₀ - β₀) := by
      rwa [h0]
    have hcomp := HasDerivAt.comp β₀ (h := fun t : ℝ => t - β₀)
      (h₂ := fun s : ℝ => H (β₀ + s)) hsh' hsub
    have hfn : ((fun s : ℝ => H (β₀ + s)) ∘ fun t : ℝ => t - β₀) = H := by
      ext t; simp
    refine ⟨?_, ?_⟩
    · have hda := hcomp.differentiableAt
      rwa [hfn] at hda
    · have hd := hcomp.deriv
      rw [hfn] at hd
      simpa using hd
  have hH_const : H α = H 0 :=
    is_const_of_deriv_eq_zero (fun β => (hH_zero_deriv β).1)
      (fun β => (hH_zero_deriv β).2) α 0
  have hH0 : H 0 = bilinForm4 (S.g x) v w := by
    have hev0 : S.Φ_col 0 =ᶠ[nhds x] id := by
      filter_upwards [hUcol_open.mem_nhds hx] with z hz
      exact S.periodic_collar_flow.flow_zero z hz
    have hfd0 : fderiv ℝ (S.Φ_col 0) x = ContinuousLinearMap.id ℝ Vec4 :=
      ((hasFDerivAt_id x).congr_of_eventuallyEq hev0).fderiv
    dsimp only [H]
    rw [S.periodic_collar_flow.flow_zero x hx, hfd0]
    rfl
  exact hH_const.trans hH0

/-- Orthogonal projection `v - (u · v) u` onto the plane orthogonal to `u` in `ℝ³`. -/
def tangProj3 (u v : Vec3) : Vec3 :=
  v - (∑ i : Fin 3, u i * v i) • u

lemma tangProj3_orth {u : Vec3} (hu : u ∈ unitSphere3) (v : Vec3) :
    (∑ i : Fin 3, u i * tangProj3 u v i) = 0 := by
  have hu1 : (∑ i : Fin 3, (u i) ^ 2) = 1 := hu
  simp only [tangProj3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  calc
    (∑ i : Fin 3, u i * (v i - (∑ j : Fin 3, u j * v j) * u i))
        = (∑ i : Fin 3, u i * v i) -
            (∑ j : Fin 3, u j * v j) * (∑ i : Fin 3, (u i) ^ 2) := by
          simp only [Fin.sum_univ_three]
          ring
    _ = 0 := by rw [hu1, mul_one, sub_self]

lemma tangProj3_self {u : Vec3} (hu : u ∈ unitSphere3) :
    tangProj3 u u = 0 := by
  have hu1 : (∑ i : Fin 3, u i * u i) = 1 := by
    have h : (∑ i : Fin 3, (u i) ^ 2) = 1 := hu
    simpa [sq] using h
  simp [tangProj3, hu1]

lemma tangProj3_eq_self_of_orth {u v : Vec3}
    (horth : (∑ i : Fin 3, u i * v i) = 0) :
    tangProj3 u v = v := by
  simp [tangProj3, horth]

lemma tangProj3_linear (u : Vec3) (c : ℝ) (v₁ v₂ : Vec3) :
    tangProj3 u (c • v₁ + v₂) = c • tangProj3 u v₁ + tangProj3 u v₂ := by
  ext k
  simp only [tangProj3, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

lemma contDiff_tangProj3 (v : Vec3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : Vec3 => tangProj3 u v) := by
  rw [contDiff_pi]
  intro k
  have hdot : ContDiff ℝ (⊤ : ℕ∞) (fun u : Vec3 => ∑ i : Fin 3, u i * v i) :=
    ContDiff.sum fun i _ => (coordCLM3 i).contDiff.mul contDiff_const
  exact contDiff_const.sub (hdot.mul (coordCLM3 k).contDiff)

/-- Tangent pushforward `d(p_H)_u(v - (u · v) u)` into `T_{p_H(u)} Σ_H ⊆ ℝ⁴`. -/
def tangEmbedVec4 (S : RotatingDegenerateVacuumExterior4) (u v : Vec3) : Vec4 :=
  fderiv ℝ S.horizonEmbed4 u (tangProj3 u v)

lemma contDiffOn_tangEmbedVec4 (S : RotatingDegenerateVacuumExterior4) (v : Vec3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u : Vec3 => S.tangEmbedVec4 u v) S.sphereShell3 := by
  have hdf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ S.horizonEmbed4) S.sphereShell3 :=
    S.contDiffOn_horizonEmbed4.fderiv_of_isOpen S.isOpen_sphereShell3 (by simp)
  exact hdf.clm_apply (contDiff_tangProj3 v).contDiffOn

lemma tangEmbedVec4_linear (S : RotatingDegenerateVacuumExterior4)
    (u : Vec3) (c : ℝ) (v₁ v₂ : Vec3) :
    S.tangEmbedVec4 u (c • v₁ + v₂) =
      c • S.tangEmbedVec4 u v₁ + S.tangEmbedVec4 u v₂ := by
  unfold tangEmbedVec4
  rw [tangProj3_linear, map_add, map_smul]

lemma tangEmbedVec4_eq_sum_basis (S : RotatingDegenerateVacuumExterior4)
    (u v : Vec3) :
    S.tangEmbedVec4 u v = ∑ i : Fin 3, v i • S.tangEmbedVec4 u (basisVec3 i) := by
  unfold tangEmbedVec4
  have hv : tangProj3 u v = ∑ i : Fin 3, v i • tangProj3 u (basisVec3 i) := by
    conv_lhs => rw [vec3_eq_sum_basisVec3 v]
    ext k
    simp only [tangProj3, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, basisVec3_apply]
    fin_cases k <;> simp <;> ring
  rw [hv, map_sum]
  refine Finset.sum_congr rfl fun i _ => map_smul _ _ _

lemma horizonDef4_comp_horizonEmbed4 (S : RotatingDegenerateVacuumExterior4)
    {u : Vec3} (hu : u ∈ S.sphereShell3) :
    S.horizonDef4 (S.horizonEmbed4 u) = (1 / 2 : ℝ) * (euclidNormSq3 u - 1) := by
  unfold horizonDef4 horizonEmbed4 sectionLift4
  rw [spatialProj4_spacetimePoint4, S.Ψ₃_left_inv u hu.1]

lemma dirDeriv4_horizonDef4_tangEmbedVec4 (S : RotatingDegenerateVacuumExterior4)
    {u : Vec3} (hu : u ∈ unitSphere3) (v : Vec3) :
    dirDeriv4 S.horizonDef4 (S.horizonEmbed4 u) (S.tangEmbedVec4 u v) = 0 := by
  have hsh : u ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hu
  have hp_Ω : S.horizonEmbed4 u ∈ stationaryCylinder4 S.Ω₃ :=
    S.W_col_sub (S.horizonEmbed4_maps_collar hsh)
  have hρ_diff : DifferentiableAt ℝ S.horizonDef4 (S.horizonEmbed4 u) :=
    ((S.contDiffOn_horizonDef4.contDiffAt
      ((isOpen_stationaryCylinder4 S.isOpen_Ω₃).mem_nhds hp_Ω)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hemb_diff : DifferentiableAt ℝ S.horizonEmbed4 u :=
    ((S.contDiffOn_horizonEmbed4.contDiffAt (S.isOpen_sphereShell3.mem_nhds hsh)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hcomp_fderiv : HasFDerivAt (fun w : Vec3 => S.horizonDef4 (S.horizonEmbed4 w))
      ((fderiv ℝ S.horizonDef4 (S.horizonEmbed4 u)).comp (fderiv ℝ S.horizonEmbed4 u)) u :=
    hρ_diff.hasFDerivAt.comp u hemb_diff.hasFDerivAt
  have hev : (fun w : Vec3 => S.horizonDef4 (S.horizonEmbed4 w)) =ᶠ[nhds u]
      fun w : Vec3 => (1 / 2 : ℝ) * (euclidNormSq3 w - 1) := by
    filter_upwards [S.isOpen_sphereShell3.mem_nhds hsh] with w hw
    exact S.horizonDef4_comp_horizonEmbed4 hw
  have hquad_fderiv : HasFDerivAt (fun w : Vec3 => (1 / 2 : ℝ) * (euclidNormSq3 w - 1))
      (∑ i : Fin 3, u i • coordCLM3 i) u := by
    have hsum : HasFDerivAt euclidNormSq3 (∑ i : Fin 3, (2 * u i) • coordCLM3 i) u := by
      have heq_sq : euclidNormSq3 = fun w : Vec3 => ∑ i : Fin 3, w i * w i := by
        ext w; simp [euclidNormSq3, sq]
      rw [heq_sq]
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
          HasFDerivAt (fun w : Vec3 => w i * w i) ((2 * u i) • coordCLM3 i) u := by
        intro i _
        have hp := ((coordCLM3 i).hasFDerivAt (x := u)).mul ((coordCLM3 i).hasFDerivAt (x := u))
        have hL : u i • coordCLM3 i + u i • coordCLM3 i = (2 * u i) • coordCLM3 i := by
          ext w; simp [coordCLM3]; ring
        change HasFDerivAt (fun w : Vec3 => w i * w i) _ u at hp
        rwa [coordCLM3_apply, hL] at hp
      exact HasFDerivAt.fun_sum hterm
    have h1 := (hsum.sub_const 1).const_mul (1 / 2 : ℝ)
    have hL2 : (1 / 2 : ℝ) • (∑ i : Fin 3, (2 * u i) • coordCLM3 i) =
        ∑ i : Fin 3, u i • coordCLM3 i := by
      ext w
      simp only [_root_.smul_apply, _root_.sum_apply, coordCLM3_apply, smul_eq_mul]
      simp only [Fin.sum_univ_three]
      ring
    change HasFDerivAt (fun w : Vec3 => (1 / 2 : ℝ) * (euclidNormSq3 w - 1)) _ u at h1
    rwa [hL2] at h1
  have hclm_eq := (hcomp_fderiv.congr_of_eventuallyEq hev.symm).unique hquad_fderiv
  have happ := congr_arg (fun L : Vec3 →L[ℝ] ℝ => L (tangProj3 u v)) hclm_eq
  dsimp only [ContinuousLinearMap.comp_apply] at happ
  rw [dirDeriv4, ← fderiv_apply_eq_sum_pderiv4]
  change fderiv ℝ S.horizonDef4 (S.horizonEmbed4 u) (fderiv ℝ S.horizonEmbed4 u (tangProj3 u v)) = 0
  rw [happ]
  simp only [_root_.sum_apply, _root_.smul_apply, coordCLM3_apply, smul_eq_mul]
  exact tangProj3_orth hu v

lemma orientedGen4_orth_tangEmbedVec4 (S : RotatingDegenerateVacuumExterior4)
    {u : Vec3} (hu : u ∈ unitSphere3) (v : Vec3) :
    bilinForm4 (S.g (S.horizonEmbed4 u))
      (S.orientedGen4 (S.horizonEmbed4 u)) (S.tangEmbedVec4 u v) = 0 := by
  let p := S.horizonEmbed4 u
  have hp_H : p ∈ stationaryCylinder4 S.horizonSection3 := S.horizonEmbed4_maps_horizon hu
  have hp_Ω : p ∈ stationaryCylinder4 S.Ω₃ := S.horizonSection3_sub_Ω₃ hp_H
  have hlow := S.orientedGen4_lower_on_horizon hp_H
  have hgs : ∀ a b : Fin 4, S.g p a b = S.g p b a := fun a b => by
    have := congr_fun (congr_fun (S.vacuum.lorentzian p hp_Ω).symm b) a
    simpa [Matrix.transpose_apply] using this
  calc
    bilinForm4 (S.g p) (S.orientedGen4 p) (S.tangEmbedVec4 u v)
        = ∑ μ : Fin 4, S.tangEmbedVec4 u v μ * covectorLower4 S.g S.orientedGen4 p μ := by
          unfold bilinForm4 covectorLower4
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [hgs ν μ]; ring
    _ = (S.ε_K * S.genScale4 p) * dirDeriv4 S.horizonDef4 p (S.tangEmbedVec4 u v) := by
          rw [hlow]
          unfold dirDeriv4
          simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => by ring
    _ = 0 := by
          rw [S.dirDeriv4_horizonDef4_tangEmbedVec4 hu v, mul_zero]

/-- Ambient `3 × 3` Riemannian extension `(u ⊗ u) ⊕ (p_H|_T)^* g` of the induced horizon-section
metric on `S.sphereShell3`. -/
def sphereMetric3 (S : RotatingDegenerateVacuumExterior4) (u : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    u i * u j +
      bilinForm4 (S.g (S.horizonEmbed4 u))
        (S.tangEmbedVec4 u (basisVec3 i)) (S.tangEmbedVec4 u (basisVec3 j))

lemma contDiffOn_sphereMetric3 (S : RotatingDegenerateVacuumExterior4) (i j : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u : Vec3 => S.sphereMetric3 u i j) S.sphereShell3 := by
  dsimp only [sphereMetric3, Matrix.of_apply]
  refine ((coordCLM3 i).contDiff.contDiffOn.mul (coordCLM3 j).contDiff.contDiffOn).add ?_
  unfold bilinForm4
  refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
  have he₁ : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : Vec3 => S.tangEmbedVec4 u (basisVec3 i) μ)
      S.sphereShell3 :=
    (coordCLM4 μ).contDiff.comp_contDiffOn (S.contDiffOn_tangEmbedVec4 (basisVec3 i))
  have he₂ : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : Vec3 => S.tangEmbedVec4 u (basisVec3 j) ν)
      S.sphereShell3 :=
    (coordCLM4 ν).contDiff.comp_contDiffOn (S.contDiffOn_tangEmbedVec4 (basisVec3 j))
  have hg_μν : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : Vec3 => S.g (S.horizonEmbed4 u) μ ν)
      S.sphereShell3 :=
    (S.vacuum.smooth μ ν).comp S.contDiffOn_horizonEmbed4
      (fun u hu => S.W_col_sub (S.horizonEmbed4_maps_collar hu))
  exact (he₁.mul hg_μν).mul he₂

lemma sphereMetric3_symm (S : RotatingDegenerateVacuumExterior4)
    {u : Vec3} (hu : u ∈ S.sphereShell3) :
    (S.sphereMetric3 u).IsSymm := by
  ext i j
  dsimp only [Matrix.transpose_apply, sphereMetric3, Matrix.of_apply]
  have hp_Ω : S.horizonEmbed4 u ∈ stationaryCylinder4 S.Ω₃ :=
    S.W_col_sub (S.horizonEmbed4_maps_collar hu)
  rw [mul_comm (u j) (u i),
      bilinForm4_symm (S.vacuum.lorentzian _ hp_Ω).symm]

lemma bilinForm3_sphereMetric3 (S : RotatingDegenerateVacuumExterior4)
    (u v w : Vec3) :
    bilinForm3 (S.sphereMetric3 u) v w =
      (∑ i : Fin 3, u i * v i) * (∑ j : Fin 3, u j * w j) +
        bilinForm4 (S.g (S.horizonEmbed4 u))
          (S.tangEmbedVec4 u v) (S.tangEmbedVec4 u w) := by
  have hbil : bilinForm4 (S.g (S.horizonEmbed4 u))
      (S.tangEmbedVec4 u v) (S.tangEmbedVec4 u w) =
        ∑ i : Fin 3, ∑ j : Fin 3, v i *
          bilinForm4 (S.g (S.horizonEmbed4 u))
            (S.tangEmbedVec4 u (basisVec3 i)) (S.tangEmbedVec4 u (basisVec3 j)) * w j := by
    rw [S.tangEmbedVec4_eq_sum_basis u v, S.tangEmbedVec4_eq_sum_basis u w]
    unfold bilinForm4
    simp only [Fin.sum_univ_three, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hbil]
  unfold bilinForm3 sphereMetric3
  simp only [Matrix.of_apply, Fin.sum_univ_three]
  ring

lemma sphereMetric3_posDef (S : RotatingDegenerateVacuumExterior4)
    {u : Vec3} (hu : u ∈ unitSphere3) {v : Vec3} (hv : v ≠ 0) :
    0 < quadForm3 (S.sphereMetric3 u) v := by
  have hsh : u ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hu
  let p := S.horizonEmbed4 u
  have hp_H : p ∈ stationaryCylinder4 S.horizonSection3 := S.horizonEmbed4_maps_horizon hu
  have hp_Ω : p ∈ stationaryCylinder4 S.Ω₃ := S.horizonSection3_sub_Ω₃ hp_H
  have hquad : quadForm3 (S.sphereMetric3 u) v =
      (∑ i : Fin 3, u i * v i) ^ 2 + quadForm4 (S.g p) (S.tangEmbedVec4 u v) := by
    unfold quadForm3 quadForm4
    rw [S.bilinForm3_sphereMetric3 u v v, sq]
  rw [hquad]
  have hlorentz := lorentzian_null_orth_nonneg_iff_collinear
    (S.vacuum.lorentzian p hp_Ω)
    (S.orientedGen4_ne_zero_on_horizon hp_H)
    (S.orientedGen4_null_on_horizon hp_H)
    (S.orientedGen4_orth_tangEmbedVec4 hu v)
  have h1_nonneg : 0 ≤ (∑ i : Fin 3, u i * v i) ^ 2 := sq_nonneg _
  have h2_nonneg : 0 ≤ quadForm4 (S.g p) (S.tangEmbedVec4 u v) := hlorentz.1
  by_contra hnot_pos
  push Not at hnot_pos
  have hdot_zero : (∑ i : Fin 3, u i * v i) = 0 := by
    have hsq0 : (∑ i : Fin 3, u i * v i) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq0
  have hq_zero : quadForm4 (S.g p) (S.tangEmbedVec4 u v) = 0 := by linarith
  obtain ⟨c, hc_col⟩ := hlorentz.2.mp hq_zero
  -- Since `u · v = 0`, `tangProj3 u v = v`, so `fderiv horizonEmbed4 u v = c • orientedGen4 p`
  have htp_v : tangProj3 u v = v := tangProj3_eq_self_of_orth hdot_zero
  have hemb_v : fderiv ℝ S.horizonEmbed4 u v = c • S.orientedGen4 p := by
    simpa [tangEmbedVec4, htp_v] using hc_col
  -- Compare spatial projections (`spatialProj4 ∘ horizonEmbed4 = Ψ₃`)
  have hΨ_fderiv : ∀ w : Vec3,
      spatialProj4 (fderiv ℝ S.horizonEmbed4 u w) = fderiv ℝ S.Ψ₃ u w := by
    intro w
    have hemb_diff : DifferentiableAt ℝ S.horizonEmbed4 u :=
      ((S.contDiffOn_horizonEmbed4.contDiffAt (S.isOpen_sphereShell3.mem_nhds hsh)).of_le
        (by simp)).differentiableAt one_ne_zero
    let spCLM : Vec4 →L[ℝ] Vec3 :=
      ContinuousLinearMap.pi fun i : Fin 3 => coordCLM4 i.succ
    have hsp_eq : (spCLM : Vec4 → Vec3) = spatialProj4 := rfl
    have hcomp : HasFDerivAt (fun z : Vec3 => spCLM (S.horizonEmbed4 z))
        (spCLM.comp (fderiv ℝ S.horizonEmbed4 u)) u :=
      spCLM.hasFDerivAt.comp u hemb_diff.hasFDerivAt
    have hfn : (fun z : Vec3 => spCLM (S.horizonEmbed4 z)) = S.Ψ₃ := by
      ext z i
      exact congr_fun (S.spatialProj4_horizonEmbed4 z) i
    rw [hfn] at hcomp
    rw [hcomp.fderiv]
    rfl
  have hΨ_inv_fderiv : ∀ w : Vec3,
      fderiv ℝ S.Ψ₃_inv (S.Ψ₃ u) (fderiv ℝ S.Ψ₃ u w) = w := by
    intro w
    have hu_ext : u ∈ exteriorBall3 S.r_in := hsh.1
    have hΨ_d : DifferentiableAt ℝ S.Ψ₃ u :=
      ((S.contDiffOn_Ψ₃.contDiffAt ((isOpen_exteriorBall3 S.r_in).mem_nhds hu_ext)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hΨi_d : DifferentiableAt ℝ S.Ψ₃_inv (S.Ψ₃ u) :=
      ((S.contDiffOn_Ψ₃_inv.contDiffAt (S.isOpen_Ω₃.mem_nhds (S.W_col_sub hsh.2))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hc1 := hΨi_d.hasFDerivAt.comp u hΨ_d.hasFDerivAt
    have hev : (fun z : Vec3 => S.Ψ₃_inv (S.Ψ₃ z)) =ᶠ[nhds u] id := by
      filter_upwards [(isOpen_exteriorBall3 S.r_in).mem_nhds hu_ext] with z hz
      exact S.Ψ₃_left_inv z hz
    have hc2 := (hc1.congr_of_eventuallyEq hev.symm).fderiv
    simpa using congr_arg (fun L : Vec3 →L[ℝ] Vec3 => L w) hc2.symm
  have hsp_gen : spatialProj4 (c • S.orientedGen4 p) =
      (-c * S.ε_K * S.Ω_rot) • fderiv ℝ S.Ψ₃ u (S.sphereGen3 u) := by
    have hZ_eq := S.Z_col_horizonEmbed4 hsh
    have hZ_sp : spatialProj4 (S.Z_col p) = fderiv ℝ S.Ψ₃ u (S.sphereGen3 u) := by
      change spatialProj4 (S.Z_col (S.horizonEmbed4 u)) = _
      rw [hZ_eq, hΨ_fderiv]
    ext i
    have h1 : spatialProj4 (c • S.orientedGen4 p) i =
        (-c * S.ε_K * S.Ω_rot) * spatialProj4 (S.Z_col p) i := by
      simp only [spatialProj4, orientedGen4, rawGen4, stationaryVec4, basisVec4,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Fin.succ_ne_zero, ↓reduceIte]
      ring
    rw [h1, hZ_sp]
    simp [smul_eq_mul]
  have hΨ_vw : fderiv ℝ S.Ψ₃ u v =
      fderiv ℝ S.Ψ₃ u ((-c * S.ε_K * S.Ω_rot) • S.sphereGen3 u) := by
    rw [← hΨ_fderiv v, hemb_v, hsp_gen, map_smul]
  have hv_eq_Z : v = (-c * S.ε_K * S.Ω_rot) • S.sphereGen3 u := by
    have := congr_arg (fderiv ℝ S.Ψ₃_inv (S.Ψ₃ u)) hΨ_vw
    rwa [hΨ_inv_fderiv v, hΨ_inv_fderiv _] at this
  have hemb_Z : fderiv ℝ S.horizonEmbed4 u v = (-c * S.ε_K * S.Ω_rot) • S.Z_col p := by
    rw [hv_eq_Z, map_smul, ← S.Z_col_horizonEmbed4 hsh]
  have hc_zero : c = 0 := by
    have heq_vec : c • S.orientedGen4 p = (-c * S.ε_K * S.Ω_rot) • S.Z_col p :=
      hemb_v.symm.trans hemb_Z
    have h0 := congr_fun heq_vec 0
    simp only [orientedGen4, rawGen4, stationaryVec4, basisVec4, ↓reduceIte,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h0
    have hε : c * S.ε_K = 0 := by linarith
    exact (mul_eq_zero.mp hε).resolve_right S.ε_K_ne_zero
  rw [hc_zero, neg_zero, zero_mul, zero_mul, zero_smul] at hv_eq_Z
  exact hv hv_eq_Z

lemma sphereMetric3_det_pos (S : RotatingDegenerateVacuumExterior4)
    {u : Vec3} (hu : u ∈ unitSphere3) :
    0 < (S.sphereMetric3 u).det :=
  det_pos_of_posDef_symm3
    (S.sphereMetric3_symm (S.unitSphere3_sub_sphereShell3 hu))
    (fun _ hv => S.sphereMetric3_posDef hu hv)

/-! ### 3. Global algebraic `C^∞` `S¹`-equivariant outward null normal `outwardNull4` -/

lemma contDiffOn_matrix_det3 {M : Vec3 → Matrix (Fin 3) (Fin 3) ℝ} {U : Set Vec3}
    (hM : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => M u i j) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u => (M u).det) U := by
  have heq : (fun u => (M u).det) =
      fun u => ∑ σ : Equiv.Perm (Fin 3),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (M u (σ 0) 0 * M u (σ 1) 1 * M u (σ 2) 2) := by
    ext u
    simp [Matrix.det_apply, Fin.prod_univ_three, Units.smul_def, zsmul_eq_mul, mul_assoc]
  rw [heq]
  refine ContDiffOn.sum fun σ _ => ?_
  exact contDiffOn_const.mul (((hM (σ 0) 0).mul (hM (σ 1) 1)).mul (hM (σ 2) 2))

lemma contDiffOn_matrix_inv_entry3 {M : Vec3 → Matrix (Fin 3) (Fin 3) ℝ} {U : Set Vec3}
    (hM : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => M u i j) U)
    (hdet : ∀ u ∈ U, (M u).det ≠ 0) (i j : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u => (M u)⁻¹ i j) U := by
  have heq : (fun u => (M u)⁻¹ i j) =
      fun u => ((M u).updateRow j (Pi.single i 1)).det / (M u).det := by
    ext u
    simp [Matrix.inv_def, Matrix.adjugate_apply, div_eq_inv_mul]
  rw [heq]
  have hdet1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => (M u).det) U :=
    contDiffOn_matrix_det3 hM
  have hdet2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => ((M u).updateRow j (Pi.single i 1)).det) U := by
    refine contDiffOn_matrix_det3 fun a b => ?_
    by_cases ha : a = j
    · subst ha
      simp only [Matrix.updateRow_self]
      exact contDiffOn_const
    · simp only [Matrix.updateRow_ne ha]
      exact hM a b
  exact hdet2.div hdet1 hdet

/-- Explicit normalized great-circle arc on `unitSphere3` through `u` with velocity `z` (`u · z = 0`). -/
def unitSphere3Curve (u z : Vec3) (t : ℝ) : Vec3 :=
  (Real.sqrt (1 + t ^ 2 * euclidNormSq3 z))⁻¹ • (u + t • z)

lemma unitSphere3Curve_mem {u z : Vec3} (hu : u ∈ unitSphere3)
    (horth : (∑ i : Fin 3, u i * z i) = 0) (t : ℝ) :
    unitSphere3Curve u z t ∈ unitSphere3 := by
  have hu1 : euclidNormSq3 u = 1 := hu
  have hz_nn : 0 ≤ euclidNormSq3 z :=
    Finset.sum_nonneg fun i _ => sq_nonneg (z i)
  have hr_pos : 0 < 1 + t ^ 2 * euclidNormSq3 z := by
    have : 0 ≤ t ^ 2 * euclidNormSq3 z := mul_nonneg (sq_nonneg t) hz_nn
    linarith
  have hnorm_lin : euclidNormSq3 (u + t • z) = 1 + t ^ 2 * euclidNormSq3 z := by
    have hcalc : euclidNormSq3 (u + t • z) =
        euclidNormSq3 u + 2 * t * (∑ i : Fin 3, u i * z i) + t ^ 2 * euclidNormSq3 z := by
      simp only [euclidNormSq3, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hcalc, hu1, horth]
    ring
  change euclidNormSq3 (unitSphere3Curve u z t) = 1
  unfold unitSphere3Curve
  rw [euclidNormSq3_smul, hnorm_lin, inv_pow, Real.sq_sqrt (le_of_lt hr_pos),
      inv_mul_cancel₀ (ne_of_gt hr_pos)]

lemma unitSphere3Curve_zero (u z : Vec3) :
    unitSphere3Curve u z 0 = u := by
  simp [unitSphere3Curve]

lemma hasDerivAt_vec3_of_coords {γ : ℝ → Vec3} {v : Vec3} {t₀ : ℝ}
    (h : ∀ i : Fin 3, HasDerivAt (fun t => γ t i) (v i) t₀) :
    HasDerivAt γ v t₀ := by
  have hγ : γ = fun t => ∑ i : Fin 3, (γ t i) • basisVec3 i := by
    ext t j
    simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, basisVec3, smul_eq_mul]
    fin_cases j <;> simp
  have hv : v = ∑ i : Fin 3, (v i) • basisVec3 i := by
    ext j
    simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, basisVec3, smul_eq_mul]
    fin_cases j <;> simp
  rw [hγ, hv]
  exact HasDerivAt.fun_sum fun i _ => (h i).smul_const (basisVec3 i)

lemma hasDerivAt_vec4_of_coords {γ : ℝ → Vec4} {v : Vec4} {t₀ : ℝ}
    (h : ∀ μ : Fin 4, HasDerivAt (fun t => γ t μ) (v μ) t₀) :
    HasDerivAt γ v t₀ := by
  have hγ : γ = fun t => ∑ μ : Fin 4, (γ t μ) • basisVec4 μ := by
    ext t ν
    simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, basisVec4, smul_eq_mul]
    fin_cases ν <;> simp
  have hv : v = ∑ μ : Fin 4, (v μ) • basisVec4 μ := by
    ext ν
    simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, basisVec4, smul_eq_mul]
    fin_cases ν <;> simp
  rw [hγ, hv]
  exact HasDerivAt.fun_sum fun μ _ => (h μ).smul_const (basisVec4 μ)

lemma hasDerivAt_unitSphere3Curve (u z : Vec3) :
    HasDerivAt (unitSphere3Curve u z) z 0 := by
  apply hasDerivAt_vec3_of_coords
  intro i
  have ht2 : HasDerivAt (fun t : ℝ => t * t) 0 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id (0 : ℝ))
  have h_inner : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * euclidNormSq3 z) 0 0 := by
    have hsq : (fun t : ℝ => 1 + t ^ 2 * euclidNormSq3 z) =
        fun t : ℝ => 1 + (t * t) * euclidNormSq3 z := by
      ext t; ring
    rw [hsq]
    simpa using (ht2.mul_const (euclidNormSq3 z)).const_add 1
  have h_sqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 + t ^ 2 * euclidNormSq3 z)) 0 0 := by
    simpa using h_inner.sqrt (by norm_num)
  have h_inv : HasDerivAt (fun t : ℝ => (Real.sqrt (1 + t ^ 2 * euclidNormSq3 z))⁻¹) 0 0 := by
    have hne : Real.sqrt (1 + (0 : ℝ) ^ 2 * euclidNormSq3 z) ≠ 0 := by norm_num
    simpa using h_sqrt.fun_inv hne
  have h_lin : HasDerivAt (fun t : ℝ => u i + t * z i) (z i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (z i)).const_add (u i)
  have h_prod := h_inv.fun_mul h_lin
  have hval : 0 * (u i + (0 : ℝ) * z i) +
      (Real.sqrt (1 + (0 : ℝ) ^ 2 * euclidNormSq3 z))⁻¹ * z i = z i := by
    simp
  rw [hval] at h_prod
  exact h_prod

lemma dirDeriv4_horizonDef4_fderiv_horizonEmbed4 (S : RotatingDegenerateVacuumExterior4)
    {u : Vec3} (hsh : u ∈ S.sphereShell3) (w : Vec3) :
    dirDeriv4 S.horizonDef4 (S.horizonEmbed4 u) (fderiv ℝ S.horizonEmbed4 u w) =
      ∑ i : Fin 3, u i * w i := by
  have hp_Ω : S.horizonEmbed4 u ∈ stationaryCylinder4 S.Ω₃ :=
    S.W_col_sub (S.horizonEmbed4_maps_collar hsh)
  have hρ_diff : DifferentiableAt ℝ S.horizonDef4 (S.horizonEmbed4 u) :=
    ((S.contDiffOn_horizonDef4.contDiffAt
      ((isOpen_stationaryCylinder4 S.isOpen_Ω₃).mem_nhds hp_Ω)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hemb_diff : DifferentiableAt ℝ S.horizonEmbed4 u :=
    ((S.contDiffOn_horizonEmbed4.contDiffAt (S.isOpen_sphereShell3.mem_nhds hsh)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hcomp_fderiv : HasFDerivAt (fun z : Vec3 => S.horizonDef4 (S.horizonEmbed4 z))
      ((fderiv ℝ S.horizonDef4 (S.horizonEmbed4 u)).comp (fderiv ℝ S.horizonEmbed4 u)) u :=
    hρ_diff.hasFDerivAt.comp u hemb_diff.hasFDerivAt
  have hev : (fun z : Vec3 => S.horizonDef4 (S.horizonEmbed4 z)) =ᶠ[nhds u]
      fun z : Vec3 => (1 / 2 : ℝ) * (euclidNormSq3 z - 1) := by
    filter_upwards [S.isOpen_sphereShell3.mem_nhds hsh] with z hz
    exact S.horizonDef4_comp_horizonEmbed4 hz
  have hquad_fderiv : HasFDerivAt (fun z : Vec3 => (1 / 2 : ℝ) * (euclidNormSq3 z - 1))
      (∑ i : Fin 3, u i • coordCLM3 i) u := by
    have hsum : HasFDerivAt euclidNormSq3 (∑ i : Fin 3, (2 * u i) • coordCLM3 i) u := by
      have heq_sq : euclidNormSq3 = fun z : Vec3 => ∑ i : Fin 3, z i * z i := by
        ext z; simp [euclidNormSq3, sq]
      rw [heq_sq]
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
          HasFDerivAt (fun z : Vec3 => z i * z i) ((2 * u i) • coordCLM3 i) u := by
        intro i _
        have hp := ((coordCLM3 i).hasFDerivAt (x := u)).mul ((coordCLM3 i).hasFDerivAt (x := u))
        have hL : u i • coordCLM3 i + u i • coordCLM3 i = (2 * u i) • coordCLM3 i := by
          ext z; simp [coordCLM3]; ring
        change HasFDerivAt (fun z : Vec3 => z i * z i) _ u at hp
        rwa [coordCLM3_apply, hL] at hp
      exact HasFDerivAt.fun_sum hterm
    have h1 := (hsum.sub_const 1).const_mul (1 / 2 : ℝ)
    have hL2 : (1 / 2 : ℝ) • (∑ i : Fin 3, (2 * u i) • coordCLM3 i) =
        ∑ i : Fin 3, u i • coordCLM3 i := by
      ext z
      simp only [_root_.smul_apply, _root_.sum_apply, coordCLM3_apply, smul_eq_mul]
      simp only [Fin.sum_univ_three]
      ring
    change HasFDerivAt (fun z : Vec3 => (1 / 2 : ℝ) * (euclidNormSq3 z - 1)) _ u at h1
    rwa [hL2] at h1
  have hclm_eq := (hcomp_fderiv.congr_of_eventuallyEq hev.symm).unique hquad_fderiv
  have happ := congr_arg (fun L : Vec3 →L[ℝ] ℝ => L w) hclm_eq
  dsimp only [ContinuousLinearMap.comp_apply] at happ
  rw [dirDeriv4, ← fderiv_apply_eq_sum_pderiv4]
  change fderiv ℝ S.horizonDef4 (S.horizonEmbed4 u) (fderiv ℝ S.horizonEmbed4 u w) = _
  rw [happ]
  simp only [_root_.sum_apply, _root_.smul_apply, coordCLM3_apply, smul_eq_mul]

/-- Open neighborhood of `unitSphere3` inside `S.sphereShell3` on which `S.genScale4 ∘ S.horizonEmbed4`
and `S.sphereMetric3` are nondegenerate. -/
def outwardShell3 (S : RotatingDegenerateVacuumExterior4) : Set Vec3 :=
  {u ∈ S.sphereShell3 |
    (∑ μ : Fin 4, (pderiv4 μ S.horizonDef4 (S.horizonEmbed4 u)) ^ 2) ≠ 0 ∧
    S.genScale4 (S.horizonEmbed4 u) ≠ 0 ∧
    (S.sphereMetric3 u).det ≠ 0}

lemma outwardShell3_sub_sphereShell3 (S : RotatingDegenerateVacuumExterior4) :
    S.outwardShell3 ⊆ S.sphereShell3 :=
  fun _ hu => hu.1

lemma unitSphere3_sub_outwardShell3 (S : RotatingDegenerateVacuumExterior4) :
    unitSphere3 ⊆ S.outwardShell3 := by
  intro u hu
  have hp_H : S.horizonEmbed4 u ∈ stationaryCylinder4 S.horizonSection3 :=
    S.horizonEmbed4_maps_horizon hu
  refine ⟨S.unitSphere3_sub_sphereShell3 hu, ?_,
    S.genScale4_ne_zero_on_horizon hp_H,
    ne_of_gt (S.sphereMetric3_det_pos hu)⟩
  obtain ⟨μ₀, hμ₀⟩ := S.horizonDef4_grad_ne_zero hp_H
  exact ne_of_gt (lt_of_lt_of_le (sq_pos_of_ne_zero hμ₀)
    (Finset.single_le_sum
      (f := fun μ : Fin 4 => (pderiv4 μ S.horizonDef4 (S.horizonEmbed4 u)) ^ 2)
      (fun μ _ => sq_nonneg _) (Finset.mem_univ μ₀)))

lemma isOpen_outwardShell3 (S : RotatingDegenerateVacuumExterior4) :
    IsOpen S.outwardShell3 := by
  let gradSq : Vec3 → ℝ :=
    fun u => ∑ μ : Fin 4, (pderiv4 μ S.horizonDef4 (S.horizonEmbed4 u)) ^ 2
  have hgrad_cd : ContDiffOn ℝ (⊤ : ℕ∞) gradSq S.sphereShell3 := by
    refine ContDiffOn.sum fun μ _ => ?_
    have hp : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => pderiv4 μ S.horizonDef4 (S.horizonEmbed4 u))
        S.sphereShell3 :=
      (contDiffOn_pderiv4_top μ (isOpen_stationaryCylinder4 S.isOpen_Ω₃)
        S.contDiffOn_horizonDef4).comp S.contDiffOn_horizonEmbed4
        (fun u hu => S.W_col_sub (S.horizonEmbed4_maps_collar hu))
    exact hp.pow 2
  have hdet_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => (S.sphereMetric3 u).det) S.sphereShell3 :=
    contDiffOn_matrix_det3 S.contDiffOn_sphereMetric3
  let U₁ : Set Vec3 := {u ∈ S.sphereShell3 | gradSq u ≠ 0}
  have hU₁_open : IsOpen U₁ := by
    rw [isOpen_iff_mem_nhds]
    intro u ⟨hsh, hne⟩
    have hca : ContinuousAt gradSq u :=
      hgrad_cd.continuousOn.continuousAt (S.isOpen_sphereShell3.mem_nhds hsh)
    filter_upwards [S.isOpen_sphereShell3.mem_nhds hsh,
      hca.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hne)] with w hw1 hw2
    exact ⟨hw1, hw2⟩
  rw [isOpen_iff_mem_nhds]
  intro u ⟨hsh, hne1, hne2, hne3⟩
  have hu₁ : u ∈ U₁ := ⟨hsh, hne1⟩
  have hgen_ca : ContinuousAt (fun w => S.genScale4 (S.horizonEmbed4 w)) u :=
    S.contDiffOn_genScale4_shell.continuousOn.continuousAt (hU₁_open.mem_nhds hu₁)
  have hdet_ca : ContinuousAt (fun w => (S.sphereMetric3 w).det) u :=
    hdet_cd.continuousOn.continuousAt (S.isOpen_sphereShell3.mem_nhds hsh)
  filter_upwards [hU₁_open.mem_nhds hu₁,
    hgen_ca.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hne2),
    hdet_ca.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hne3)] with w hw1 hw2 hw3
  exact ⟨hw1.1, hw1.2, hw2, hw3⟩

/-- Raw outward vector `(ε_K λ(p_H(u)))⁻¹ d(p_H)_u(u)` normalized so `g(K̃, rawRadialVec4) = 1` on `S²`. -/
def rawRadialVec4 (S : RotatingDegenerateVacuumExterior4) (u : Vec3) : Vec4 :=
  (S.ε_K * S.genScale4 (S.horizonEmbed4 u))⁻¹ • fderiv ℝ S.horizonEmbed4 u u

/-- Right-hand side `i ↦ g(rawRadialVec4 u, tangEmbedVec4 u e_i)` for orthogonalizing against `T Σ_H`. -/
def radialTangRHS3 (S : RotatingDegenerateVacuumExterior4) (u : Vec3) : Vec3 :=
  fun i => bilinForm4 (S.g (S.horizonEmbed4 u))
    (S.rawRadialVec4 u) (S.tangEmbedVec4 u (basisVec3 i))

/-- Unique `S.sphereMetric3`-inverse coefficient vector orthogonalizing `rawRadialVec4` against `T Σ_H`. -/
def radialTangCoeff3 (S : RotatingDegenerateVacuumExterior4) (u : Vec3) : Vec3 :=
  (S.sphereMetric3 u)⁻¹.mulVec (S.radialTangRHS3 u)

/-- Auxiliary normal vector `N₂(u) = rawRadialVec4 u - tangEmbedVec4 u (radialTangCoeff3 u)`
orthogonal to `T_{p_H(u)} Σ_H` with `g(K̃, N₂) = 1`. -/
def orthRadialVec4 (S : RotatingDegenerateVacuumExterior4) (u : Vec3) : Vec4 :=
  S.rawRadialVec4 u - S.tangEmbedVec4 u (S.radialTangCoeff3 u)

/-- Global algebraic `C^∞` outward transverse null vector field `L : ℝ³ → ℝ⁴` along `Σ_H = p_H(S²)`,
satisfying `g(L, L) = 0`, `g(K̃, L) = 1`, `L ⊥_g T Σ_H`, and `dρ₄(L) > 0` across all of `S²`. -/
def outwardNull4 (S : RotatingDegenerateVacuumExterior4) (u : Vec3) : Vec4 :=
  let p := S.horizonEmbed4 u
  let N₂ := S.orthRadialVec4 u
  N₂ - ((1 / 2 : ℝ) * quadForm4 (S.g p) N₂) • S.orientedGen4 p

lemma contDiffOn_outwardNull4 (S : RotatingDegenerateVacuumExterior4) :
    ContDiffOn ℝ (⊤ : ℕ∞) S.outwardNull4 S.outwardShell3 := by
  let U := S.outwardShell3
  have hU_sh : U ⊆ S.sphereShell3 := S.outwardShell3_sub_sphereShell3
  have hemb : ContDiffOn ℝ (⊤ : ℕ∞) S.horizonEmbed4 U := S.contDiffOn_horizonEmbed4.mono hU_sh
  have hm_col : MapsTo S.horizonEmbed4 U (stationaryCylinder4 S.W_col) :=
    fun u hu => S.horizonEmbed4_maps_collar hu.1
  have hm_Ω : MapsTo S.horizonEmbed4 U (stationaryCylinder4 S.Ω₃) :=
    fun u hu => S.W_col_sub (hm_col hu)
  have hdf_emb : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ S.horizonEmbed4) U :=
    (S.contDiffOn_horizonEmbed4.fderiv_of_isOpen S.isOpen_sphereShell3 (by simp)).mono hU_sh
  have hgen_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : Vec3 => S.ε_K * S.genScale4 (S.horizonEmbed4 u)) U :=
    contDiffOn_const.mul (S.contDiffOn_genScale4_shell.mono fun u hu => ⟨hu.1, hu.2.1⟩)
  have hgen_ne : ∀ u ∈ U, S.ε_K * S.genScale4 (S.horizonEmbed4 u) ≠ 0 :=
    fun u hu => mul_ne_zero S.ε_K_ne_zero hu.2.2.1
  have hraw : ContDiffOn ℝ (⊤ : ℕ∞) S.rawRadialVec4 U := by
    have hinv : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun u : Vec3 => (S.ε_K * S.genScale4 (S.horizonEmbed4 u))⁻¹) U := by
      have heq : (fun u : Vec3 => (S.ε_K * S.genScale4 (S.horizonEmbed4 u))⁻¹) =
          fun u : Vec3 => 1 / (S.ε_K * S.genScale4 (S.horizonEmbed4 u)) := by
        ext u; exact (one_div _).symm
      rw [heq]
      exact contDiffOn_const.div hgen_cd hgen_ne
    exact hinv.smul (hdf_emb.clm_apply contDiffOn_id)
  have hg_cd : ∀ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun u : Vec3 => S.g (S.horizonEmbed4 u) μ ν) U :=
    fun μ ν => (S.vacuum.smooth μ ν).comp hemb hm_Ω
  have htang_basis : ∀ i : Fin 3,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun u : Vec3 => S.tangEmbedVec4 u (basisVec3 i)) U :=
    fun i => (S.contDiffOn_tangEmbedVec4 (basisVec3 i)).mono hU_sh
  have hrhs : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun u : Vec3 => S.radialTangRHS3 u i) U := by
    intro i
    unfold radialTangRHS3 bilinForm4
    refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
    have h1 := (coordCLM4 μ).contDiff.comp_contDiffOn hraw
    have h2 := (coordCLM4 ν).contDiff.comp_contDiffOn (htang_basis i)
    exact (h1.mul (hg_cd μ ν)).mul h2
  have hinv_m : ∀ i j : Fin 3,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun u : Vec3 => (S.sphereMetric3 u)⁻¹ i j) U :=
    contDiffOn_matrix_inv_entry3
      (fun a b => (S.contDiffOn_sphereMetric3 a b).mono hU_sh)
      (fun u hu => hu.2.2.2)
  have hcoeff : ∀ i : Fin 3,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun u : Vec3 => S.radialTangCoeff3 u i) U := by
    intro i
    have heq : (fun u : Vec3 => S.radialTangCoeff3 u i) =
        fun u : Vec3 => ∑ j : Fin 3, (S.sphereMetric3 u)⁻¹ i j * S.radialTangRHS3 u j := by
      ext u; simp [radialTangCoeff3, Matrix.mulVec, dotProduct]
    rw [heq]
    exact ContDiffOn.sum fun j _ => (hinv_m i j).mul (hrhs j)
  have htang_c : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : Vec3 => S.tangEmbedVec4 u (S.radialTangCoeff3 u)) U := by
    have heq : (fun u : Vec3 => S.tangEmbedVec4 u (S.radialTangCoeff3 u)) =
        fun u : Vec3 => ∑ i : Fin 3, S.radialTangCoeff3 u i • S.tangEmbedVec4 u (basisVec3 i) := by
      ext u μ
      rw [S.tangEmbedVec4_eq_sum_basis]
    rw [heq]
    exact ContDiffOn.sum fun i _ => (hcoeff i).smul (htang_basis i)
  have horth_cd : ContDiffOn ℝ (⊤ : ℕ∞) S.orthRadialVec4 U := hraw.sub htang_c
  have horient_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : Vec3 => S.orientedGen4 (S.horizonEmbed4 u)) U := by
    rw [contDiffOn_pi]
    intro μ
    unfold orientedGen4 rawGen4
    have hZ_μ : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : Vec3 => S.Z_col (S.horizonEmbed4 u) μ) U :=
      (S.periodic_collar_flow.killing.smooth μ).comp hemb hm_col
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    exact contDiffOn_const.mul (contDiffOn_const.sub (contDiffOn_const.mul hZ_μ))
  have hquad_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : Vec3 => (1 / 2 : ℝ) * quadForm4 (S.g (S.horizonEmbed4 u)) (S.orthRadialVec4 u)) U := by
    refine contDiffOn_const.mul ?_
    unfold quadForm4 bilinForm4
    refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
    have h1 := (coordCLM4 μ).contDiff.comp_contDiffOn horth_cd
    have h2 := (coordCLM4 ν).contDiff.comp_contDiffOn horth_cd
    exact (h1.mul (hg_cd μ ν)).mul h2
  exact horth_cd.sub (hquad_cd.smul horient_cd)

lemma bilinForm4_orientedGen4_eq_dirDeriv4 (S : RotatingDegenerateVacuumExterior4)
    {x : Vec4} (hx : x ∈ stationaryCylinder4 S.horizonSection3) (v : Vec4) :
    bilinForm4 (S.g x) (S.orientedGen4 x) v =
      (S.ε_K * S.genScale4 x) * dirDeriv4 S.horizonDef4 x v := by
  have hx_Ω : x ∈ stationaryCylinder4 S.Ω₃ := S.horizonSection3_sub_Ω₃ hx
  have hlow := S.orientedGen4_lower_on_horizon hx
  have hgs : ∀ a b : Fin 4, S.g x a b = S.g x b a := fun a b => by
    have := congr_fun (congr_fun (S.vacuum.lorentzian x hx_Ω).symm b) a
    simpa [Matrix.transpose_apply] using this
  calc
    bilinForm4 (S.g x) (S.orientedGen4 x) v
        = ∑ μ : Fin 4, v μ * covectorLower4 S.g S.orientedGen4 x μ := by
          unfold bilinForm4 covectorLower4
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [hgs ν μ]; ring
    _ = (S.ε_K * S.genScale4 x) * dirDeriv4 S.horizonDef4 x v := by
          rw [hlow]
          unfold dirDeriv4
          simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => by ring

lemma bilinForm4_orientedGen4_rawRadialVec4 (S : RotatingDegenerateVacuumExterior4)
    {u : Vec3} (hu : u ∈ unitSphere3) :
    bilinForm4 (S.g (S.horizonEmbed4 u))
      (S.orientedGen4 (S.horizonEmbed4 u)) (S.rawRadialVec4 u) = 1 := by
  let p := S.horizonEmbed4 u
  have hp_H : p ∈ stationaryCylinder4 S.horizonSection3 := S.horizonEmbed4_maps_horizon hu
  have hsh : u ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hu
  have hne : S.ε_K * S.genScale4 p ≠ 0 :=
    ne_of_gt (S.ε_K_mul_genScale4_pos hp_H)
  have hdir : dirDeriv4 S.horizonDef4 p (S.rawRadialVec4 u) =
      (S.ε_K * S.genScale4 p)⁻¹ := by
    unfold rawRadialVec4 dirDeriv4
    simp only [Pi.smul_apply, smul_eq_mul]
    have hpull : (∑ μ : Fin 4,
        (S.ε_K * S.genScale4 p)⁻¹ * fderiv ℝ S.horizonEmbed4 u u μ *
          pderiv4 μ S.horizonDef4 p) =
        (S.ε_K * S.genScale4 p)⁻¹ *
          dirDeriv4 S.horizonDef4 p (fderiv ℝ S.horizonEmbed4 u u) := by
      unfold dirDeriv4
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => by ring
    rw [hpull, S.dirDeriv4_horizonDef4_fderiv_horizonEmbed4 hsh u]
    have hu1 : (∑ i : Fin 3, u i * u i) = 1 := by
      have h : (∑ i : Fin 3, (u i) ^ 2) = 1 := hu
      simpa [sq] using h
    rw [hu1, mul_one]
  rw [S.bilinForm4_orientedGen4_eq_dirDeriv4 hp_H, hdir, mul_inv_cancel₀ hne]

lemma orthRadialVec4_orth_tangEmbedVec4 (S : RotatingDegenerateVacuumExterior4)
    {u : Vec3} (hu : u ∈ unitSphere3) (w : Vec3) :
    bilinForm4 (S.g (S.horizonEmbed4 u))
      (S.orthRadialVec4 u) (S.tangEmbedVec4 u w) = 0 := by
  let p := S.horizonEmbed4 u
  have hsh : u ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hu
  let c := S.radialTangCoeff3 u
  have hunit : IsUnit (S.sphereMetric3 u).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt (S.sphereMetric3_det_pos hu))
  have hmulVec : (S.sphereMetric3 u).mulVec c = S.radialTangRHS3 u := by
    dsimp only [c, radialTangCoeff3]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hsymm3 := S.sphereMetric3_symm hsh
  have hbil3_eq : ∀ z : Vec3,
      bilinForm3 (S.sphereMetric3 u) c z =
        bilinForm4 (S.g p) (S.rawRadialVec4 u) (S.tangEmbedVec4 u z) := by
    intro z
    have hlhs : bilinForm3 (S.sphereMetric3 u) c z =
        ∑ j : Fin 3, S.radialTangRHS3 u j * z j := by
      calc
        bilinForm3 (S.sphereMetric3 u) c z
            = ∑ j : Fin 3, ((S.sphereMetric3 u).mulVec c) j * z j := by
              unfold bilinForm3 Matrix.mulVec dotProduct
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hji : S.sphereMetric3 u i j = S.sphereMetric3 u j i := by
                have := congr_fun (congr_fun hsymm3 j) i
                simpa [Matrix.transpose_apply] using this
              rw [hji]; ring
        _ = ∑ j : Fin 3, S.radialTangRHS3 u j * z j := by rw [hmulVec]
    have hrhs : (∑ j : Fin 3, S.radialTangRHS3 u j * z j) =
        bilinForm4 (S.g p) (S.rawRadialVec4 u) (S.tangEmbedVec4 u z) := by
      rw [S.tangEmbedVec4_eq_sum_basis u z]
      unfold radialTangRHS3 bilinForm4
      simp only [Fin.sum_univ_three, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    exact hlhs.trans hrhs
  have htu : S.tangEmbedVec4 u u = 0 := by
    unfold tangEmbedVec4
    rw [tangProj3_self hu, map_zero]
  have hu1 : (∑ i : Fin 3, u i * u i) = 1 := by
    have h : (∑ i : Fin 3, (u i) ^ 2) = 1 := hu
    simpa [sq] using h
  have huc_zero : (∑ i : Fin 3, u i * c i) = 0 := by
    have h1 := hbil3_eq u
    rw [S.bilinForm3_sphereMetric3 u c u, htu, hu1, mul_one] at h1
    have hb0 : ∀ v : Vec4, bilinForm4 (S.g p) v 0 = 0 := fun v => by
      unfold bilinForm4; simp
    rw [hb0, hb0, add_zero] at h1
    exact h1
  have hcw := hbil3_eq w
  rw [S.bilinForm3_sphereMetric3 u c w, huc_zero, zero_mul, zero_add] at hcw
  unfold orthRadialVec4 bilinForm4 at *
  simp only [Pi.sub_apply]
  have hdiff :
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        (S.rawRadialVec4 u μ - S.tangEmbedVec4 u c μ) * S.g p μ ν * S.tangEmbedVec4 u w ν) =
      (∑ μ : Fin 4, ∑ ν : Fin 4, S.rawRadialVec4 u μ * S.g p μ ν * S.tangEmbedVec4 u w ν) -
      (∑ μ : Fin 4, ∑ ν : Fin 4, S.tangEmbedVec4 u c μ * S.g p μ ν * S.tangEmbedVec4 u w ν) := by
    simp only [Fin.sum_univ_four]; ring
  rw [hdiff, hcw, sub_self]

lemma bilinForm4_orientedGen4_outwardNull4 (S : RotatingDegenerateVacuumExterior4)
    {u : Vec3} (hu : u ∈ unitSphere3) :
    bilinForm4 (S.g (S.horizonEmbed4 u))
      (S.orientedGen4 (S.horizonEmbed4 u)) (S.outwardNull4 u) = 1 := by
  let p := S.horizonEmbed4 u
  have hp_H : p ∈ stationaryCylinder4 S.horizonSection3 := S.horizonEmbed4_maps_horizon hu
  have h1 := S.bilinForm4_orientedGen4_rawRadialVec4 hu
  have h2 := S.orientedGen4_orth_tangEmbedVec4 hu (S.radialTangCoeff3 u)
  have h3 : quadForm4 (S.g p) (S.orientedGen4 p) = 0 := S.orientedGen4_null_on_horizon hp_H
  unfold outwardNull4 orthRadialVec4 quadForm4 at *
  unfold bilinForm4 at *
  have hlin :
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        S.orientedGen4 p μ * S.g p μ ν *
          ((S.rawRadialVec4 u ν - S.tangEmbedVec4 u (S.radialTangCoeff3 u) ν) -
            (1 / 2 : ℝ) *
              (∑ a : Fin 4, ∑ b : Fin 4,
                (S.rawRadialVec4 u a - S.tangEmbedVec4 u (S.radialTangCoeff3 u) a) *
                  S.g p a b *
                  (S.rawRadialVec4 u b - S.tangEmbedVec4 u (S.radialTangCoeff3 u) b)) *
              S.orientedGen4 p ν)) =
      (∑ μ : Fin 4, ∑ ν : Fin 4, S.orientedGen4 p μ * S.g p μ ν * S.rawRadialVec4 u ν) -
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        S.orientedGen4 p μ * S.g p μ ν * S.tangEmbedVec4 u (S.radialTangCoeff3 u) ν) -
      (1 / 2 : ℝ) *
        (∑ a : Fin 4, ∑ b : Fin 4,
          (S.rawRadialVec4 u a - S.tangEmbedVec4 u (S.radialTangCoeff3 u) a) *
            S.g p a b *
            (S.rawRadialVec4 u b - S.tangEmbedVec4 u (S.radialTangCoeff3 u) b)) *
        (∑ μ : Fin 4, ∑ ν : Fin 4, S.orientedGen4 p μ * S.g p μ ν * S.orientedGen4 p ν) := by
    simp only [Fin.sum_univ_four]; ring
  dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hlin, h1, h2, h3]
  ring

lemma outwardNull4_null (S : RotatingDegenerateVacuumExterior4)
    {u : Vec3} (hu : u ∈ unitSphere3) :
    quadForm4 (S.g (S.horizonEmbed4 u)) (S.outwardNull4 u) = 0 := by
  let p := S.horizonEmbed4 u
  have hp_H : p ∈ stationaryCylinder4 S.horizonSection3 := S.horizonEmbed4_maps_horizon hu
  have hp_Ω : p ∈ stationaryCylinder4 S.Ω₃ := S.horizonSection3_sub_Ω₃ hp_H
  have hgs : (S.g p).IsSymm := (S.vacuum.lorentzian p hp_Ω).symm
  have hKN2 : bilinForm4 (S.g p) (S.orientedGen4 p) (S.orthRadialVec4 u) = 1 := by
    have h1 := S.bilinForm4_orientedGen4_rawRadialVec4 hu
    have h2 := S.orientedGen4_orth_tangEmbedVec4 hu (S.radialTangCoeff3 u)
    unfold orthRadialVec4 bilinForm4 at *
    simp only [Pi.sub_apply, Fin.sum_univ_four] at *
    linarith
  have hN2K : bilinForm4 (S.g p) (S.orthRadialVec4 u) (S.orientedGen4 p) = 1 := by
    rw [bilinForm4_symm hgs]; exact hKN2
  have hKK : quadForm4 (S.g p) (S.orientedGen4 p) = 0 := S.orientedGen4_null_on_horizon hp_H
  let qN := quadForm4 (S.g p) (S.orthRadialVec4 u)
  have hexpand : quadForm4 (S.g p) (S.orthRadialVec4 u - ((1 / 2 : ℝ) * qN) • S.orientedGen4 p) =
      qN - ((1 / 2 : ℝ) * qN) * bilinForm4 (S.g p) (S.orthRadialVec4 u) (S.orientedGen4 p) -
        ((1 / 2 : ℝ) * qN) * bilinForm4 (S.g p) (S.orientedGen4 p) (S.orthRadialVec4 u) +
        ((1 / 2 : ℝ) * qN) ^ 2 * quadForm4 (S.g p) (S.orientedGen4 p) := by
    dsimp only [qN]
    unfold quadForm4 bilinForm4
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    ring
  change quadForm4 (S.g p) (S.orthRadialVec4 u - ((1 / 2 : ℝ) * qN) • S.orientedGen4 p) = 0
  rw [hexpand, hN2K, hKN2, hKK]
  ring

lemma outwardNull4_orth_tangEmbedVec4 (S : RotatingDegenerateVacuumExterior4)
    {u : Vec3} (hu : u ∈ unitSphere3) (w : Vec3) :
    bilinForm4 (S.g (S.horizonEmbed4 u))
      (S.outwardNull4 u) (S.tangEmbedVec4 u w) = 0 := by
  let p := S.horizonEmbed4 u
  have h1 := S.orthRadialVec4_orth_tangEmbedVec4 hu w
  have h2 := S.orientedGen4_orth_tangEmbedVec4 hu w
  let c := (1 / 2 : ℝ) * quadForm4 (S.g p) (S.orthRadialVec4 u)
  have hlin : bilinForm4 (S.g p)
      (S.orthRadialVec4 u - c • S.orientedGen4 p) (S.tangEmbedVec4 u w) =
      bilinForm4 (S.g p) (S.orthRadialVec4 u) (S.tangEmbedVec4 u w) -
        c * bilinForm4 (S.g p) (S.orientedGen4 p) (S.tangEmbedVec4 u w) := by
    unfold bilinForm4
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    ring
  change bilinForm4 (S.g p) (S.orthRadialVec4 u - c • S.orientedGen4 p) (S.tangEmbedVec4 u w) = 0
  rw [hlin, h1, h2, mul_zero, sub_zero]

lemma dirDeriv4_horizonDef4_outwardNull4 (S : RotatingDegenerateVacuumExterior4)
    {u : Vec3} (hu : u ∈ unitSphere3) :
    dirDeriv4 S.horizonDef4 (S.horizonEmbed4 u) (S.outwardNull4 u) =
      (S.ε_K * S.genScale4 (S.horizonEmbed4 u))⁻¹ := by
  let p := S.horizonEmbed4 u
  have hp_H : p ∈ stationaryCylinder4 S.horizonSection3 := S.horizonEmbed4_maps_horizon hu
  have h1 := S.bilinForm4_orientedGen4_outwardNull4 hu
  rw [S.bilinForm4_orientedGen4_eq_dirDeriv4 hp_H] at h1
  have hne : S.ε_K * S.genScale4 p ≠ 0 :=
    ne_of_gt (S.ε_K_mul_genScale4_pos hp_H)
  exact eq_inv_of_mul_eq_one_right h1

lemma dirDeriv4_horizonDef4_outwardNull4_pos (S : RotatingDegenerateVacuumExterior4)
    {u : Vec3} (hu : u ∈ unitSphere3) :
    0 < dirDeriv4 S.horizonDef4 (S.horizonEmbed4 u) (S.outwardNull4 u) := by
  rw [S.dirDeriv4_horizonDef4_outwardNull4 hu]
  exact inv_pos.mpr (S.ε_K_mul_genScale4_pos (S.horizonEmbed4_maps_horizon hu))

/-- Uniqueness of the outward transverse null vector at `p_H(u)` (`u ∈ S²`): any null vector `L'`
orthogonal to `T_{p_H(u)} Σ_H` with `g(K̃(p_H(u)), L') = 1` equals `S.outwardNull4 u`. -/
lemma eq_outwardNull4_of_null_dual_orth (S : RotatingDegenerateVacuumExterior4)
    {u : Vec3} (hu : u ∈ unitSphere3) {L' : Vec4}
    (hnull : quadForm4 (S.g (S.horizonEmbed4 u)) L' = 0)
    (hdual : bilinForm4 (S.g (S.horizonEmbed4 u))
      (S.orientedGen4 (S.horizonEmbed4 u)) L' = 1)
    (horth : ∀ w : Vec3, bilinForm4 (S.g (S.horizonEmbed4 u)) L' (S.tangEmbedVec4 u w) = 0) :
    L' = S.outwardNull4 u := by
  let p := S.horizonEmbed4 u
  have hsh : u ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hu
  have hu_ext : u ∈ exteriorBall3 S.r_in := hsh.1
  have hp_H : p ∈ stationaryCylinder4 S.horizonSection3 := S.horizonEmbed4_maps_horizon hu
  have hp_Ω : p ∈ stationaryCylinder4 S.Ω₃ := S.horizonSection3_sub_Ω₃ hp_H
  have hgs : (S.g p).IsSymm := (S.vacuum.lorentzian p hp_Ω).symm
  let D : Vec4 := L' - S.outwardNull4 u
  have hD_K : bilinForm4 (S.g p) (S.orientedGen4 p) D = 0 := by
    have hL := S.bilinForm4_orientedGen4_outwardNull4 hu
    unfold D bilinForm4 at *
    simp only [Pi.sub_apply, Fin.sum_univ_four] at *
    linarith
  have hD_dir : dirDeriv4 S.horizonDef4 p D = 0 := by
    rw [S.bilinForm4_orientedGen4_eq_dirDeriv4 hp_H] at hD_K
    exact (mul_eq_zero.mp hD_K).resolve_left
      (ne_of_gt (S.ε_K_mul_genScale4_pos hp_H))
  -- Decompose `D` explicitly into `a • orientedGen4 p + tangEmbedVec4 u w₁`
  have hΨ_d : DifferentiableAt ℝ S.Ψ₃ u :=
    ((S.contDiffOn_Ψ₃.contDiffAt ((isOpen_exteriorBall3 S.r_in).mem_nhds hu_ext)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hΨi_d : DifferentiableAt ℝ S.Ψ₃_inv (S.Ψ₃ u) :=
    ((S.contDiffOn_Ψ₃_inv.contDiffAt (S.isOpen_Ω₃.mem_nhds (S.W_col_sub hsh.2))).of_le
      (by simp)).differentiableAt one_ne_zero
  have hemb_d : DifferentiableAt ℝ S.horizonEmbed4 u :=
    ((S.contDiffOn_horizonEmbed4.contDiffAt (S.isOpen_sphereShell3.mem_nhds hsh)).of_le
      (by simp)).differentiableAt one_ne_zero
  let w₀ : Vec3 := fderiv ℝ S.Ψ₃_inv (S.Ψ₃ u) (spatialProj4 D)
  have hΨ_w₀ : fderiv ℝ S.Ψ₃ u w₀ = spatialProj4 D := by
    have hat : HasFDerivAt S.Ψ₃ (fderiv ℝ S.Ψ₃ u) (S.Ψ₃_inv (S.Ψ₃ u)) := by
      rw [S.Ψ₃_left_inv u hu_ext]; exact hΨ_d.hasFDerivAt
    have hc1 := hat.comp (S.Ψ₃ u) hΨi_d.hasFDerivAt
    have hev : (fun q : Vec3 => S.Ψ₃ (S.Ψ₃_inv q)) =ᶠ[nhds (S.Ψ₃ u)] id := by
      filter_upwards [S.isOpen_Ω₃.mem_nhds (S.W_col_sub hsh.2)] with q hq
      exact S.Ψ₃_right_inv q hq
    have hc2 := (hc1.congr_of_eventuallyEq hev.symm).fderiv
    simpa [w₀] using (congr_arg (fun L : Vec3 →L[ℝ] Vec3 => L (spatialProj4 D)) hc2).symm
  have hsp_emb : ∀ w : Vec3, spatialProj4 (fderiv ℝ S.horizonEmbed4 u w) = fderiv ℝ S.Ψ₃ u w := by
    intro w
    let spCLM : Vec4 →L[ℝ] Vec3 :=
      ContinuousLinearMap.pi fun i : Fin 3 => coordCLM4 i.succ
    have hcomp : HasFDerivAt (fun z : Vec3 => spCLM (S.horizonEmbed4 z))
        (spCLM.comp (fderiv ℝ S.horizonEmbed4 u)) u :=
      spCLM.hasFDerivAt.comp u hemb_d.hasFDerivAt
    have hfn : (fun z : Vec3 => spCLM (S.horizonEmbed4 z)) = S.Ψ₃ := by
      ext z i
      exact congr_fun (S.spatialProj4_horizonEmbed4 z) i
    rw [hfn] at hcomp
    rw [hcomp.fderiv]
    rfl
  -- Note `D - fderiv horizonEmbed4 u w₀` is purely vertical (`c₀ • stationaryVec4 p`)
  let c₀ : ℝ := (D - fderiv ℝ S.horizonEmbed4 u w₀) 0
  have hD_split0 : D = c₀ • stationaryVec4 p + fderiv ℝ S.horizonEmbed4 u w₀ := by
    ext μ
    cases μ using Fin.cases with
    | zero =>
      simp [c₀, stationaryVec4, basisVec4]
    | succ i =>
      have hsp := congr_fun (hsp_emb w₀ |>.trans hΨ_w₀) i
      change D i.succ = c₀ * stationaryVec4 p i.succ + (fderiv ℝ S.horizonEmbed4 u w₀) i.succ
      have hst : stationaryVec4 p i.succ = 0 := by
        simp [stationaryVec4, basisVec4]
      rw [hst, mul_zero, zero_add]
      exact hsp.symm
  -- Since `dirDeriv4 horizonDef4 p (stationaryVec4 p) = 0`, `u · w₀ = 0`
  have hdir_T : dirDeriv4 S.horizonDef4 p (stationaryVec4 p) = 0 := by
    have hρ_diff : DifferentiableAt ℝ S.horizonDef4 p :=
      ((S.contDiffOn_horizonDef4.contDiffAt
        ((isOpen_stationaryCylinder4 S.isOpen_Ω₃).mem_nhds hp_Ω)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hp0 : pderiv4 0 S.horizonDef4 p = 0 := by
      apply pderiv4_eq_zero_of_indep hρ_diff
      intro r
      have hsp : spatialProj4 (p + r • basisVec4 0) = spatialProj4 p := by
        ext j; simp [spatialProj4, basisVec4]
      unfold horizonDef4
      rw [hsp]
    unfold dirDeriv4 stationaryVec4
    simp [basisVec4, hp0]
  have hu_w₀ : (∑ i : Fin 3, u i * w₀ i) = 0 := by
    rw [← S.dirDeriv4_horizonDef4_fderiv_horizonEmbed4 hsh w₀]
    have hlin : dirDeriv4 S.horizonDef4 p D =
        c₀ * dirDeriv4 S.horizonDef4 p (stationaryVec4 p) +
          dirDeriv4 S.horizonDef4 p (fderiv ℝ S.horizonEmbed4 u w₀) := by
      rw [hD_split0]
      unfold dirDeriv4
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
      ring
    rw [hD_dir, hdir_T, mul_zero, zero_add] at hlin
    exact hlin.symm
  -- Rewrite `stationaryVec4 p = ε_K • orientedGen4 p + Ω_rot • Z_col p`
  have hT_decomp : stationaryVec4 p = S.ε_K • S.orientedGen4 p + S.Ω_rot • S.Z_col p := by
    ext μ
    simp only [orientedGen4, rawGen4, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hε2 : S.ε_K ^ 2 = 1 := S.ε_K_sq
    calc
      stationaryVec4 p μ
          = (S.ε_K ^ 2) * (stationaryVec4 p μ - S.Ω_rot * S.Z_col p μ) + S.Ω_rot * S.Z_col p μ := by
            rw [hε2]; ring
      _ = S.ε_K * (S.ε_K * (stationaryVec4 p μ - S.Ω_rot * S.Z_col p μ)) + S.Ω_rot * S.Z_col p μ := by
            ring
  let w₁ : Vec3 := w₀ + (c₀ * S.Ω_rot) • S.sphereGen3 u
  have hu_w₁ : (∑ i : Fin 3, u i * w₁ i) = 0 := by
    have huZ := S.sphereGen3_tangent_unitSphere3 hu
    have hcalc : (∑ i : Fin 3, u i * w₁ i) =
        (∑ i : Fin 3, u i * w₀ i) + (c₀ * S.Ω_rot) * (∑ i : Fin 3, u i * S.sphereGen3 u i) := by
      simp only [w₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    rw [hcalc, hu_w₀, huZ, mul_zero, add_zero]
  have hD_decomp : D = (c₀ * S.ε_K) • S.orientedGen4 p + S.tangEmbedVec4 u w₁ := by
    have htp : tangProj3 u w₁ = w₁ := tangProj3_eq_self_of_orth hu_w₁
    unfold tangEmbedVec4
    rw [htp]
    dsimp only [w₁]
    rw [map_add, map_smul, ← S.Z_col_horizonEmbed4 hsh, hD_split0, hT_decomp]
    ext μ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  -- Show `w₁ = 0` by pairing `D` against `tangEmbedVec4 u w₁`
  have hD_orth_w₁ : bilinForm4 (S.g p) D (S.tangEmbedVec4 u w₁) = 0 := by
    have h1 := horth w₁
    have h2 := S.outwardNull4_orth_tangEmbedVec4 hu w₁
    unfold D bilinForm4 at *
    simp only [Pi.sub_apply, Fin.sum_univ_four] at *
    linarith
  have hqw₁ : quadForm4 (S.g p) (S.tangEmbedVec4 u w₁) = 0 := by
    have hKw₁ := S.orientedGen4_orth_tangEmbedVec4 hu w₁
    rw [hD_decomp] at hD_orth_w₁
    have hlin : bilinForm4 (S.g p)
        ((c₀ * S.ε_K) • S.orientedGen4 p + S.tangEmbedVec4 u w₁) (S.tangEmbedVec4 u w₁) =
        (c₀ * S.ε_K) * bilinForm4 (S.g p) (S.orientedGen4 p) (S.tangEmbedVec4 u w₁) +
          quadForm4 (S.g p) (S.tangEmbedVec4 u w₁) := by
      unfold quadForm4 bilinForm4
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
      ring
    rw [hlin, hKw₁, mul_zero, zero_add] at hD_orth_w₁
    exact hD_orth_w₁
  have hw₁_zero : w₁ = 0 := by
    by_contra hw₁_ne
    have hpos := S.sphereMetric3_posDef hu hw₁_ne
    unfold quadForm3 at hpos
    rw [S.bilinForm3_sphereMetric3 u w₁ w₁, hu_w₁, mul_zero, zero_add] at hpos
    change 0 < quadForm4 (S.g p) (S.tangEmbedVec4 u w₁) at hpos
    linarith
  rw [hw₁_zero] at hD_decomp
  have htw0 : S.tangEmbedVec4 u 0 = 0 := by
    unfold tangEmbedVec4 tangProj3
    simp
  rw [htw0, add_zero] at hD_decomp
  -- Now `L' = outwardNull4 u + a • orientedGen4 p`; `quadForm4 L' = 0` forces `a = 0`
  let a := c₀ * S.ε_K
  have hL'_eq : L' = S.outwardNull4 u + a • S.orientedGen4 p := by
    ext μ
    have hμ := congr_fun hD_decomp μ
    dsimp only [D, a, Pi.sub_apply, Pi.add_apply, Pi.smul_apply] at hμ ⊢
    linarith
  have hLL : quadForm4 (S.g p) (S.outwardNull4 u) = 0 := S.outwardNull4_null hu
  have hKK : quadForm4 (S.g p) (S.orientedGen4 p) = 0 := S.orientedGen4_null_on_horizon hp_H
  have hKL : bilinForm4 (S.g p) (S.orientedGen4 p) (S.outwardNull4 u) = 1 :=
    S.bilinForm4_orientedGen4_outwardNull4 hu
  have hLK : bilinForm4 (S.g p) (S.outwardNull4 u) (S.orientedGen4 p) = 1 := by
    rw [bilinForm4_symm hgs]; exact hKL
  have hexp : quadForm4 (S.g p) (S.outwardNull4 u + a • S.orientedGen4 p) =
      quadForm4 (S.g p) (S.outwardNull4 u) +
        a * bilinForm4 (S.g p) (S.outwardNull4 u) (S.orientedGen4 p) +
        a * bilinForm4 (S.g p) (S.orientedGen4 p) (S.outwardNull4 u) +
        a ^ 2 * quadForm4 (S.g p) (S.orientedGen4 p) := by
    unfold quadForm4 bilinForm4
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    ring
  rw [hL'_eq, hexp, hLL, hLK, hKL, hKK] at hnull
  have ha0 : a = 0 := by linarith
  rw [hL'_eq, ha0, zero_smul, add_zero]

lemma fderiv_Φ_col_stationaryVec4 (S : RotatingDegenerateVacuumExterior4)
    (α : ℝ) {x : Vec4} (hx : x ∈ stationaryCylinder4 S.W_col) :
    fderiv ℝ (S.Φ_col α) x (stationaryVec4 x) = stationaryVec4 (S.Φ_col α x) := by
  let Ucol : Set Vec4 := stationaryCylinder4 S.W_col
  have hUcol_open : IsOpen Ucol := isOpen_stationaryCylinder4 S.W_col_open
  have hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => S.Φ_col p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ Ucol) :=
    contDiffOn_pi.mpr fun μ => S.periodic_collar_flow.flow_smooth μ
  have hΦ_diff : DifferentiableAt ℝ (S.Φ_col α) x := by
    have hp : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => S.Φ_col p.1 p.2) (α, x) :=
      hΦ_smooth.contDiffAt ((isOpen_univ.prod hUcol_open).mem_nhds ⟨trivial, hx⟩)
    exact ((hp.comp x (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hst_eq : ∀ y : Vec4, ∀ s : ℝ, stationaryFlow4 s y = y + s • basisVec4 0 := by
    intro y s
    ext μ
    cases μ using Fin.cases with
    | zero => simp [stationaryFlow4, spacetimePoint4, basisVec4]
    | succ i => simp [stationaryFlow4, spacetimePoint4, spatialProj4, basisVec4]
  have hin : HasDerivAt (fun s : ℝ => stationaryFlow4 s x) (stationaryVec4 x) 0 := by
    simp_rw [hst_eq x]
    exact hasDerivAt_shift_basisVec4 x 0 0
  have hlhs : HasDerivAt (fun s : ℝ => S.Φ_col α (stationaryFlow4 s x))
      (fderiv ℝ (S.Φ_col α) x (stationaryVec4 x)) 0 := by
    have h0 : stationaryFlow4 0 x = x := by rw [hst_eq]; simp
    have hat : HasFDerivAt (S.Φ_col α) (fderiv ℝ (S.Φ_col α) x) (stationaryFlow4 0 x) := by
      rw [h0]; exact hΦ_diff.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt 0 (l := S.Φ_col α)
      (f := fun s : ℝ => stationaryFlow4 s x) hat hin
  have hrhs : HasDerivAt (fun s : ℝ => stationaryFlow4 s (S.Φ_col α x))
      (stationaryVec4 (S.Φ_col α x)) 0 := by
    simp_rw [hst_eq (S.Φ_col α x)]
    exact hasDerivAt_shift_basisVec4 (S.Φ_col α x) 0 0
  have heq : (fun s : ℝ => S.Φ_col α (stationaryFlow4 s x)) =
      fun s : ℝ => stationaryFlow4 s (S.Φ_col α x) := by
    ext s μ
    rw [S.periodic_collar_flow.flow_stationary α s x hx]
  rw [heq] at hlhs
  exact hlhs.unique hrhs

lemma fderiv_Φ_col_Z_col (S : RotatingDegenerateVacuumExterior4)
    (α : ℝ) {x : Vec4} (hx : x ∈ stationaryCylinder4 S.W_col) :
    fderiv ℝ (S.Φ_col α) x (S.Z_col x) = S.Z_col (S.Φ_col α x) := by
  let Ucol : Set Vec4 := stationaryCylinder4 S.W_col
  have hUcol_open : IsOpen Ucol := isOpen_stationaryCylinder4 S.W_col_open
  have hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => S.Φ_col p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ Ucol) :=
    contDiffOn_pi.mpr fun μ => S.periodic_collar_flow.flow_smooth μ
  have hΦ_diff : DifferentiableAt ℝ (S.Φ_col α) x := by
    have hp : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => S.Φ_col p.1 p.2) (α, x) :=
      hΦ_smooth.contDiffAt ((isOpen_univ.prod hUcol_open).mem_nhds ⟨trivial, hx⟩)
    exact ((hp.comp x (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hgen_deriv : ∀ y ∈ Ucol, HasDerivAt (fun s : ℝ => S.Φ_col s y) (S.Z_col y) 0 := by
    intro y hy
    apply hasDerivAt_vec4_of_coords
    intro μ
    have hΨ_y : DifferentiableAt ℝ (fun p : ℝ × Vec4 => S.Φ_col p.1 p.2 μ) (0, y) :=
      (((S.periodic_collar_flow.flow_smooth μ).contDiffAt
        ((isOpen_univ.prod hUcol_open).mem_nhds ⟨trivial, hy⟩)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hin_s : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : Vec4)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y)
    have hd1 : HasDerivAt (fun s : ℝ => S.Φ_col s y μ)
        (fderiv ℝ (fun p : ℝ × Vec4 => S.Φ_col p.1 p.2 μ) (0, y) ((1 : ℝ), (0 : Vec4))) 0 :=
      HasFDerivAt.comp_hasDerivAt 0
        (l := fun p : ℝ × Vec4 => S.Φ_col p.1 p.2 μ) (f := fun s : ℝ => (s, y))
        hΨ_y.hasFDerivAt hin_s
    have hd2 := S.periodic_collar_flow.flow_generator y hy μ
    have hd_eq : fderiv ℝ (fun p : ℝ × Vec4 => S.Φ_col p.1 p.2 μ) (0, y) ((1 : ℝ), (0 : Vec4)) =
        S.Z_col y μ := by
      rw [← hd1.deriv, hd2]
    rwa [hd_eq] at hd1
  have hlhs : HasDerivAt (fun s : ℝ => S.Φ_col α (S.Φ_col s x))
      (fderiv ℝ (S.Φ_col α) x (S.Z_col x)) 0 := by
    have h0 : S.Φ_col 0 x = x := S.periodic_collar_flow.flow_zero x hx
    have hat : HasFDerivAt (S.Φ_col α) (fderiv ℝ (S.Φ_col α) x) (S.Φ_col 0 x) := by
      rw [h0]; exact hΦ_diff.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt 0 (l := S.Φ_col α)
      (f := fun s : ℝ => S.Φ_col s x) hat (hgen_deriv x hx)
  have hrhs : HasDerivAt (fun s : ℝ => S.Φ_col s (S.Φ_col α x))
      (S.Z_col (S.Φ_col α x)) 0 :=
    hgen_deriv (S.Φ_col α x) (S.periodic_collar_flow.flow_maps α x hx)
  have heq : (fun s : ℝ => S.Φ_col α (S.Φ_col s x)) =
      fun s : ℝ => S.Φ_col s (S.Φ_col α x) := by
    ext s μ
    rw [← S.periodic_collar_flow.flow_add α s x hx, add_comm α s,
        S.periodic_collar_flow.flow_add s α x hx]
  rw [heq] at hlhs
  exact hlhs.unique hrhs

lemma fderiv_Φ_col_orientedGen4 (S : RotatingDegenerateVacuumExterior4)
    (α : ℝ) {x : Vec4} (hx : x ∈ stationaryCylinder4 S.W_col) :
    fderiv ℝ (S.Φ_col α) x (S.orientedGen4 x) = S.orientedGen4 (S.Φ_col α x) := by
  unfold orientedGen4 rawGen4
  rw [map_smul, map_sub, map_smul,
      S.fderiv_Φ_col_stationaryVec4 α hx, S.fderiv_Φ_col_Z_col α hx]

lemma fderiv_Φ_col_outwardNull4 (S : RotatingDegenerateVacuumExterior4)
    (α : ℝ) {u : Vec3} (hu : u ∈ unitSphere3) :
    fderiv ℝ (S.Φ_col α) (S.horizonEmbed4 u) (S.outwardNull4 u) =
      S.outwardNull4 (S.sphereFlow3 α u) := by
  let p := S.horizonEmbed4 u
  let u' := S.sphereFlow3 α u
  have hu' : u' ∈ unitSphere3 := S.sphereFlow3_preserves_unitSphere3 α hu
  have hsh : u ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hu
  have hsh' : u' ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hu'
  have hp_col : p ∈ stationaryCylinder4 S.W_col := S.horizonEmbed4_maps_collar hsh
  have hp'_eq : S.Φ_col α p = S.horizonEmbed4 u' := S.Φ_col_horizonEmbed4 α hsh
  let L' : Vec4 := fderiv ℝ (S.Φ_col α) p (S.outwardNull4 u)
  apply S.eq_outwardNull4_of_null_dual_orth hu'
  · -- `quadForm4 (S.g (p_H u')) L' = 0`
    rw [← hp'_eq]
    unfold quadForm4
    rw [S.Φ_col_isometry α hp_col]
    exact S.outwardNull4_null hu
  · -- `bilinForm4 (S.g (p_H u')) (orientedGen4 (p_H u')) L' = 1`
    rw [← hp'_eq, ← S.fderiv_Φ_col_orientedGen4 α hp_col,
        S.Φ_col_isometry α hp_col]
    exact S.bilinForm4_orientedGen4_outwardNull4 hu
  · -- `∀ w' : Vec3, bilinForm4 (S.g (p_H u')) L' (tangEmbedVec4 u' w') = 0`
    intro w'
    let z : Vec3 := tangProj3 u' w'
    have hz_orth : (∑ i : Fin 3, u' i * z i) = 0 := tangProj3_orth hu' w'
    have hflow_inv_diff : DifferentiableAt ℝ (S.sphereFlow3 (-α)) u' := by
      have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ S.sphereShell3) :=
        isOpen_univ.prod S.isOpen_sphereShell3
      have hp_cd : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun q : ℝ × Vec3 => S.sphereFlow3 q.1 q.2) (-α, u') :=
        S.contDiffOn_sphereFlow3.contDiffAt (hopen.mem_nhds ⟨trivial, hsh'⟩)
      exact ((hp_cd.comp u' (contDiffAt_const.prodMk contDiffAt_id)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hu_back : S.sphereFlow3 (-α) u' = u := by
      dsimp only [u']
      rw [← S.sphereFlow3_add (-α) α hsh, neg_add_cancel, S.sphereFlow3_zero hsh]
    let v : Vec3 := fderiv ℝ (S.sphereFlow3 (-α)) u' z
    -- Differentiate `euclidNormSq3 (sphereFlow3 (-α) (unitSphere3Curve u' z t)) = 1` at `t = 0`
    have hγ_deriv : HasDerivAt (fun t : ℝ => S.sphereFlow3 (-α) (unitSphere3Curve u' z t)) v 0 := by
      have hat : HasFDerivAt (S.sphereFlow3 (-α)) (fderiv ℝ (S.sphereFlow3 (-α)) u')
          (unitSphere3Curve u' z 0) := by
        rw [unitSphere3Curve_zero]; exact hflow_inv_diff.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt 0 (l := S.sphereFlow3 (-α))
        (f := unitSphere3Curve u' z) hat (hasDerivAt_unitSphere3Curve u' z)
    have hu_v_orth : (∑ i : Fin 3, u i * v i) = 0 := by
      have hnorm_d : HasDerivAt
          (fun t : ℝ => euclidNormSq3 (S.sphereFlow3 (-α) (unitSphere3Curve u' z t)))
          (∑ i : Fin 3, 2 * u i * v i) 0 := by
        unfold euclidNormSq3
        refine HasDerivAt.fun_sum fun i _ => ?_
        have hi : HasDerivAt
            (fun t : ℝ => S.sphereFlow3 (-α) (unitSphere3Curve u' z t) i) (v i) 0 :=
          (coordCLM3 i).hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
        have h0_i : S.sphereFlow3 (-α) (unitSphere3Curve u' z 0) i = u i := by
          rw [unitSphere3Curve_zero, hu_back]
        have hp := hi.fun_mul hi
        rw [h0_i] at hp
        have hsq : (fun t : ℝ => (S.sphereFlow3 (-α) (unitSphere3Curve u' z t) i) ^ 2) =
            fun t : ℝ =>
              S.sphereFlow3 (-α) (unitSphere3Curve u' z t) i *
                S.sphereFlow3 (-α) (unitSphere3Curve u' z t) i := by
          ext t; ring
        rw [hsq]
        convert hp using 1
        ring
      have hconst :
          (fun t : ℝ => euclidNormSq3 (S.sphereFlow3 (-α) (unitSphere3Curve u' z t))) =
            fun _ => (1 : ℝ) := by
        ext t
        exact S.sphereFlow3_preserves_unitSphere3 (-α) (unitSphere3Curve_mem hu' hz_orth t)
      rw [hconst] at hnorm_d
      have h0 := hnorm_d.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
      have htwo : (∑ i : Fin 3, 2 * u i * v i) = 2 * (∑ i : Fin 3, u i * v i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    -- Differentiate `Φ_col α (horizonEmbed4 (sphereFlow3 (-α) (γ t))) = horizonEmbed4 (γ t)` at `t = 0`
    have hΦ_diff : DifferentiableAt ℝ (S.Φ_col α) p := by
      let Ucol : Set Vec4 := stationaryCylinder4 S.W_col
      have hUcol_open : IsOpen Ucol := isOpen_stationaryCylinder4 S.W_col_open
      have hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × Vec4 => S.Φ_col q.1 q.2)
          ((Set.univ : Set ℝ) ×ˢ Ucol) :=
        contDiffOn_pi.mpr fun μ => S.periodic_collar_flow.flow_smooth μ
      have hp_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × Vec4 => S.Φ_col q.1 q.2) (α, p) :=
        hΦ_smooth.contDiffAt ((isOpen_univ.prod hUcol_open).mem_nhds ⟨trivial, hp_col⟩)
      exact ((hp_cd.comp p (contDiffAt_const.prodMk contDiffAt_id)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hemb_u_diff : DifferentiableAt ℝ S.horizonEmbed4 u :=
      ((S.contDiffOn_horizonEmbed4.contDiffAt (S.isOpen_sphereShell3.mem_nhds hsh)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hemb_u'_diff : DifferentiableAt ℝ S.horizonEmbed4 u' :=
      ((S.contDiffOn_horizonEmbed4.contDiffAt (S.isOpen_sphereShell3.mem_nhds hsh')).of_le
        (by simp)).differentiableAt one_ne_zero
    have hpush_tang : fderiv ℝ (S.Φ_col α) p (S.tangEmbedVec4 u v) = S.tangEmbedVec4 u' w' := by
      have htp_v : tangProj3 u v = v := tangProj3_eq_self_of_orth hu_v_orth
      have hd_emb1 : HasDerivAt
          (fun t : ℝ => S.horizonEmbed4 (S.sphereFlow3 (-α) (unitSphere3Curve u' z t)))
          (fderiv ℝ S.horizonEmbed4 u v) 0 := by
        have hat : HasFDerivAt S.horizonEmbed4 (fderiv ℝ S.horizonEmbed4 u)
            (S.sphereFlow3 (-α) (unitSphere3Curve u' z 0)) := by
          rw [unitSphere3Curve_zero, hu_back]; exact hemb_u_diff.hasFDerivAt
        exact HasFDerivAt.comp_hasDerivAt 0 (l := S.horizonEmbed4)
          (f := fun t : ℝ => S.sphereFlow3 (-α) (unitSphere3Curve u' z t)) hat hγ_deriv
      have hd_lhs : HasDerivAt
          (fun t : ℝ => S.Φ_col α (S.horizonEmbed4 (S.sphereFlow3 (-α) (unitSphere3Curve u' z t))))
          (fderiv ℝ (S.Φ_col α) p (fderiv ℝ S.horizonEmbed4 u v)) 0 := by
        have hat : HasFDerivAt (S.Φ_col α) (fderiv ℝ (S.Φ_col α) p)
            (S.horizonEmbed4 (S.sphereFlow3 (-α) (unitSphere3Curve u' z 0))) := by
          rw [unitSphere3Curve_zero, hu_back]; exact hΦ_diff.hasFDerivAt
        exact HasFDerivAt.comp_hasDerivAt 0 (l := S.Φ_col α)
          (f := fun t : ℝ => S.horizonEmbed4 (S.sphereFlow3 (-α) (unitSphere3Curve u' z t)))
          hat hd_emb1
      have hd_rhs : HasDerivAt
          (fun t : ℝ => S.horizonEmbed4 (unitSphere3Curve u' z t))
          (fderiv ℝ S.horizonEmbed4 u' z) 0 := by
        have hat : HasFDerivAt S.horizonEmbed4 (fderiv ℝ S.horizonEmbed4 u')
            (unitSphere3Curve u' z 0) := by
          rw [unitSphere3Curve_zero]; exact hemb_u'_diff.hasFDerivAt
        exact HasFDerivAt.comp_hasDerivAt 0 (l := S.horizonEmbed4)
          (f := unitSphere3Curve u' z) hat (hasDerivAt_unitSphere3Curve u' z)
      have heq_curves :
          (fun t : ℝ =>
            S.Φ_col α (S.horizonEmbed4 (S.sphereFlow3 (-α) (unitSphere3Curve u' z t)))) =
          fun t : ℝ => S.horizonEmbed4 (unitSphere3Curve u' z t) := by
        ext t μ
        have ht_sph : unitSphere3Curve u' z t ∈ unitSphere3 :=
          unitSphere3Curve_mem hu' hz_orth t
        have ht_sh : unitSphere3Curve u' z t ∈ S.sphereShell3 :=
          S.unitSphere3_sub_sphereShell3 ht_sph
        have ht_sh_back : S.sphereFlow3 (-α) (unitSphere3Curve u' z t) ∈ S.sphereShell3 :=
          S.sphereFlow3_maps_shell (-α) ht_sh
        rw [S.Φ_col_horizonEmbed4 α ht_sh_back,
            ← S.sphereFlow3_add α (-α) ht_sh, add_neg_cancel, S.sphereFlow3_zero ht_sh]
      rw [heq_curves] at hd_lhs
      unfold tangEmbedVec4
      rw [htp_v]
      exact hd_lhs.unique hd_rhs
    rw [← hp'_eq, ← hpush_tang, S.Φ_col_isometry α hp_col]
    exact S.outwardNull4_orth_tangEmbedVec4 hu v




end RotatingDegenerateVacuumExterior4

end TruthMines.DegenerateErgoregionKillingExtension
