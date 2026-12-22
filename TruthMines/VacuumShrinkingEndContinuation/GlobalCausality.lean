module

public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Bases
public import TruthMines.VacuumShrinkingEndContinuation.NormalFrameExtension

/-!
# Global Causality, Auxiliary Proper Exhaustion, and Geodesic Continuation on 4D Vacuum Developments

Stage IVa causal-geometry infrastructure on any second-countable Hausdorff 4-dimensional
Einstein vacuum development `(M, dev)`:

1. **Lipschitz & Absolutely Continuous Curve Calculus (`Section 1`)**:
   Fundamental theorem of calculus and chain rule a.e. for Lipschitz curves in `ℝ⁴`, compatible
   chart invariance, restriction, concatenation, `C¹` constructors, smooth strictly increasing
   reparameterization, and open isometric embedding transfer of `IsFutureCausalSegmentAtlas4` and
   `IsInextendibleCausalCurveAtlas4`.
2. **Local Cone Bounds, Inextendible Timelike Curves, and Acausality of `Σ` (`Section 2`)**:
   Global unit future observer `devUnitTimeVec4`, local good chart balls with uniform causal time
   lower bounds from `unitObserverMetric4_posDef`, local future cone points `q' ≫ p'`, countable
   Lindelöf straight-line construction of inextendible timelike curves through any point of `M`,
   acausality of `dev.cauchySlice`, and local open neighborhoods reaching `dev.cauchySlice`.
3. **Locally Finite Auxiliary Proper Exhaustion & Uniform Future Causal Length (`Section 3`)**:
   Countable locally finite good-ball cover, smooth proper auxiliary embedding family
   `F_k : M → ℝ × SpacetimePt4` (`Ψ_exh` with compact sublevel sets), auxiliary arc-length
   `auxLength4`, diagonal Arzelà–Ascoli extraction + Lorentzian orthogonal-projection limit
   causality, and uniform `auxLength4` + compact-hull containment for future causal curves from
   `J⁺(Σ)` to any `q' ∈ M`.
4. **Geodesic Observer-Energy Grönwall & Continuation (`Section 4`)**:
   Uniform observer-energy bound `b_obs(τ) ≤ b_obs(0) exp(C B_len)` and endpoint convergence for
   unit future timelike geodesics with bounded auxiliary length inside a compact set.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped NNReal ENNReal Matrix

namespace TruthMines.VacuumShrinkingEndContinuation

/-! ## Section 1. Lipschitz Curve Calculus and Causal Segment Operations -/

/-- Quadratic form identity for `pullbackSym2Field4`:
`(J v) ⬝ᵥ g(ψ q) (J v) = v ⬝ᵥ (pullbackSym2Field4 g ψ q) v`. -/
lemma pullbackSym2Field4_quad_eq (g : Sym2Field4) (ψ : SpacetimePt4 → SpacetimePt4)
    (q : SpacetimePt4) (v : Fin 4 → ℝ) :
    dotProduct ((jacMatrix4 ψ q).mulVec v)
      ((g (ψ q)).mulVec ((jacMatrix4 ψ q).mulVec v)) =
    dotProduct v ((pullbackSym2Field4 g ψ q).mulVec v) := by
  rw [pullbackSym2Field4_eq_matrix_mul]
  let J := jacMatrix4 ψ q
  let G := g (ψ q)
  change dotProduct (J.mulVec v) (G.mulVec (J.mulVec v)) =
    dotProduct v ((Jᵀ * G * J).mulVec v)
  symm
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Each coordinate `fun s => γ s μ` of a `LipschitzOnWith K` curve `γ : ℝ → SpacetimePt4` is
`LipschitzOnWith K`. -/
lemma lipschitzOnWith_coord4 {K : ℝ≥0} {γ : ℝ → SpacetimePt4} {S : Set ℝ}
    (hγ : LipschitzOnWith K γ S) (μ : Fin 4) :
    LipschitzOnWith K (fun s => γ s μ) S := by
  refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ => ?_
  have h1 := PiLp.norm_apply_le (γ s₁ - γ s₂) μ
  rw [PiLp.sub_apply, Real.norm_eq_abs, ← Real.dist_eq, ← dist_eq_norm] at h1
  exact le_trans h1 (hγ.dist_le_mul s₁ hs₁ s₂ hs₂)

/-- Congruence of `LipschitzOnWith` under `EqOn`. -/
lemma lipschitzOnWith_congr_eqOn {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {K : ℝ≥0} {f g : α → β} {S : Set α} (hf : LipschitzOnWith K f S) (heq : EqOn g f S) :
    LipschitzOnWith K g S := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [heq hx, heq hy]
  exact hf.dist_le_mul x hx y hy

/-- Fundamental theorem of calculus and a.e. differentiability for each coordinate of a
`LipschitzOnWith K` curve `γ : ℝ → SpacetimePt4` on `[a, b]` (`a ≤ b`). -/
lemma lipschitzOnWith_spacetimePt4_ftc {K : ℝ≥0} {γ : ℝ → SpacetimePt4} {a b : ℝ}
    (hab : a ≤ b) (hγ : LipschitzOnWith K γ (Icc a b)) :
    (∀ᵐ s : ℝ ∂volume, s ∈ Ioo a b → DifferentiableAt ℝ γ s ∧
      ∀ μ : Fin 4, DifferentiableAt ℝ (fun r => γ r μ) s ∧
        ‖deriv (fun r => γ r μ) s‖ ≤ (K : ℝ)) ∧
    ∀ μ : Fin 4,
      IntervalIntegrable (deriv fun r => γ r μ) volume a b ∧
      (∫ s in a..b, deriv (fun r => γ r μ) s) = γ b μ - γ a μ := by
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hac : ∀ μ : Fin 4, AbsolutelyContinuousOnInterval (fun r => γ r μ) a b := fun μ =>
    LipschitzOnWith.absolutelyContinuousOnInterval (huIcc ▸ lipschitzOnWith_coord4 hγ μ)
  have hae_coord : ∀ μ : Fin 4, ∀ᵐ s : ℝ ∂volume,
      s ∈ Ioo a b → DifferentiableAt ℝ (fun r => γ r μ) s := by
    intro μ
    filter_upwards [(hac μ).ae_differentiableAt] with s hs hs_mem
    exact hs (huIcc ▸ Ioo_subset_Icc_self hs_mem)
  refine ⟨?_, fun μ => ⟨(hac μ).intervalIntegrable_deriv, (hac μ).integral_deriv_eq_sub⟩⟩
  filter_upwards [ae_all_iff.mpr hae_coord] with s hs hs_mem
  have hdiff_each : ∀ μ : Fin 4, DifferentiableAt ℝ (fun r => γ r μ) s := fun μ => hs μ hs_mem
  have hdiff_γ : DifferentiableAt ℝ γ s := by
    have hsum : γ = fun r => ∑ μ : Fin 4, (γ r μ) • basisE4 μ := by
      funext r
      exact spacetimePt4_eq_sum_basisE4 (γ r)
    rw [hsum]
    exact DifferentiableAt.fun_sum fun μ _ => (hdiff_each μ).smul_const (basisE4 μ)
  refine ⟨hdiff_γ, fun μ => ⟨hdiff_each μ, ?_⟩⟩
  have hnhds : Icc a b ∈ nhds s := Icc_mem_nhds hs_mem.1 hs_mem.2
  have hlip_μ : LipschitzOnWith K (fun r => γ r μ) (Icc a b) := lipschitzOnWith_coord4 hγ μ
  have hsl := (hdiff_each μ).hasDerivAt.tendsto_slope_zero.norm
  refine le_of_tendsto hsl ?_
  rw [eventually_nhdsWithin_iff]
  have hev : ∀ᶠ t : ℝ in nhds 0, s + t ∈ Icc a b :=
    (continuous_const.add continuous_id : Continuous fun t : ℝ => s + t).continuousAt.tendsto
      (show Icc a b ∈ nhds (s + 0) by simpa only [add_zero] using hnhds)
  filter_upwards [hev] with t ht _ht0
  have hd := hlip_μ.dist_le_mul s (Ioo_subset_Icc_self hs_mem) (s + t) ht
  rw [Real.dist_eq, Real.dist_eq, show s - (s + t) = -t by ring, abs_neg] at hd
  change ‖t⁻¹ • (γ (s + t) μ - γ s μ)‖ ≤ (K : ℝ)
  rw [norm_smul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs,
    show γ (s + t) μ - γ s μ = -(γ s μ - γ (s + t) μ) by ring, abs_neg]
  by_cases ht_zero : |t| = 0
  · simp [ht_zero]
  · rw [inv_mul_le_iff₀ (lt_of_le_of_ne (abs_nonneg t) (Ne.symm ht_zero))]
    linarith [hd]

/-- Chain rule along a `LipschitzOnWith` curve `x : ℝ → SpacetimePt4` composed with a `C^1` map
`ψ : SpacetimePt4 → SpacetimePt4` on an open neighborhood of `x '' Icc a b`. -/
lemma lipschitzOnWith_comp_contDiffOn4 {K : ℝ≥0} {x : ℝ → SpacetimePt4} {a b : ℝ}
    (hab : a ≤ b) (hx : LipschitzOnWith K x (Icc a b))
    {U : Set SpacetimePt4} (hU : IsOpen U) {ψ : SpacetimePt4 → SpacetimePt4}
    (hψ : ContDiffOn ℝ 1 ψ U) (hmaps : MapsTo x (Icc a b) U) :
    (∃ K' : ℝ≥0, LipschitzOnWith K' (ψ ∘ x) (Icc a b)) ∧
    ∀ᵐ s : ℝ ∂volume, s ∈ Ioo a b →
      ∀ μ : Fin 4,
        deriv (fun r => ψ (x r) μ) s =
          ((jacMatrix4 ψ (x s)).mulVec (fun α => deriv (fun r => x r α) s)) μ := by
  have hx_cont : ContinuousOn x (Icc a b) := hx.continuousOn
  have hloc : ∀ t ∈ Icc a b, ∃ δ > 0, ∃ C_t : ℝ≥0,
      LipschitzOnWith C_t (ψ ∘ x) (Metric.ball t δ ∩ Icc a b) := by
    intro t ht
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU (x t) (hmaps ht)
    have hcb_sub : Metric.closedBall (x t) (r / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
    obtain ⟨C_ψ, hC_ψ⟩ :=
      (hψ.mono hcb_sub).exists_lipschitzOnWith (by norm_num)
        (convex_closedBall (x t) (r / 2)) (isCompact_closedBall (x t) (r / 2))
    obtain ⟨δ, hδ_pos, hδ_maps⟩ :=
      Metric.continuousOn_iff.mp hx_cont t ht (r / 2) (half_pos hr_pos)
    refine ⟨δ, hδ_pos, C_ψ * K, ?_⟩
    refine hC_ψ.comp (hx.mono inter_subset_right) ?_
    intro s hs
    exact Metric.mem_closedBall.mpr (le_of_lt (hδ_maps s hs.2 hs.1))
  choose δ hδ_pos C_loc hC_loc using fun t : Icc a b => hloc t.1 t.2
  obtain ⟨F, hF_cov⟩ :=
    isCompact_Icc.elim_finite_subcover (fun t : Icc a b => Metric.ball t.1 (δ t / 2))
      (fun _ => Metric.isOpen_ball)
      (fun s hs => mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (half_pos (hδ_pos ⟨s, hs⟩))⟩)
  let δ_min : ℝ := F.inf' (by
    rcases nonempty_Icc.mpr hab with ⟨s₀, hs₀⟩
    obtain ⟨t₀, ht₀⟩ := mem_iUnion₂.mp (hF_cov hs₀)
    exact ⟨t₀, ht₀.1⟩) (fun t => δ t / 2)
  have hδmin_pos : 0 < δ_min :=
    (Finset.lt_inf'_iff _).mpr fun t _ => half_pos (hδ_pos t)
  let C_max : ℝ≥0 := F.sup C_loc
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ_min)
  have hlip_comp : ∃ K' : ℝ≥0, LipschitzOnWith K' (ψ ∘ x) (Icc a b) := by
    refine ⟨C_max, LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ => ?_⟩
    let σ : ℕ → ℝ := fun k => s₁ + ((k : ℝ) / ((N + 1 : ℕ) : ℝ)) * (s₂ - s₁)
    have hσ0 : σ 0 = s₁ := by simp [σ]
    have hσN : σ (N + 1) = s₂ := by
      dsimp only [σ]
      rw [div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)), one_mul, add_sub_cancel]
    have hσ_mem : ∀ k ≤ N + 1, σ k ∈ Icc a b := by
      intro k hk
      have hθ0 : (0 : ℝ) ≤ (k : ℝ) / ((N + 1 : ℕ) : ℝ) := by positivity
      have hθ1 : (k : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast hk)
      have hconv : σ k = (1 - (k : ℝ) / ((N + 1 : ℕ) : ℝ)) * s₁ +
          ((k : ℝ) / ((N + 1 : ℕ) : ℝ)) * s₂ := by dsimp only [σ]; ring
      rw [hconv]
      exact convex_Icc a b hs₁ hs₂ (by linarith) hθ0 (by ring)
    have hstep : ∀ k < N + 1,
        dist ((ψ ∘ x) (σ k)) ((ψ ∘ x) (σ (k + 1))) ≤ (C_max : ℝ) * (dist s₁ s₂ / (N + 1 : ℕ)) := by
      intro k hk
      have hkm : σ k ∈ Icc a b := hσ_mem k (le_of_lt hk)
      have hk1m : σ (k + 1) ∈ Icc a b := hσ_mem (k + 1) hk
      obtain ⟨t, htF, hσk_ball⟩ := mem_iUnion₂.mp (hF_cov hkm)
      have hstep_dist : dist (σ k) (σ (k + 1)) = dist s₁ s₂ / (N + 1 : ℕ) := by
        dsimp only [σ]
        rw [Real.dist_eq, Real.dist_eq]
        have hdiff : s₁ + ((k : ℝ) / (N + 1 : ℕ)) * (s₂ - s₁) -
            (s₁ + (((k + 1 : ℕ) : ℝ) / (N + 1 : ℕ)) * (s₂ - s₁)) =
            (s₁ - s₂) / (N + 1 : ℕ) := by push_cast; ring
        rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (N + 1 : ℕ))]
      have hstep_lt : dist (σ k) (σ (k + 1)) < δ_min := by
        rw [hstep_dist]
        have hd_le : dist s₁ s₂ ≤ b - a := by
          rw [Real.dist_eq, abs_le]
          exact ⟨by linarith [hs₁.1, hs₂.2], by linarith [hs₁.2, hs₂.1]⟩
        have hlt1 : (b - a) / δ_min < (N + 1 : ℕ) :=
          lt_trans hN (by exact_mod_cast Nat.lt_succ_self N)
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N + 1 : ℕ))]
        linarith [hd_le, (div_lt_iff₀ hδmin_pos).mp hlt1]
      have hδ_le : δ_min ≤ δ t / 2 := Finset.inf'_le _ htF
      have hσk_in : σ k ∈ Metric.ball t.1 (δ t) ∩ Icc a b :=
        ⟨Metric.ball_subset_ball (half_le_self (hδ_pos t).le) hσk_ball, hkm⟩
      have hσk1_in : σ (k + 1) ∈ Metric.ball t.1 (δ t) ∩ Icc a b := by
        refine ⟨Metric.mem_ball.mpr ?_, hk1m⟩
        calc dist (σ (k + 1)) t.1
            ≤ dist (σ (k + 1)) (σ k) + dist (σ k) t.1 := dist_triangle _ _ _
          _ = dist (σ k) (σ (k + 1)) + dist (σ k) t.1 := by rw [dist_comm (σ (k + 1))]
          _ < δ_min + δ t / 2 := add_lt_add hstep_lt (Metric.mem_ball.mp hσk_ball)
          _ ≤ δ t := by linarith [hδ_le]
      calc dist ((ψ ∘ x) (σ k)) ((ψ ∘ x) (σ (k + 1)))
          ≤ (C_loc t : ℝ) * dist (σ k) (σ (k + 1)) :=
            (hC_loc t).dist_le_mul _ hσk_in _ hσk1_in
        _ = (C_loc t : ℝ) * (dist s₁ s₂ / (N + 1 : ℕ)) := by rw [hstep_dist]
        _ ≤ (C_max : ℝ) * (dist s₁ s₂ / (N + 1 : ℕ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.le_sup htF) (by positivity)
    calc dist ((ψ ∘ x) s₁) ((ψ ∘ x) s₂)
        = dist ((ψ ∘ x) (σ 0)) ((ψ ∘ x) (σ (N + 1))) := by rw [hσ0, hσN]
      _ ≤ ∑ k ∈ Finset.range (N + 1), dist ((ψ ∘ x) (σ k)) ((ψ ∘ x) (σ (k + 1))) :=
          dist_le_range_sum_dist (fun k => (ψ ∘ x) (σ k)) (N + 1)
      _ ≤ ∑ k ∈ Finset.range (N + 1), (C_max : ℝ) * (dist s₁ s₂ / (N + 1 : ℕ)) :=
          Finset.sum_le_sum fun k hk => hstep k (Finset.mem_range.mp hk)
      _ = (C_max : ℝ) * dist s₁ s₂ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)]
  refine ⟨hlip_comp, ?_⟩
  filter_upwards [(lipschitzOnWith_spacetimePt4_ftc hab hx).1] with s hs hs_mem μ
  obtain ⟨hdiff_x, hdiff_coord⟩ := hs hs_mem
  have hxs_U : x s ∈ U := hmaps (Ioo_subset_Icc_self hs_mem)
  let proj_μ : SpacetimePt4 →L[ℝ] ℝ := EuclideanSpace.proj μ
  have hψ_cd_μ : ContDiffOn ℝ 1 (fun q => ψ q μ) U :=
    (proj_μ.contDiff.of_le le_top).comp_contDiffOn hψ
  have hψ_diff_μ : DifferentiableAt ℝ (fun q => ψ q μ) (x s) :=
    (hψ_cd_μ.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hxs_U)
  have hcomp_deriv :
      HasDerivAt (fun r => ψ (x r) μ) (fderiv ℝ (fun q => ψ q μ) (x s) (deriv x s)) s :=
    hψ_diff_μ.hasFDerivAt.comp_hasDerivAt s hdiff_x.hasDerivAt
  rw [hcomp_deriv.deriv]
  have hsum_dx : deriv x s = ∑ α : Fin 4, (deriv (fun r => x r α) s) • basisE4 α := by
    have hsum_x : x = fun r => ∑ α : Fin 4, (x r α) • basisE4 α := by
      funext r; exact spacetimePt4_eq_sum_basisE4 (x r)
    have hd_sum :
        HasDerivAt (fun r => ∑ α : Fin 4, (x r α) • basisE4 α)
          (∑ α : Fin 4, (deriv (fun r => x r α) s) • basisE4 α) s :=
      HasDerivAt.fun_sum fun α _ => (hdiff_coord α).1.hasDerivAt.smul_const (basisE4 α)
    rw [← hsum_x] at hd_sum
    exact hd_sum.deriv
  rw [hsum_dx, map_sum]
  dsimp only [Matrix.mulVec, dotProduct, jacMatrix4, pderivE4]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul, smul_eq_mul, Matrix.of_apply, mul_comm]

/-- Transfer of `LipschitzOnWith` and `ae_future_causal` from a compatible chart `e` covering
`γ '' Icc a b` to **every** atlas chart `e₀ ∈ dev.atlas.charts` (`IsFutureCausalSegmentAtlas4`
constructor from a single compatible chart). -/
lemma isFutureCausalSegment_of_compatible_chart {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {e : OpenPartialHomeomorph M SpacetimePt4}
    (he : IsCompatibleOrientedChart4 dev.atlas e)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → M}
    (hmaps : MapsTo γ (Icc a b) e.source)
    {K : ℝ≥0} (hlip : LipschitzOnWith K (e ∘ γ) (Icc a b))
    (hcas : ∀ᵐ s : ℝ ∂volume, s ∈ Ioo a b →
      let v : Fin 4 → ℝ := fun α => deriv (fun r => e (γ r) α) s
      dotProduct v ((dev.pullbackMetric e.symm (e (γ s))).mulVec v) ≤ 0 ∧
      dev.pullbackTimePairing e.symm (e (γ s)) v < 0) :
    IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec a b γ := by
  have hmaps_tgt : MapsTo (e ∘ γ) (Icc a b) e.target := fun s hs => e.map_source (hmaps hs)
  have hcont : ContinuousOn γ (Icc a b) := by
    have heq : EqOn γ (e.symm ∘ (e ∘ γ)) (Icc a b) :=
      fun s hs => (e.left_inv (hmaps hs)).symm
    exact (e.continuousOn_symm.comp hlip.continuousOn hmaps_tgt).congr heq
  refine {
    le_ab := hab
    continuousOn := hcont
    locally_lipschitz := fun e₀ he₀ s₁ s₂ has₁ hs₁₂ hs₂b hmaps₀ => ?_
    ae_future_causal := fun e₀ he₀ => ?_
  }
  · have hsub : Icc s₁ s₂ ⊆ Icc a b := Icc_subset_Icc has₁ hs₂b
    let U_tr : Set SpacetimePt4 := e.symm ⁻¹' e₀.source ∩ e.target
    have hU_tr_open : IsOpen U_tr := by
      rw [show U_tr = e.target ∩ e.symm ⁻¹' e₀.source from inter_comm _ _]
      exact e.continuousOn_symm.isOpen_inter_preimage e.open_target e₀.open_source
    have hmaps_tr : MapsTo (e ∘ γ) (Icc s₁ s₂) U_tr := fun s hs =>
      ⟨by simpa only [mem_preimage, Function.comp_apply, e.left_inv (hmaps (hsub hs))] using hmaps₀ hs,
        e.map_source (hmaps (hsub hs))⟩
    have hcd_tr : ContDiffOn ℝ 1 (e₀ ∘ e.symm) U_tr :=
      (he.contDiff_to_atlas e₀ he₀).of_le (by simp)
    obtain ⟨⟨K', hK'⟩, _⟩ :=
      lipschitzOnWith_comp_contDiffOn4 hs₁₂ (hlip.mono hsub) hU_tr_open hcd_tr hmaps_tr
    have heq₀ : EqOn (e₀ ∘ γ) ((e₀ ∘ e.symm) ∘ (e ∘ γ)) (Icc s₁ s₂) :=
      fun s hs => by simp only [Function.comp_apply, e.left_inv (hmaps (hsub hs))]
    exact ⟨K', lipschitzOnWith_congr_eqOn hK' heq₀⟩
  · let U_tr : Set SpacetimePt4 := e.symm ⁻¹' e₀.source ∩ e.target
    have hU_tr_open : IsOpen U_tr := by
      rw [show U_tr = e.target ∩ e.symm ⁻¹' e₀.source from inter_comm _ _]
      exact e.continuousOn_symm.isOpen_inter_preimage e.open_target e₀.open_source
    have hcd_tr : ContDiffOn ℝ 1 (e₀ ∘ e.symm) U_tr :=
      (he.contDiff_to_atlas e₀ he₀).of_le (by simp)
    let Q_pairs : Set (ℚ × ℚ) :=
      {p : ℚ × ℚ | a < (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) < b ∧
        MapsTo γ (Icc (p.1 : ℝ) (p.2 : ℝ)) e₀.source}
    have hQ_count : Q_pairs.Countable := Set.to_countable Q_pairs
    have hQ_ae : ∀ p : Q_pairs, ∀ᵐ s : ℝ ∂volume, s ∈ Ioo (p.1.1 : ℝ) (p.1.2 : ℝ) →
        ∀ μ : Fin 4,
          deriv (fun r => (e₀ ∘ e.symm) (e (γ r)) μ) s =
            ((jacMatrix4 (e₀ ∘ e.symm) (e (γ s))).mulVec
              (fun α => deriv (fun r => e (γ r) α) s)) μ := by
      intro p
      have hsub : Icc (p.1.1 : ℝ) (p.1.2 : ℝ) ⊆ Icc a b :=
        Icc_subset_Icc p.2.1.le p.2.2.2.1.le
      have hmaps_p : MapsTo (e ∘ γ) (Icc (p.1.1 : ℝ) (p.1.2 : ℝ)) U_tr := fun s hs =>
        ⟨by simpa only [mem_preimage, Function.comp_apply, e.left_inv (hmaps (hsub hs))]
            using p.2.2.2.2 hs,
          e.map_source (hmaps (hsub hs))⟩
      exact (lipschitzOnWith_comp_contDiffOn4 p.2.2.1 (hlip.mono hsub) hU_tr_open hcd_tr hmaps_p).2
    have : Countable Q_pairs := hQ_count.to_subtype
    filter_upwards [hcas, ae_all_iff.mpr hQ_ae] with s hcas_s hchain_s hs_ioo hs_src₀
    obtain ⟨hq_cas, ht_cas⟩ := hcas_s hs_ioo
    have hV_nhds : Icc a b ∩ γ ⁻¹' e₀.source ∈ nhdsWithin s (Icc a b) :=
      inter_mem self_mem_nhdsWithin
        ((hcont s (Ioo_subset_Icc_self hs_ioo)).eventually (e₀.open_source.mem_nhds hs_src₀))
    rw [Metric.mem_nhdsWithin_iff] at hV_nhds
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hV_nhds
    let r_left : ℝ := max a (s - δ / 2)
    let r_right : ℝ := min b (s + δ / 2)
    obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn (max_lt hs_ioo.1 (by linarith) : r_left < s)
    obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn (lt_min hs_ioo.2 (by linarith) : s < r_right)
    have hqp : (q₁, q₂) ∈ Q_pairs := by
      refine ⟨lt_of_le_of_lt (le_max_left _ _) hq₁_gt, (lt_trans hq₁_lt hq₂_gt).le,
        lt_of_lt_of_le hq₂_lt (min_le_left _ _), fun r hr => ?_⟩
      have hr_ab : r ∈ Icc a b :=
        ⟨le_trans (le_max_left _ _) (le_trans hq₁_gt.le hr.1),
          le_trans hr.2 (le_trans hq₂_lt.le (min_le_left _ _))⟩
      have hr_ball : r ∈ Metric.ball s δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 : s - δ / 2 < (q₁ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq₁_gt
        have h2 : (q₂ : ℝ) < s + δ / 2 := lt_of_lt_of_le hq₂_lt (min_le_right _ _)
        exact ⟨by linarith [hr.1, h1, hδ_pos], by linarith [hr.2, h2, hδ_pos]⟩
      exact (hδ_sub ⟨hr_ball, hr_ab⟩).2
    have hderiv_eq : ∀ μ : Fin 4,
        deriv (fun r => e₀ (γ r) μ) s =
          ((jacMatrix4 (e₀ ∘ e.symm) (e (γ s))).mulVec
            (fun α => deriv (fun r => e (γ r) α) s)) μ := by
      intro μ
      have hev : (fun r => e₀ (γ r) μ) =ᶠ[nhds s] (fun r => (e₀ ∘ e.symm) (e (γ r)) μ) := by
        filter_upwards [Ioo_mem_nhds hs_ioo.1 hs_ioo.2] with r hr
        simp only [Function.comp_apply, e.left_inv (hmaps (Ioo_subset_Icc_self hr))]
      rw [hev.deriv_eq]
      exact hchain_s ⟨(q₁, q₂), hqp⟩ ⟨hq₁_lt, hq₂_gt⟩ μ
    let v : Fin 4 → ℝ := fun α => deriv (fun r => e (γ r) α) s
    have hv₀_eq : (fun μ => deriv (fun r => e₀ (γ r) μ) s) =
        (jacMatrix4 (e₀ ∘ e.symm) (e (γ s))).mulVec v := funext hderiv_eq
    have hq_tgt : e (γ s) ∈ e.target := e.map_source (hmaps (Ioo_subset_Icc_self hs_ioo))
    have hsymm_eq : e.symm (e (γ s)) = γ s := e.left_inv (hmaps (Ioo_subset_Icc_self hs_ioo))
    have hpm := pullbackMetric_eq_chart_pullback dev he e.open_target Subset.rfl
      (fun _ _ => rfl) hq_tgt he₀ (by rw [hsymm_eq]; exact hs_src₀)
    have hpt := pullbackTimePairing_eq_chart_pullback dev he e.open_target Subset.rfl
      (fun _ _ => rfl) hq_tgt he₀ (by rw [hsymm_eq]; exact hs_src₀) v
    dsimp only
    rw [hv₀_eq]
    refine ⟨?_, ?_⟩
    · have hquad := pullbackSym2Field4_quad_eq (dev.gChart e₀) (e₀ ∘ e.symm) (e (γ s)) v
      simp only [Function.comp_apply, hsymm_eq] at hquad
      rw [hquad, ← hpm]
      exact hq_cas
    · rw [hsymm_eq] at hpt
      rw [← hpt]
      exact ht_cas

/-- Converse compatible-chart extraction: if `γ` is `IsFutureCausalSegmentAtlas4` on `[a, b]` and
`γ '' Icc s₁ s₂ ⊆ e.source` for a compatible chart `e`, then `e ∘ γ` is `LipschitzOnWith` on
`[s₁, s₂]` and a.e. future-causal in `e` on `(s₁, s₂)`. -/
lemma compatible_chart_props_of_isFutureCausalSegment {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {e : OpenPartialHomeomorph M SpacetimePt4}
    (he : IsCompatibleOrientedChart4 dev.atlas e)
    {a b s₁ s₂ : ℝ} {γ : ℝ → M}
    (hγ : IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec a b γ)
    (has₁ : a ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂b : s₂ ≤ b)
    (hmaps : MapsTo γ (Icc s₁ s₂) e.source) :
    (∃ K : ℝ≥0, LipschitzOnWith K (e ∘ γ) (Icc s₁ s₂)) ∧
    (∀ᵐ s : ℝ ∂volume, s ∈ Ioo s₁ s₂ →
      let v : Fin 4 → ℝ := fun α => deriv (fun r => e (γ r) α) s
      dotProduct v ((dev.pullbackMetric e.symm (e (γ s))).mulVec v) ≤ 0 ∧
      dev.pullbackTimePairing e.symm (e (γ s)) v < 0) := by
  have hsub : Icc s₁ s₂ ⊆ Icc a b := Icc_subset_Icc has₁ hs₂b
  have hcont : ContinuousOn γ (Icc s₁ s₂) := hγ.continuousOn.mono hsub
  have hloc : ∀ t ∈ Icc s₁ s₂, ∃ δ > 0, ∃ e₀ ∈ dev.atlas.charts, ∃ C_t : ℝ≥0,
      MapsTo γ (Icc (max s₁ (t - δ)) (min s₂ (t + δ))) e₀.source ∧
      LipschitzOnWith C_t (e ∘ γ) (Icc (max s₁ (t - δ)) (min s₂ (t + δ))) := by
    intro t ht
    obtain ⟨e₀, he₀, hγt₀⟩ := dev.atlas.covers (γ t)
    have hnhds : Icc s₁ s₂ ∩ γ ⁻¹' e₀.source ∈ nhdsWithin t (Icc s₁ s₂) :=
      inter_mem self_mem_nhdsWithin ((hcont t ht).eventually (e₀.open_source.mem_nhds hγt₀))
    rw [Metric.mem_nhdsWithin_iff] at hnhds
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hnhds
    let a_t := max s₁ (t - δ / 2)
    let b_t := min s₂ (t + δ / 2)
    have hab_t : a_t ≤ b_t :=
      le_min (max_le hs₁₂ (by linarith [ht.2, hδ_pos]))
        (max_le (by linarith [ht.1, hδ_pos]) (by linarith [hδ_pos]))
    have hsub_t : Icc a_t b_t ⊆ Icc s₁ s₂ :=
      Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    have hmaps₀ : MapsTo γ (Icc a_t b_t) e₀.source := by
      intro r hr
      refine (hδ_sub ⟨?_, hsub_t hr⟩).2
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hr.1, le_max_right s₁ (t - δ / 2), hδ_pos],
        by linarith [hr.2, min_le_right s₂ (t + δ / 2), hδ_pos]⟩
    obtain ⟨K₀, hK₀⟩ :=
      hγ.locally_lipschitz e₀ he₀ a_t b_t
        (le_trans has₁ (le_max_left _ _)) hab_t (le_trans (min_le_left _ _) hs₂b) hmaps₀
    let U_tr : Set SpacetimePt4 := e₀.symm ⁻¹' e.source ∩ e₀.target
    have hU_open : IsOpen U_tr := by
      rw [show U_tr = e₀.target ∩ e₀.symm ⁻¹' e.source from inter_comm _ _]
      exact e₀.continuousOn_symm.isOpen_inter_preimage e₀.open_target e.open_source
    have hmaps_tr : MapsTo (e₀ ∘ γ) (Icc a_t b_t) U_tr := fun r hr =>
      ⟨by simpa only [mem_preimage, Function.comp_apply, e₀.left_inv (hmaps₀ hr)]
          using hmaps (hsub_t hr),
        e₀.map_source (hmaps₀ hr)⟩
    obtain ⟨⟨K_tr, hK_tr⟩, _⟩ :=
      lipschitzOnWith_comp_contDiffOn4 hab_t hK₀ hU_open
        ((he.contDiff_from_atlas e₀ he₀).of_le (by simp)) hmaps_tr
    have heq : EqOn (e ∘ γ) ((e ∘ e₀.symm) ∘ (e₀ ∘ γ)) (Icc a_t b_t) :=
      fun r hr => by simp only [Function.comp_apply, e₀.left_inv (hmaps₀ hr)]
    exact ⟨δ / 2, half_pos hδ_pos, e₀, he₀, K_tr, hmaps₀, lipschitzOnWith_congr_eqOn hK_tr heq⟩
  choose δ hδ_pos e₀ he₀ C_loc hmaps_loc hlip_loc using fun t : Icc s₁ s₂ => hloc t.1 t.2
  obtain ⟨F, hF_cov⟩ :=
    isCompact_Icc.elim_finite_subcover (fun t : Icc s₁ s₂ => Metric.ball t.1 (δ t / 2))
      (fun _ => Metric.isOpen_ball)
      (fun r hr => mem_iUnion.mpr ⟨⟨r, hr⟩, Metric.mem_ball_self (half_pos (hδ_pos ⟨r, hr⟩))⟩)
  have hF_ne : F.Nonempty := by
    rcases nonempty_Icc.mpr hs₁₂ with ⟨r₀, hr₀⟩
    obtain ⟨t₀, ht₀⟩ := mem_iUnion₂.mp (hF_cov hr₀)
    exact ⟨t₀, ht₀.1⟩
  let δ_min : ℝ := F.inf' hF_ne (fun t => δ t / 2)
  have hδmin_pos : 0 < δ_min := (Finset.lt_inf'_iff _).mpr fun t _ => half_pos (hδ_pos t)
  let C_max : ℝ≥0 := F.sup C_loc
  obtain ⟨N, hN⟩ := exists_nat_gt ((s₂ - s₁) / δ_min)
  have hlip_global : LipschitzOnWith C_max (e ∘ γ) (Icc s₁ s₂) := by
    refine LipschitzOnWith.of_dist_le_mul fun r₁ hr₁ r₂ hr₂ => ?_
    let σ : ℕ → ℝ := fun k => r₁ + ((k : ℝ) / ((N + 1 : ℕ) : ℝ)) * (r₂ - r₁)
    have hσ0 : σ 0 = r₁ := by simp [σ]
    have hσN : σ (N + 1) = r₂ := by
      dsimp only [σ]
      rw [div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)), one_mul, add_sub_cancel]
    have hσ_mem : ∀ k ≤ N + 1, σ k ∈ Icc s₁ s₂ := by
      intro k hk
      have hθ0 : (0 : ℝ) ≤ (k : ℝ) / ((N + 1 : ℕ) : ℝ) := by positivity
      have hθ1 : (k : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast hk)
      have hconv : σ k = (1 - (k : ℝ) / ((N + 1 : ℕ) : ℝ)) * r₁ +
          ((k : ℝ) / ((N + 1 : ℕ) : ℝ)) * r₂ := by dsimp only [σ]; ring
      rw [hconv]
      exact convex_Icc s₁ s₂ hr₁ hr₂ (by linarith) hθ0 (by ring)
    have hstep : ∀ k < N + 1,
        dist ((e ∘ γ) (σ k)) ((e ∘ γ) (σ (k + 1))) ≤ (C_max : ℝ) * (dist r₁ r₂ / (N + 1 : ℕ)) := by
      intro k hk
      have hkm : σ k ∈ Icc s₁ s₂ := hσ_mem k (le_of_lt hk)
      have hk1m : σ (k + 1) ∈ Icc s₁ s₂ := hσ_mem (k + 1) hk
      obtain ⟨t, htF, hσk_ball⟩ := mem_iUnion₂.mp (hF_cov hkm)
      have hstep_dist : dist (σ k) (σ (k + 1)) = dist r₁ r₂ / (N + 1 : ℕ) := by
        dsimp only [σ]
        rw [Real.dist_eq, Real.dist_eq]
        have hdiff : r₁ + ((k : ℝ) / (N + 1 : ℕ)) * (r₂ - r₁) -
            (r₁ + (((k + 1 : ℕ) : ℝ) / (N + 1 : ℕ)) * (r₂ - r₁)) =
            (r₁ - r₂) / (N + 1 : ℕ) := by push_cast; ring
        rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (N + 1 : ℕ))]
      have hstep_lt : dist (σ k) (σ (k + 1)) < δ_min := by
        rw [hstep_dist]
        have hd_le : dist r₁ r₂ ≤ s₂ - s₁ := by
          rw [Real.dist_eq, abs_le]
          exact ⟨by linarith [hr₁.1, hr₂.2], by linarith [hr₁.2, hr₂.1]⟩
        have hlt1 : (s₂ - s₁) / δ_min < (N + 1 : ℕ) :=
          lt_trans hN (by exact_mod_cast Nat.lt_succ_self N)
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N + 1 : ℕ))]
        linarith [hd_le, (div_lt_iff₀ hδmin_pos).mp hlt1]
      have hδ_le : δ_min ≤ δ t / 2 := Finset.inf'_le _ htF
      have h_in_int : ∀ u ∈ Icc s₁ s₂, dist u t.1 < δ t →
          u ∈ Icc (max s₁ (t.1 - δ t)) (min s₂ (t.1 + δ t)) := by
        intro u hu hdu
        rw [Real.dist_eq, abs_lt] at hdu
        exact ⟨max_le hu.1 (by linarith), le_min hu.2 (by linarith)⟩
      have h1_in := h_in_int (σ k) hkm
        (lt_of_lt_of_le (Metric.mem_ball.mp hσk_ball) (half_le_self (hδ_pos t).le))
      have h2_in := h_in_int (σ (k + 1)) hk1m (by
        calc dist (σ (k + 1)) t.1
            ≤ dist (σ (k + 1)) (σ k) + dist (σ k) t.1 := dist_triangle _ _ _
          _ = dist (σ k) (σ (k + 1)) + dist (σ k) t.1 := by rw [dist_comm (σ (k + 1))]
          _ < δ_min + δ t / 2 := add_lt_add hstep_lt (Metric.mem_ball.mp hσk_ball)
          _ ≤ δ t := by linarith [hδ_le])
      calc dist ((e ∘ γ) (σ k)) ((e ∘ γ) (σ (k + 1)))
          ≤ (C_loc t : ℝ) * dist (σ k) (σ (k + 1)) := (hlip_loc t).dist_le_mul _ h1_in _ h2_in
        _ = (C_loc t : ℝ) * (dist r₁ r₂ / (N + 1 : ℕ)) := by rw [hstep_dist]
        _ ≤ (C_max : ℝ) * (dist r₁ r₂ / (N + 1 : ℕ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.le_sup htF) (by positivity)
    calc dist ((e ∘ γ) r₁) ((e ∘ γ) r₂)
        = dist ((e ∘ γ) (σ 0)) ((e ∘ γ) (σ (N + 1))) := by rw [hσ0, hσN]
      _ ≤ ∑ k ∈ Finset.range (N + 1), dist ((e ∘ γ) (σ k)) ((e ∘ γ) (σ (k + 1))) :=
          dist_le_range_sum_dist (fun k => (e ∘ γ) (σ k)) (N + 1)
      _ ≤ ∑ k ∈ Finset.range (N + 1), (C_max : ℝ) * (dist r₁ r₂ / (N + 1 : ℕ)) :=
          Finset.sum_le_sum fun k hk => hstep k (Finset.mem_range.mp hk)
      _ = (C_max : ℝ) * dist r₁ r₂ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)]
  refine ⟨⟨C_max, hlip_global⟩, ?_⟩
  have hae_F : ∀ t : F, ∀ᵐ s : ℝ ∂volume,
      s ∈ Ioo s₁ s₂ → s ∈ Metric.ball t.1.1 (δ t.1 / 2) →
      let v : Fin 4 → ℝ := fun α => deriv (fun r => e (γ r) α) s
      dotProduct v ((dev.pullbackMetric e.symm (e (γ s))).mulVec v) ≤ 0 ∧
      dev.pullbackTimePairing e.symm (e (γ s)) v < 0 := by
    intro t
    let a_t := max s₁ (t.1.1 - δ t.1)
    let b_t := min s₂ (t.1.1 + δ t.1)
    have hab_t : a_t ≤ b_t :=
      le_min (max_le hs₁₂ (by linarith [t.1.2.2, hδ_pos t.1]))
        (max_le (by linarith [t.1.2.1, hδ_pos t.1]) (by linarith [hδ_pos t.1]))
    have hsub_t : Icc a_t b_t ⊆ Icc s₁ s₂ :=
      Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    let U_tr : Set SpacetimePt4 := e.symm ⁻¹' (e₀ t.1).source ∩ e.target
    have hU_open : IsOpen U_tr := by
      rw [show U_tr = e.target ∩ e.symm ⁻¹' (e₀ t.1).source from inter_comm _ _]
      exact e.continuousOn_symm.isOpen_inter_preimage e.open_target (e₀ t.1).open_source
    have hmaps_tr : MapsTo (e ∘ γ) (Icc a_t b_t) U_tr := fun r hr =>
      ⟨by simpa only [mem_preimage, Function.comp_apply, e.left_inv (hmaps (hsub_t hr))]
          using (hmaps_loc t.1) hr,
        e.map_source (hmaps (hsub_t hr))⟩
    have hchain :=
      (lipschitzOnWith_comp_contDiffOn4 hab_t (hlip_global.mono hsub_t) hU_open
        ((he.contDiff_to_atlas (e₀ t.1) (he₀ t.1)).of_le (by simp)) hmaps_tr).2
    filter_upwards [hγ.ae_future_causal (e₀ t.1) (he₀ t.1), hchain] with s hcas₀ hch hs_ioo hs_ball
    have hs_ioo_ab : s ∈ Ioo a b := ⟨lt_of_le_of_lt has₁ hs_ioo.1, lt_of_lt_of_le hs_ioo.2 hs₂b⟩
    have hs_ioo_t : s ∈ Ioo a_t b_t := by
      have hd : |s - t.1.1| < δ t.1 / 2 := by
        simpa only [Metric.mem_ball, Real.dist_eq] using hs_ball
      rw [abs_lt] at hd
      exact ⟨max_lt hs_ioo.1 (by linarith [hδ_pos t.1]), lt_min hs_ioo.2 (by linarith [hδ_pos t.1])⟩
    have hs_src₀ : γ s ∈ (e₀ t.1).source := (hmaps_loc t.1) (Ioo_subset_Icc_self hs_ioo_t)
    obtain ⟨hq₀, ht₀⟩ := hcas₀ hs_ioo_ab hs_src₀
    let v : Fin 4 → ℝ := fun α => deriv (fun r => e (γ r) α) s
    have hv₀_eq : (fun μ => deriv (fun r => (e₀ t.1) (γ r) μ) s) =
        (jacMatrix4 ((e₀ t.1) ∘ e.symm) (e (γ s))).mulVec v := by
      funext μ
      have hev : (fun r => (e₀ t.1) (γ r) μ) =ᶠ[nhds s]
          (fun r => ((e₀ t.1) ∘ e.symm) (e (γ r)) μ) := by
        filter_upwards [Ioo_mem_nhds hs_ioo.1 hs_ioo.2] with r hr
        simp only [Function.comp_apply, e.left_inv (hmaps (Ioo_subset_Icc_self hr))]
      rw [hev.deriv_eq]
      exact hch hs_ioo_t μ
    have hq_tgt : e (γ s) ∈ e.target := e.map_source (hmaps (Ioo_subset_Icc_self hs_ioo))
    have hsymm_eq : e.symm (e (γ s)) = γ s := e.left_inv (hmaps (Ioo_subset_Icc_self hs_ioo))
    have hpm := pullbackMetric_eq_chart_pullback dev he e.open_target Subset.rfl
      (fun _ _ => rfl) hq_tgt (he₀ t.1) (by rw [hsymm_eq]; exact hs_src₀)
    have hpt := pullbackTimePairing_eq_chart_pullback dev he e.open_target Subset.rfl
      (fun _ _ => rfl) hq_tgt (he₀ t.1) (by rw [hsymm_eq]; exact hs_src₀) v
    dsimp only
    refine ⟨?_, ?_⟩
    · have hquad := pullbackSym2Field4_quad_eq (dev.gChart (e₀ t.1)) ((e₀ t.1) ∘ e.symm) (e (γ s)) v
      simp only [Function.comp_apply, hsymm_eq] at hquad
      rw [hpm, ← hquad, ← hv₀_eq]
      exact hq₀
    · rw [hpt, hsymm_eq, ← hv₀_eq]
      exact ht₀
  filter_upwards [ae_all_iff.mpr hae_F] with s hs hs_ioo
  obtain ⟨t, htF, hs_ball⟩ := mem_iUnion₂.mp (hF_cov (Ioo_subset_Icc_self hs_ioo))
  exact hs ⟨t, htF⟩ hs_ioo hs_ball

/-- Restriction of a `IsFutureCausalSegmentAtlas4` on `[a, b]` to `[c, d] ⊆ [a, b]` (`c ≤ d`). -/
lemma IsFutureCausalSegmentAtlas4.restrict {M : Type*} [TopologicalSpace M]
    {atlas : SmoothOrientedAtlas4 M}
    {gChart : OpenPartialHomeomorph M SpacetimePt4 → Sym2Field4}
    {timeVec : OpenPartialHomeomorph M SpacetimePt4 → SpacetimePt4 → Fin 4 → ℝ}
    {a b c d : ℝ} {γ : ℝ → M}
    (hγ : IsFutureCausalSegmentAtlas4 atlas gChart timeVec a b γ)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    IsFutureCausalSegmentAtlas4 atlas gChart timeVec c d γ where
  le_ab := hcd
  continuousOn := hγ.continuousOn.mono (Icc_subset_Icc hac hdb)
  locally_lipschitz := fun e he s₁ s₂ hcs₁ hs₁₂ hs₂d hmaps =>
    hγ.locally_lipschitz e he s₁ s₂ (le_trans hac hcs₁) hs₁₂ (le_trans hs₂d hdb) hmaps
  ae_future_causal := fun e he => by
    filter_upwards [hγ.ae_future_causal e he] with s hs hs_cd hs_src
    exact hs ⟨lt_of_le_of_lt hac hs_cd.1, lt_of_lt_of_le hs_cd.2 hdb⟩ hs_src

/-- Any compact segment `[a, b]` (`a ≤ b`) of an `IsInextendibleCausalCurveAtlas4` is a
`IsFutureCausalSegmentAtlas4`. -/
lemma IsInextendibleCausalCurveAtlas4.segment {M : Type*} [TopologicalSpace M]
    {atlas : SmoothOrientedAtlas4 M}
    {gChart : OpenPartialHomeomorph M SpacetimePt4 → Sym2Field4}
    {timeVec : OpenPartialHomeomorph M SpacetimePt4 → SpacetimePt4 → Fin 4 → ℝ}
    {γ : ℝ → M}
    (hγ : IsInextendibleCausalCurveAtlas4 atlas gChart timeVec γ)
    {a b : ℝ} (hab : a ≤ b) :
    IsFutureCausalSegmentAtlas4 atlas gChart timeVec a b γ where
  le_ab := hab
  continuousOn := hγ.continuous_γ.continuousOn
  locally_lipschitz := fun e he s₁ s₂ _ hs₁₂ _ hmaps =>
    hγ.locally_lipschitz e he s₁ s₂ hs₁₂ hmaps
  ae_future_causal := fun e he => by
    filter_upwards [hγ.ae_future_causal e he] with s hs _ hs_src using hs hs_src

/-- Concatenation of two future causal segments `γ₁ : [a, b] → M` and `γ₂ : [b, c] → M`
agreeing at `b` (`γ₁ b = γ₂ b`). -/
lemma IsFutureCausalSegmentAtlas4.concat {M : Type*} [TopologicalSpace M]
    {atlas : SmoothOrientedAtlas4 M}
    {gChart : OpenPartialHomeomorph M SpacetimePt4 → Sym2Field4}
    {timeVec : OpenPartialHomeomorph M SpacetimePt4 → SpacetimePt4 → Fin 4 → ℝ}
    {a b c : ℝ} {γ₁ γ₂ : ℝ → M}
    (h₁ : IsFutureCausalSegmentAtlas4 atlas gChart timeVec a b γ₁)
    (h₂ : IsFutureCausalSegmentAtlas4 atlas gChart timeVec b c γ₂)
    (hjoin : γ₁ b = γ₂ b) :
    IsFutureCausalSegmentAtlas4 atlas gChart timeVec a c
      (fun s => if s ≤ b then γ₁ s else γ₂ s) := by
  let γ : ℝ → M := fun s => if s ≤ b then γ₁ s else γ₂ s
  have hγ_eq₁ : EqOn γ γ₁ (Icc a b) := fun s hs => by
    dsimp only [γ]; simp only [hs.2, ↓reduceIte]
  have hγ_eq₂ : EqOn γ γ₂ (Icc b c) := fun s hs => by
    dsimp only [γ]
    split_ifs with hsb
    · rw [le_antisymm hsb hs.1]; exact hjoin
    · rfl
  refine {
    le_ab := le_trans h₁.le_ab h₂.le_ab
    continuousOn := by
      have hu : Icc a c = Icc a b ∪ Icc b c := (Icc_union_Icc_eq_Icc h₁.le_ab h₂.le_ab).symm
      rw [hu]
      exact ContinuousOn.union_of_isClosed (h₁.continuousOn.congr hγ_eq₁)
        (h₂.continuousOn.congr hγ_eq₂) isClosed_Icc isClosed_Icc
    locally_lipschitz := fun e he s₁ s₂ has₁ hs₁₂ hs₂c hmaps => ?_
    ae_future_causal := fun e he => ?_
  }
  · by_cases hs₂b : s₂ ≤ b
    · obtain ⟨K₁, hK₁⟩ := h₁.locally_lipschitz e he s₁ s₂ has₁ hs₁₂ hs₂b
        (fun s hs => by rw [← hγ_eq₁ ⟨le_trans has₁ hs.1, le_trans hs.2 hs₂b⟩]; exact hmaps hs)
      exact ⟨K₁, lipschitzOnWith_congr_eqOn hK₁ fun s hs =>
        congrArg e (hγ_eq₁ ⟨le_trans has₁ hs.1, le_trans hs.2 hs₂b⟩)⟩
    · have hbs₂ : b < s₂ := not_le.mp hs₂b
      by_cases hbs₁ : b ≤ s₁
      · obtain ⟨K₂, hK₂⟩ := h₂.locally_lipschitz e he s₁ s₂ hbs₁ hs₁₂ hs₂c
          (fun s hs => by rw [← hγ_eq₂ ⟨le_trans hbs₁ hs.1, le_trans hs.2 hs₂c⟩]; exact hmaps hs)
        exact ⟨K₂, lipschitzOnWith_congr_eqOn hK₂ fun s hs =>
          congrArg e (hγ_eq₂ ⟨le_trans hbs₁ hs.1, le_trans hs.2 hs₂c⟩)⟩
      · have hs₁b : s₁ < b := not_le.mp hbs₁
        obtain ⟨K₁, hK₁⟩ := h₁.locally_lipschitz e he s₁ b has₁ hs₁b.le le_rfl
          (fun s hs => by rw [← hγ_eq₁ ⟨le_trans has₁ hs.1, hs.2⟩]; exact hmaps ⟨hs.1, le_trans hs.2 hbs₂.le⟩)
        obtain ⟨K₂, hK₂⟩ := h₂.locally_lipschitz e he b s₂ le_rfl hbs₂.le hs₂c
          (fun s hs => by rw [← hγ_eq₂ ⟨hs.1, le_trans hs.2 hs₂c⟩]; exact hmaps ⟨le_trans hs₁b.le hs.1, hs.2⟩)
        have hK₁' : LipschitzOnWith K₁ (e ∘ γ) (Icc s₁ b) :=
          lipschitzOnWith_congr_eqOn hK₁ fun s hs =>
            congrArg e (hγ_eq₁ ⟨le_trans has₁ hs.1, hs.2⟩)
        have hK₂' : LipschitzOnWith K₂ (e ∘ γ) (Icc b s₂) :=
          lipschitzOnWith_congr_eqOn hK₂ fun s hs =>
            congrArg e (hγ_eq₂ ⟨hs.1, le_trans hs.2 hs₂c⟩)
        have hpair : ∀ r₁ ∈ Icc s₁ s₂, ∀ r₂ ∈ Icc s₁ s₂, r₁ ≤ r₂ →
            dist ((e ∘ γ) r₁) ((e ∘ γ) r₂) ≤ ((max K₁ K₂ : ℝ≥0) : ℝ) * dist r₁ r₂ := by
          intro r₁ hr₁ r₂ hr₂ hr₁₂
          by_cases hr₂b : r₂ ≤ b
          · exact le_trans (hK₁'.dist_le_mul r₁ ⟨hr₁.1, le_trans hr₁₂ hr₂b⟩ r₂ ⟨le_trans hr₁.1 hr₁₂, hr₂b⟩)
              (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left K₁ K₂) dist_nonneg)
          · by_cases hbr₁ : b ≤ r₁
            · exact le_trans (hK₂'.dist_le_mul r₁ ⟨hbr₁, hr₁.2⟩ r₂ ⟨le_trans hbr₁ hr₁₂, hr₂.2⟩)
                (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right K₁ K₂) dist_nonneg)
            · have hbr₂ : b < r₂ := not_le.mp hr₂b
              have hr₁b : r₁ < b := not_le.mp hbr₁
              calc dist ((e ∘ γ) r₁) ((e ∘ γ) r₂)
                  ≤ dist ((e ∘ γ) r₁) ((e ∘ γ) b) + dist ((e ∘ γ) b) ((e ∘ γ) r₂) :=
                    dist_triangle _ _ _
                _ ≤ (K₁ : ℝ) * dist r₁ b + (K₂ : ℝ) * dist b r₂ :=
                    add_le_add (hK₁'.dist_le_mul r₁ ⟨hr₁.1, hr₁b.le⟩ b ⟨hs₁b.le, le_rfl⟩)
                      (hK₂'.dist_le_mul b ⟨le_rfl, hbs₂.le⟩ r₂ ⟨hbr₂.le, hr₂.2⟩)
                _ ≤ ((max K₁ K₂ : ℝ≥0) : ℝ) * dist r₁ b + ((max K₁ K₂ : ℝ≥0) : ℝ) * dist b r₂ :=
                    add_le_add
                      (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left K₁ K₂) dist_nonneg)
                      (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right K₁ K₂) dist_nonneg)
                _ = ((max K₁ K₂ : ℝ≥0) : ℝ) * dist r₁ r₂ := by
                    rw [← mul_add, Real.dist_eq, Real.dist_eq, Real.dist_eq,
                      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
                      abs_of_nonpos (by linarith)]
                    ring
        refine ⟨max K₁ K₂, LipschitzOnWith.of_dist_le_mul fun r₁ hr₁ r₂ hr₂ => ?_⟩
        rcases le_total r₁ r₂ with hr₁₂ | hr₂₁
        · exact hpair r₁ hr₁ r₂ hr₂ hr₁₂
        · rw [dist_comm ((e ∘ γ) r₁), dist_comm r₁]
          exact hpair r₂ hr₂ r₁ hr₁ hr₂₁
  · have hne_b : ∀ᵐ s : ℝ ∂volume, s ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [h₁.ae_future_causal e he, h₂.ae_future_causal e he, hne_b] with s hs₁ hs₂ hsb
      hs_ac hs_src
    change (let v : Fin 4 → ℝ := fun μ => deriv (fun r => e (γ r) μ) s
      dotProduct v ((gChart e (e (γ s))).mulVec v) ≤ 0 ∧
      dotProduct v ((gChart e (e (γ s))).mulVec (timeVec e (e (γ s)))) < 0)
    rcases lt_or_gt_of_ne hsb with hlt | hgt
    · have hs_ab : s ∈ Ioo a b := ⟨hs_ac.1, hlt⟩
      have hev : γ =ᶠ[nhds s] γ₁ := by
        filter_upwards [Ioo_mem_nhds hs_ab.1 hs_ab.2] with r hr
        exact hγ_eq₁ (Ioo_subset_Icc_self hr)
      have hsrc₁ : γ₁ s ∈ e.source := by
        have hgs : γ s ∈ e.source := hs_src
        rwa [hγ_eq₁ (Ioo_subset_Icc_self hs_ab)] at hgs
      have hdrv : (fun μ => deriv (fun r => e (γ r) μ) s) =
          (fun μ => deriv (fun r => e (γ₁ r) μ) s) :=
        funext fun μ => (hev.fun_comp fun m => e m μ).deriv_eq
      dsimp only
      rw [hγ_eq₁ (Ioo_subset_Icc_self hs_ab), hdrv]
      exact hs₁ hs_ab hsrc₁
    · have hs_bc : s ∈ Ioo b c := ⟨hgt, hs_ac.2⟩
      have hev : γ =ᶠ[nhds s] γ₂ := by
        filter_upwards [Ioo_mem_nhds hs_bc.1 hs_bc.2] with r hr
        exact hγ_eq₂ (Ioo_subset_Icc_self hr)
      have hsrc₂ : γ₂ s ∈ e.source := by
        have hgs : γ s ∈ e.source := hs_src
        rwa [hγ_eq₂ (Ioo_subset_Icc_self hs_bc)] at hgs
      have hdrv : (fun μ => deriv (fun r => e (γ r) μ) s) =
          (fun μ => deriv (fun r => e (γ₂ r) μ) s) :=
        funext fun μ => (hev.fun_comp fun m => e m μ).deriv_eq
      dsimp only
      rw [hγ_eq₂ (Ioo_subset_Icc_self hs_bc), hdrv]
      exact hs₂ hs_bc hsrc₂

/-- Transitivity of `HasFutureCausalCurve4` via parameter shift and concatenation. -/
lemma HasFutureCausalCurve4.trans {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {p q r : M}
    (h₁ : HasFutureCausalCurve4 dev p q) (h₂ : HasFutureCausalCurve4 dev q r) :
    HasFutureCausalCurve4 dev p r := by
  rcases h₁ with ⟨a₁, b₁, γ₁, hlt₁, hseg₁, hstart₁, hend₁⟩
  rcases h₂ with ⟨a₂, b₂, γ₂, hlt₂, hseg₂, hstart₂, hend₂⟩
  let d : ℝ := b₁ - a₂
  let c : ℝ := b₁ + (b₂ - a₂)
  let γ₂_shift : ℝ → M := fun s => γ₂ (s + (-d))
  have hbc : b₁ < c := by dsimp only [c]; linarith
  have hseg₂_shift :
      IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec b₁ c γ₂_shift := by
    refine {
      le_ab := hbc.le
      continuousOn := hseg₂.continuousOn.comp (continuousOn_id.add continuousOn_const)
        fun s hs => ⟨by dsimp only [d]; linarith [hs.1], by dsimp only [d, c] at hs ⊢; linarith [hs.2]⟩
      locally_lipschitz := fun e he s₁ s₂ hbs₁ hs₁₂ hs₂c hmaps => ?_
      ae_future_causal := fun e he => ?_
    }
    · obtain ⟨K₂, hK₂⟩ := hseg₂.locally_lipschitz e he (s₁ + (-d)) (s₂ + (-d))
        (by dsimp only [d]; linarith) (by linarith) (by dsimp only [d, c] at hs₂c ⊢; linarith)
        (fun u hu => by
          have hu' : u + d ∈ Icc s₁ s₂ := ⟨by linarith [hu.1], by linarith [hu.2]⟩
          simpa only [γ₂_shift, add_neg_cancel_right] using hmaps hu')
      refine ⟨K₂, LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ => ?_⟩
      have hd_eq : dist (u₁ + (-d)) (u₂ + (-d)) = dist u₁ u₂ := by
        simp [Real.dist_eq]
      rw [← hd_eq]
      exact hK₂.dist_le_mul (u₁ + (-d)) ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩
        (u₂ + (-d)) ⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩
    · have hae_tr : ∀ᵐ s : ℝ ∂volume,
          s + (-d) ∈ Ioo a₂ b₂ → γ₂ (s + (-d)) ∈ e.source →
          let v : Fin 4 → ℝ := fun μ => deriv (fun r => e (γ₂ r) μ) (s + (-d))
          dotProduct v ((dev.gChart e (e (γ₂ (s + (-d))))).mulVec v) ≤ 0 ∧
          dotProduct v ((dev.gChart e (e (γ₂ (s + (-d))))).mulVec
            (dev.timeVec e (e (γ₂ (s + (-d)))))) < 0 :=
        (measurePreserving_add_right volume (-d)).quasiMeasurePreserving.ae
          (hseg₂.ae_future_causal e he)
      filter_upwards [hae_tr] with s hs hs_bc hs_src
      have hs_ioo : s + (-d) ∈ Ioo a₂ b₂ :=
        ⟨by dsimp only [d]; linarith [hs_bc.1], by dsimp only [d, c] at hs_bc ⊢; linarith [hs_bc.2]⟩
      have hdrv : ∀ μ : Fin 4,
          deriv (fun u => e (γ₂_shift u) μ) s = deriv (fun u => e (γ₂ u) μ) (s + (-d)) := by
        intro μ
        simpa only [γ₂_shift] using deriv_comp_add_const (fun u => e (γ₂ u) μ) (-d) s
      simpa only [γ₂_shift, hdrv] using hs hs_ioo hs_src
  let γ_cat : ℝ → M := fun s => if s ≤ b₁ then γ₁ s else γ₂_shift s
  refine ⟨a₁, c, γ_cat, lt_trans hlt₁ hbc,
    hseg₁.concat hseg₂_shift (by
      dsimp only [γ₂_shift, d]
      rw [show b₁ + -(b₁ - a₂) = a₂ by ring, hend₁, hstart₂]),
    by dsimp only [γ_cat]; simp only [hlt₁.le, ↓reduceIte, hstart₁],
    by dsimp only [γ_cat]; simp only [not_le_of_gt hbc, ↓reduceIte]; dsimp only [γ₂_shift, c, d];
       rw [show b₁ + (b₂ - a₂) + -(b₁ - a₂) = b₂ by ring, hend₂]⟩

/-- Membership in `inCausalFutureOfSet4 dev S` is preserved by `HasFutureCausalCurve4`. -/
lemma inCausalFutureOfSet4_of_hasFutureCausalCurve4 {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {S : Set M} {p q : M}
    (hp : inCausalFutureOfSet4 dev S p) (hpq : HasFutureCausalCurve4 dev p q) :
    inCausalFutureOfSet4 dev S q := by
  rcases hp with hp_mem | ⟨x, hxS, hxp⟩
  · exact Or.inr ⟨p, hp_mem, hpq⟩
  · exact Or.inr ⟨x, hxS, hxp.trans hpq⟩

/-- Any `C^1` strictly increasing map `φ : ℝ → ℝ` with `0 < deriv φ t` everywhere pulls back
`∀ᵐ s ∂volume, P s` to `∀ᵐ t ∂volume, P (φ t)`. -/
lemma ae_comp_of_contDiff_deriv_pos {φ : ℝ → ℝ}
    (hcd : ContDiff ℝ 1 φ) (hpos : ∀ t : ℝ, 0 < deriv φ t)
    {P : ℝ → Prop} (hP : ∀ᵐ s : ℝ ∂volume, P s) :
    ∀ᵐ t : ℝ ∂volume, P (φ t) := by
  have hdiff : Differentiable ℝ φ := hcd.differentiable (by norm_num)
  have hcont_d : Continuous (deriv φ) := hcd.continuous_deriv le_rfl
  have hmono : StrictMono φ := strictMono_of_deriv_pos hpos
  let N : Set ℝ := {s : ℝ | ¬ P s}
  have hN_zero : volume N = 0 := ae_iff.mp hP
  obtain ⟨N', hN_sub, hN'_meas, hN'_zero⟩ := exists_measurable_superset_of_null hN_zero
  let E : Set ℝ := φ ⁻¹' N'
  have hE_meas : MeasurableSet E := hN'_meas.preimage hcd.continuous.measurable
  have hφE_sub : φ '' E ⊆ N' := image_preimage_subset φ N'
  have hlint_img : ∫⁻ _x in φ '' E, (1 : ℝ≥0∞) =
      ∫⁻ t in E, ENNReal.ofReal |deriv φ t| * 1 :=
    MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul hE_meas
      (fun t _ => (hdiff t).hasDerivAt.hasDerivWithinAt) hmono.injective.injOn (fun _ => 1)
  have hφE_zero : volume (φ '' E) = 0 := measure_mono_null hφE_sub hN'_zero
  have hint_zero : ∫⁻ t in E, ENNReal.ofReal |deriv φ t| = 0 := by
    have h1 : ∫⁻ _x in φ '' E, (1 : ℝ≥0∞) = volume (φ '' E) := setLIntegral_one (φ '' E)
    rw [h1, hφE_zero] at hlint_img
    simpa only [mul_one] using hlint_img.symm
  have hmeas_fn : Measurable (fun t : ℝ => ENNReal.ofReal |deriv φ t|) :=
    ENNReal.continuous_ofReal.measurable.comp (continuous_abs.comp hcont_d).measurable
  have hae_E : ∀ᵐ t : ℝ ∂(volume.restrict E), ENNReal.ofReal |deriv φ t| = 0 :=
    (lintegral_eq_zero_iff hmeas_fn).mp hint_zero
  rw [ae_restrict_iff' hE_meas] at hae_E
  have hE_zero : volume E = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae_E] with t ht htE
    have hzero := ht htE
    have hpos_t : 0 < ENNReal.ofReal |deriv φ t| :=
      ENNReal.ofReal_pos.mpr (abs_pos.mpr (hpos t).ne')
    exact ne_of_gt hpos_t hzero
  have hpre_sub : {t : ℝ | ¬ P (φ t)} ⊆ E := fun t ht => hN_sub ht
  exact ae_iff.mpr (measure_mono_null hpre_sub hE_zero)

/-- Smooth strictly increasing reparameterization `γ ∘ φ` of a `IsFutureCausalSegmentAtlas4`. -/
lemma IsFutureCausalSegmentAtlas4.comp_contDiff_strictMono {M : Type*} [TopologicalSpace M]
    {atlas : SmoothOrientedAtlas4 M}
    {gChart : OpenPartialHomeomorph M SpacetimePt4 → Sym2Field4}
    {timeVec : OpenPartialHomeomorph M SpacetimePt4 → SpacetimePt4 → Fin 4 → ℝ}
    {a b a' b' : ℝ} {γ : ℝ → M} {φ : ℝ → ℝ}
    (hγ : IsFutureCausalSegmentAtlas4 atlas gChart timeVec a b γ)
    (ha'b' : a' ≤ b') (hcd : ContDiff ℝ 1 φ) (hpos : ∀ t : ℝ, 0 < deriv φ t)
    (hφa : φ a' = a) (hφb : φ b' = b) :
    IsFutureCausalSegmentAtlas4 atlas gChart timeVec a' b' (γ ∘ φ) := by
  have hdiff : Differentiable ℝ φ := hcd.differentiable (by norm_num)
  have hmono : StrictMono φ := strictMono_of_deriv_pos hpos
  have hmaps_ab : MapsTo φ (Icc a' b') (Icc a b) := fun t ht =>
    ⟨hφa ▸ hmono.monotone ht.1, hφb ▸ hmono.monotone ht.2⟩
  refine {
    le_ab := ha'b'
    continuousOn := hγ.continuousOn.comp hcd.continuous.continuousOn hmaps_ab
    locally_lipschitz := fun e he s₁ s₂ has₁ hs₁₂ hs₂b hmaps => ?_
    ae_future_causal := fun e he => ?_
  }
  · obtain ⟨K_γ, hK_γ⟩ := hγ.locally_lipschitz e he (φ s₁) (φ s₂)
      (hφa ▸ hmono.monotone has₁) (hmono.monotone hs₁₂) (hφb ▸ hmono.monotone hs₂b)
      (fun u hu => by
        -- By IVT, `u = φ t` for some `t ∈ Icc s₁ s₂`.
        have hivt : Icc (φ s₁) (φ s₂) ⊆ φ '' Icc s₁ s₂ :=
          intermediate_value_Icc hs₁₂ hcd.continuous.continuousOn
        rcases hivt hu with ⟨t, ht, rfl⟩
        exact hmaps ht)
    obtain ⟨K_φ, hK_φ⟩ :=
      (hcd.contDiffOn (s := Icc s₁ s₂)).exists_lipschitzOnWith (by norm_num)
        (convex_Icc s₁ s₂) isCompact_Icc
    refine ⟨K_γ * K_φ, ?_⟩
    exact hK_γ.comp hK_φ fun t ht => ⟨hmono.monotone ht.1, hmono.monotone ht.2⟩
  · -- Gather a.e. differentiability of `e ∘ γ` on all rational subintervals mapping into `e.source`.
    let Q_pairs : Set (ℚ × ℚ) :=
      {p : ℚ × ℚ | a < (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) < b ∧
        MapsTo γ (Icc (p.1 : ℝ) (p.2 : ℝ)) e.source}
    have : Countable Q_pairs := (Set.to_countable Q_pairs).to_subtype
    have hQ_diff : ∀ p : Q_pairs, ∀ᵐ s : ℝ ∂volume,
        s ∈ Ioo (p.1.1 : ℝ) (p.1.2 : ℝ) →
        ∀ μ : Fin 4, DifferentiableAt ℝ (fun r => e (γ r) μ) s := by
      intro p
      obtain ⟨K_p, hK_p⟩ := hγ.locally_lipschitz e he (p.1.1 : ℝ) (p.1.2 : ℝ)
        p.2.1.le p.2.2.1 p.2.2.2.1.le p.2.2.2.2
      filter_upwards [(lipschitzOnWith_spacetimePt4_ftc p.2.2.1 hK_p).1] with s hs hs_mem μ
      exact (hs hs_mem).2 μ |>.1
    have hae_s : ∀ᵐ s : ℝ ∂volume,
        (s ∈ Ioo a b → γ s ∈ e.source →
          let v : Fin 4 → ℝ := fun μ => deriv (fun r => e (γ r) μ) s
          dotProduct v ((gChart e (e (γ s))).mulVec v) ≤ 0 ∧
          dotProduct v ((gChart e (e (γ s))).mulVec (timeVec e (e (γ s)))) < 0) ∧
        (∀ p : Q_pairs, s ∈ Ioo (p.1.1 : ℝ) (p.1.2 : ℝ) →
          ∀ μ : Fin 4, DifferentiableAt ℝ (fun r => e (γ r) μ) s) :=
      (hγ.ae_future_causal e he).and (ae_all_iff.mpr hQ_diff)
    filter_upwards [ae_comp_of_contDiff_deriv_pos hcd hpos hae_s] with t ht ht_ioo ht_src
    have hφt_ioo : φ t ∈ Ioo a b := ⟨hφa ▸ hmono ht_ioo.1, hφb ▸ hmono ht_ioo.2⟩
    obtain ⟨hq_cas, ht_cas⟩ := ht.1 hφt_ioo ht_src
    -- Find a rational interval `(q₁, q₂) ⊆ Ioo a b` around `φ t` inside `γ ⁻¹' e.source`.
    have hV_nhds : Icc a b ∩ γ ⁻¹' e.source ∈ nhdsWithin (φ t) (Icc a b) :=
      inter_mem self_mem_nhdsWithin
        ((hγ.continuousOn (φ t) (Ioo_subset_Icc_self hφt_ioo)).eventually
          (e.open_source.mem_nhds ht_src))
    rw [Metric.mem_nhdsWithin_iff] at hV_nhds
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hV_nhds
    obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ :=
      exists_rat_btwn (max_lt hφt_ioo.1 (by linarith) : max a (φ t - δ / 2) < φ t)
    obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ :=
      exists_rat_btwn (lt_min hφt_ioo.2 (by linarith) : φ t < min b (φ t + δ / 2))
    have hqp : (q₁, q₂) ∈ Q_pairs := by
      refine ⟨lt_of_le_of_lt (le_max_left _ _) hq₁_gt, (lt_trans hq₁_lt hq₂_gt).le,
        lt_of_lt_of_le hq₂_lt (min_le_left _ _), fun r hr => ?_⟩
      have hr_ab : r ∈ Icc a b :=
        ⟨le_trans (le_max_left _ _) (le_trans hq₁_gt.le hr.1),
          le_trans hr.2 (le_trans hq₂_lt.le (min_le_left _ _))⟩
      have hr_ball : r ∈ Metric.ball (φ t) δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 : φ t - δ / 2 < (q₁ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq₁_gt
        have h2 : (q₂ : ℝ) < φ t + δ / 2 := lt_of_lt_of_le hq₂_lt (min_le_right _ _)
        exact ⟨by linarith [hr.1, h1, hδ_pos], by linarith [hr.2, h2, hδ_pos]⟩
      exact (hδ_sub ⟨hr_ball, hr_ab⟩).2
    have hdiff_μ := ht.2 ⟨(q₁, q₂), hqp⟩ ⟨hq₁_lt, hq₂_gt⟩
    have hdrv : (fun μ : Fin 4 => deriv (fun r => e (γ (φ r)) μ) t) =
        (deriv φ t) • (fun μ : Fin 4 => deriv (fun s => e (γ s) μ) (φ t)) := by
      funext μ
      have hc := ((hdiff_μ μ).hasDerivAt.scomp t (hdiff t).hasDerivAt).deriv
      simpa only [Function.comp_def, Pi.smul_apply, smul_eq_mul] using hc
    dsimp only [Function.comp_apply]
    rw [hdrv]
    have hc_pos : 0 < deriv φ t := hpos t
    refine ⟨?_, ?_⟩
    · rw [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hc_pos.le
        (mul_nonpos_of_nonneg_of_nonpos hc_pos.le hq_cas)
    · rw [smul_dotProduct, smul_eq_mul]
      exact mul_neg_of_pos_of_neg hc_pos ht_cas

/-- Any `C^1` curve `γ : ℝ → M` mapping `[a, b]` (`a ≤ b`) into a compatible chart `e` where `e ∘ γ`
is `C^1` with everywhere future-directed causal velocity is a `IsFutureCausalSegmentAtlas4`. -/
lemma isFutureCausalSegment_of_c1_compatible {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {e : OpenPartialHomeomorph M SpacetimePt4}
    (he : IsCompatibleOrientedChart4 dev.atlas e)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → M}
    (hmaps : MapsTo γ (Icc a b) e.source)
    (hcd : ContDiffOn ℝ 1 (e ∘ γ) (Icc a b))
    (hcas : ∀ s ∈ Ioo a b,
      let v : Fin 4 → ℝ := fun α => deriv (fun r => e (γ r) α) s
      dotProduct v ((dev.pullbackMetric e.symm (e (γ s))).mulVec v) ≤ 0 ∧
      dev.pullbackTimePairing e.symm (e (γ s)) v < 0) :
    IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec a b γ := by
  obtain ⟨K, hK⟩ := hcd.exists_lipschitzOnWith (by norm_num) (convex_Icc a b) isCompact_Icc
  exact isFutureCausalSegment_of_compatible_chart dev he hab hmaps hK
    (Eventually.of_forall hcas)

/-! ## Section 2. Unit Future Observer, Good Chart Balls, Inextendible Curves, and `Σ` Acausality -/

/-- Global unit future-directed timelike vector field `W_obs` on `(M, dev)` in chart `e`,
normalized from `dev.timeVec e x` so that `g(W_obs, W_obs) = -1`. -/
def devUnitTimeVec4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) (e : OpenPartialHomeomorph M SpacetimePt4)
    (x : SpacetimePt4) : Fin 4 → ℝ :=
  (Real.sqrt (- dotProduct (dev.timeVec e x) ((dev.gChart e x).mulVec (dev.timeVec e x))))⁻¹ •
    dev.timeVec e x

/-- Smoothness, unit timelike normalization, contravariant transformation law, and causal-pairing
equivalence of `devUnitTimeVec4`. -/
lemma devUnitTimeVec4_props {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) :
    (∀ e ∈ dev.atlas.charts, ∀ μ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => devUnitTimeVec4 dev e x μ) e.target) ∧
    (∀ e ∈ dev.atlas.charts, ∀ x ∈ e.target,
      dotProduct (devUnitTimeVec4 dev e x) ((dev.gChart e x).mulVec (devUnitTimeVec4 dev e x)) = -1) ∧
    (∀ e₁ ∈ dev.atlas.charts, ∀ e₂ ∈ dev.atlas.charts,
      ∀ x ∈ e₁.symm ⁻¹' e₂.source ∩ e₁.target, ∀ μ : Fin 4,
        devUnitTimeVec4 dev e₂ (e₂ (e₁.symm x)) μ =
          ∑ α : Fin 4, pderivE4 α (fun y => e₂ (e₁.symm y) μ) x * devUnitTimeVec4 dev e₁ x α) ∧
    (∀ e ∈ dev.atlas.charts, ∀ x ∈ e.target, ∀ v : Fin 4 → ℝ,
      dotProduct v ((dev.gChart e x).mulVec (devUnitTimeVec4 dev e x)) < 0 ↔
      dotProduct v ((dev.gChart e x).mulVec (dev.timeVec e x)) < 0) := by
  have hpos_neg : ∀ e ∈ dev.atlas.charts, ∀ x ∈ e.target,
      0 < - dotProduct (dev.timeVec e x) ((dev.gChart e x).mulVec (dev.timeVec e x)) :=
    fun e he x hx => neg_pos.mpr (dev.timelike_timeVec e he x hx)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he μ
    let q : SpacetimePt4 → ℝ := fun x =>
      - ∑ α : Fin 4, dev.timeVec e x α * ∑ β : Fin 4, dev.gChart e x α β * dev.timeVec e x β
    have hq_eq : ∀ x, q x =
        - dotProduct (dev.timeVec e x) ((dev.gChart e x).mulVec (dev.timeVec e x)) := by
      intro x; rfl
    have hq_cd : ContDiffOn ℝ (⊤ : ℕ∞) q e.target :=
      (ContDiffOn.sum fun α _ =>
        (dev.smooth_timeVec e he α).mul
          (ContDiffOn.sum fun β _ =>
            (dev.smooth_g e he α β).mul (dev.smooth_timeVec e he β))).neg
    have hsqrt_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (Real.sqrt (q x))⁻¹) e.target := by
      intro x hx
      have hqx_pos : 0 < q x := by rw [hq_eq]; exact hpos_neg e he x hx
      have hsqrt_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => Real.sqrt (q y)) x :=
        (Real.contDiffAt_sqrt hqx_pos.ne').comp x
          ((hq_cd x hx).contDiffAt (e.open_target.mem_nhds hx))
      exact (hsqrt_at.inv (Real.sqrt_pos.mpr hqx_pos).ne').contDiffWithinAt
    exact hsqrt_cd.mul (dev.smooth_timeVec e he μ)
  · intro e he x hx
    have hpos := hpos_neg e he x hx
    have hsq_pos : 0 < Real.sqrt (- dotProduct (dev.timeVec e x)
        ((dev.gChart e x).mulVec (dev.timeVec e x))) := Real.sqrt_pos.mpr hpos
    dsimp only [devUnitTimeVec4]
    rw [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    set S := - dotProduct (dev.timeVec e x) ((dev.gChart e x).mulVec (dev.timeVec e x))
    have hss : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hpos.le
    have hdot : dotProduct (dev.timeVec e x) ((dev.gChart e x).mulVec (dev.timeVec e x)) = -S := by
      dsimp only [S]; ring
    rw [hdot]
    calc (Real.sqrt S)⁻¹ * ((Real.sqrt S)⁻¹ * (-S))
        = - ((Real.sqrt S * Real.sqrt S)⁻¹ * S) := by rw [mul_inv]; ring
      _ = -1 := by rw [hss, inv_mul_cancel₀ hpos.ne']
  · intro e₁ he₁ e₂ he₂ x hx μ
    have hx₁ : x ∈ e₁.target := hx.2
    have hx₂ : e₂ (e₁.symm x) ∈ e₂.target := e₂.map_source hx.1
    -- The scalar `g(timeVec, timeVec)` is invariant across `e₁` and `e₂` by `transform_g` and `transform_timeVec`.
    have hinv_norm :
        dotProduct (dev.timeVec e₂ (e₂ (e₁.symm x)))
          ((dev.gChart e₂ (e₂ (e₁.symm x))).mulVec (dev.timeVec e₂ (e₂ (e₁.symm x)))) =
        dotProduct (dev.timeVec e₁ x) ((dev.gChart e₁ x).mulVec (dev.timeVec e₁ x)) := by
      have htv : dev.timeVec e₂ (e₂ (e₁.symm x)) =
          (jacMatrix4 (e₂ ∘ e₁.symm) x).mulVec (dev.timeVec e₁ x) := by
        funext ν
        rw [dev.transform_timeVec e₁ he₁ e₂ he₂ x hx ν]
        rfl
      have hg_eq : dev.gChart e₁ x =
          pullbackSym2Field4 (dev.gChart e₂) (e₂ ∘ e₁.symm) x := by
        ext α β
        exact dev.transform_g e₁ he₁ e₂ he₂ x hx α β
      rw [htv, hg_eq]
      exact pullbackSym2Field4_quad_eq (dev.gChart e₂) (e₂ ∘ e₁.symm) x (dev.timeVec e₁ x)
    dsimp only [devUnitTimeVec4, Pi.smul_apply, smul_eq_mul]
    rw [hinv_norm, dev.transform_timeVec e₁ he₁ e₂ he₂ x hx μ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => by ring
  · intro e he x hx v
    have hpos := inv_pos.mpr (Real.sqrt_pos.mpr (hpos_neg e he x hx))
    dsimp only [devUnitTimeVec4]
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    exact ⟨fun h => by nlinarith [hpos], mul_neg_of_pos_of_neg hpos⟩

/-- Coercivity of `unitObserverMetric4` and orthogonal-projection square-root map at a Lorentzian
point `(g4, x₀, u₀)` (`g4 x₀ (u₀, u₀) = -1`):
1. `2 c₀² ‖v‖² ≤ v ⬝ᵥ G_{u₀} v` for some `c₀ > 0`;
2. every future-causal vector `v` (`g₀(v, v) ≤ 0`, `g₀(v, u₀) ≤ 0`) satisfies
   `c₀ ‖v‖ ≤ - dotProduct v (g₀.mulVec u₀)`;
3. there exists a linear map `L_orth : SpacetimePt4 →L[ℝ] SpacetimePt4` such that for all
   `v : SpacetimePt4`,
   `‖L_orth v‖ ^ 2 = dotProduct (fun μ => v μ) (g₀.mulVec (fun μ => v μ)) +
     (dotProduct (fun μ => v μ) (g₀.mulVec u₀)) ^ 2`. -/
lemma lorentzian_observer_cone_and_orthProj {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {x₀ : SpacetimePt4} (hx₀ : x₀ ∈ U)
    {u₀ : Fin 4 → ℝ} (hunit : dotProduct u₀ ((g4 x₀).mulVec u₀) = -1) :
    ∃ (c₀ : ℝ) (L_orth : SpacetimePt4 →L[ℝ] SpacetimePt4),
      0 < c₀ ∧
      (∀ v : SpacetimePt4,
        2 * c₀ ^ 2 * ‖v‖ ^ 2 ≤
          dotProduct (fun μ => v μ) ((unitObserverMetric4 g4 x₀ u₀).mulVec (fun μ => v μ))) ∧
      (∀ v : SpacetimePt4,
        dotProduct (fun μ => v μ) ((g4 x₀).mulVec (fun μ => v μ)) ≤ 0 →
        dotProduct (fun μ => v μ) ((g4 x₀).mulVec u₀) ≤ 0 →
        c₀ * ‖v‖ ≤ - dotProduct (fun μ => v μ) ((g4 x₀).mulVec u₀)) ∧
      (∀ v : SpacetimePt4,
        ‖L_orth v‖ ^ 2 =
          dotProduct (fun μ => v μ) ((g4 x₀).mulVec (fun μ => v μ)) +
            (dotProduct (fun μ => v μ) ((g4 x₀).mulVec u₀)) ^ 2) := by
  have hG_pos : (unitObserverMetric4 g4 x₀ u₀).PosDef :=
    (unitObserverMetric4_posDef hlor hx₀ hunit).1
  have hsym : (g4 x₀).IsSymm := hlor.symm x₀ hx₀
  obtain ⟨R_mat, hR_eq, _⟩ := posDef_exists_mul_transpose_self4 hG_pos
  -- 1. Coercivity on the compact unit sphere `Metric.sphere (0 : SpacetimePt4) 1`.
  let S1 : Set SpacetimePt4 := Metric.sphere (0 : SpacetimePt4) 1
  have hS1_comp : IsCompact S1 := isCompact_sphere 0 1
  have hS1_ne : S1.Nonempty := ⟨basisE4 0, by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp [basisE4]⟩
  let qG : SpacetimePt4 → ℝ := fun v =>
    dotProduct (fun μ => v μ) ((unitObserverMetric4 g4 x₀ u₀).mulVec (fun μ => v μ))
  have hqG_cont : Continuous qG := by
    dsimp only [qG, dotProduct, Matrix.mulVec]
    exact continuous_finsetSum _ fun μ _ =>
      ((EuclideanSpace.proj μ : SpacetimePt4 →L[ℝ] ℝ).continuous.mul
        (continuous_finsetSum _ fun ν _ =>
          continuous_const.mul (EuclideanSpace.proj ν : SpacetimePt4 →L[ℝ] ℝ).continuous))
  obtain ⟨v_min, hv_min_S1, hv_min_le⟩ := hS1_comp.exists_isMinOn hS1_ne hqG_cont.continuousOn
  have hv_min_norm : ‖v_min‖ = 1 := by simpa [S1] using hv_min_S1
  have hv_min_ne : (fun μ => v_min μ) ≠ 0 := by
    intro h0
    have hn : ‖v_min‖ = 0 := by
      rw [EuclideanSpace.norm_eq]
      have hs : (∑ i : Fin 4, ‖v_min i‖ ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hi : v_min i = 0 := congrFun h0 i
        rw [hi]; simp
      rw [hs, Real.sqrt_zero]
    linarith [hv_min_norm, hn]
  have hqG_pos_min : 0 < qG v_min := by
    simpa [qG] using hG_pos.dotProduct_mulVec_pos hv_min_ne
  let c₀ : ℝ := Real.sqrt (qG v_min / 2)
  have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr (half_pos hqG_pos_min)
  have hc₀_sq : 2 * c₀ ^ 2 = qG v_min := by
    dsimp only [c₀]
    rw [Real.sq_sqrt (half_pos hqG_pos_min).le]
    ring
  have hcoerc : ∀ v : SpacetimePt4, 2 * c₀ ^ 2 * ‖v‖ ^ 2 ≤ qG v := by
    intro v
    by_cases hv0 : ‖v‖ = 0
    · have hv_zero : v = 0 := norm_eq_zero.mp hv0
      subst hv_zero
      dsimp only [qG, dotProduct, Matrix.mulVec]
      simp
    · have hn_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      let w : SpacetimePt4 := ‖v‖⁻¹ • v
      have hw_S1 : w ∈ S1 := by
        simp [S1, w, norm_smul, inv_mul_cancel₀ hv0]
      have hmin_w : qG v_min ≤ qG w := hv_min_le hw_S1
      have hqG_w : qG w = ‖v‖⁻¹ ^ 2 * qG v := by
        dsimp only [qG, w]
        have hfn : (fun μ => (‖v‖⁻¹ • v) μ) = ‖v‖⁻¹ • (fun μ => v μ) := rfl
        rw [hfn, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring
      rw [hc₀_sq]
      have hm := mul_le_mul_of_nonneg_right hmin_w (sq_nonneg ‖v‖)
      rw [hqG_w] at hm
      have hcancel : ‖v‖⁻¹ ^ 2 * qG v * ‖v‖ ^ 2 = qG v := by
        field_simp [hv0]
      rwa [hcancel] at hm
  -- 2. Cone lower bound `c₀ ‖v‖ ≤ - g₀(v, u₀)`.
  have hG_expand : ∀ w : Fin 4 → ℝ,
      dotProduct w ((unitObserverMetric4 g4 x₀ u₀).mulVec w) =
        dotProduct w ((g4 x₀).mulVec w) + 2 * (dotProduct w ((g4 x₀).mulVec u₀)) ^ 2 := by
    intro w
    let cov : Fin 4 → ℝ := (g4 x₀).mulVec u₀
    have hcov : ∀ μ, unitObserverCovec4 g4 x₀ u₀ μ = cov μ := fun _ => rfl
    change dotProduct w ((unitObserverMetric4 g4 x₀ u₀).mulVec w) =
      dotProduct w ((g4 x₀).mulVec w) + 2 * (dotProduct w cov) ^ 2
    dsimp only [unitObserverMetric4, dotProduct, Matrix.mulVec, Matrix.of_apply]
    simp_rw [hcov]
    simp only [Fin.sum_univ_four]
    ring
  have hcone : ∀ v : SpacetimePt4,
      dotProduct (fun μ => v μ) ((g4 x₀).mulVec (fun μ => v μ)) ≤ 0 →
      dotProduct (fun μ => v μ) ((g4 x₀).mulVec u₀) ≤ 0 →
      c₀ * ‖v‖ ≤ - dotProduct (fun μ => v μ) ((g4 x₀).mulVec u₀) := by
    intro v hgv htu
    have h1 := hcoerc v
    dsimp only [qG] at h1
    rw [hG_expand] at h1
    have hsq_le : c₀ ^ 2 * ‖v‖ ^ 2 ≤ (- dotProduct (fun μ => v μ) ((g4 x₀).mulVec u₀)) ^ 2 := by
      nlinarith [h1, hgv]
    have hnn_l : 0 ≤ c₀ * ‖v‖ := mul_nonneg hc₀_pos.le (norm_nonneg v)
    have hnn_r : 0 ≤ - dotProduct (fun μ => v μ) ((g4 x₀).mulVec u₀) := neg_nonneg.mpr htu
    nlinarith [hsq_le, hnn_l, hnn_r]
  -- 3. Orthogonal projection linear map `L_orth v = R_matᵀ (v + g₀(v, u₀) u₀)`.
  let l_lin : SpacetimePt4 →ₗ[ℝ] SpacetimePt4 :=
    { toFun := fun v =>
        let fv : Fin 4 → ℝ := fun μ => v μ
        let alpha : ℝ := dotProduct fv ((g4 x₀).mulVec u₀)
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm (R_matᵀ.mulVec (fv + alpha • u₀))
      map_add' := fun v₁ v₂ => by
        ext μ
        change (R_matᵀ.mulVec ((fun i => v₁ i + v₂ i) +
            (dotProduct (fun i => v₁ i + v₂ i) ((g4 x₀).mulVec u₀)) • u₀)) μ =
          (R_matᵀ.mulVec ((fun i => v₁ i) + (dotProduct (fun i => v₁ i) ((g4 x₀).mulVec u₀)) • u₀)) μ +
          (R_matᵀ.mulVec ((fun i => v₂ i) + (dotProduct (fun i => v₂ i) ((g4 x₀).mulVec u₀)) • u₀)) μ
        have hadd_f : (fun i => v₁ i + v₂ i) = (fun i => v₁ i) + (fun i => v₂ i) := rfl
        rw [hadd_f, add_dotProduct, add_smul]
        have hmid : (fun i => v₁ i) + (fun i => v₂ i) +
            (dotProduct (fun i => v₁ i) ((g4 x₀).mulVec u₀) • u₀ +
              dotProduct (fun i => v₂ i) ((g4 x₀).mulVec u₀) • u₀) =
            ((fun i => v₁ i) + dotProduct (fun i => v₁ i) ((g4 x₀).mulVec u₀) • u₀) +
            ((fun i => v₂ i) + dotProduct (fun i => v₂ i) ((g4 x₀).mulVec u₀) • u₀) := by
          ext i; simp only [Pi.add_apply]; ring
        rw [hmid, Matrix.mulVec_add, Pi.add_apply]
      map_smul' := fun c v => by
        ext μ
        change (R_matᵀ.mulVec ((fun i => c * v i) +
            (dotProduct (fun i => c * v i) ((g4 x₀).mulVec u₀)) • u₀)) μ =
          c * (R_matᵀ.mulVec ((fun i => v i) +
            (dotProduct (fun i => v i) ((g4 x₀).mulVec u₀)) • u₀)) μ
        have hsm_f : (fun i => c * v i) = c • (fun i => v i) := rfl
        rw [hsm_f, smul_dotProduct, smul_eq_mul, mul_smul, ← smul_add, Matrix.mulVec_smul,
          Pi.smul_apply, smul_eq_mul] }
  let L_orth : SpacetimePt4 →L[ℝ] SpacetimePt4 := l_lin.toContinuousLinearMap
  refine ⟨c₀, L_orth, hc₀_pos, hcoerc, hcone, fun v => ?_⟩
  let fv : Fin 4 → ℝ := fun μ => v μ
  let alpha : ℝ := dotProduct fv ((g4 x₀).mulVec u₀)
  let vp : Fin 4 → ℝ := fv + alpha • u₀
  have hL_norm : ‖L_orth v‖ ^ 2 = dotProduct (R_matᵀ.mulVec vp) (R_matᵀ.mulVec vp) := by
    rw [EuclideanSpace.norm_sq_eq]
    change ∑ μ : Fin 4, ‖(R_matᵀ.mulVec vp) μ‖ ^ 2 =
      ∑ μ : Fin 4, (R_matᵀ.mulVec vp) μ * (R_matᵀ.mulVec vp) μ
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  have hR_quad :
      dotProduct (R_matᵀ.mulVec vp) (R_matᵀ.mulVec vp) =
        dotProduct vp ((unitObserverMetric4 g4 x₀ u₀).mulVec vp) := by
    rw [hR_eq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      dotProduct_comm]
  have hvp_orth : dotProduct vp ((g4 x₀).mulVec u₀) = 0 := by
    dsimp only [vp]
    rw [add_dotProduct, smul_dotProduct, hunit, smul_eq_mul]
    dsimp only [alpha]; ring
  have hsym_bilin : dotProduct u₀ ((g4 x₀).mulVec fv) = alpha := by
    dsimp only [alpha]
    rw [Matrix.dotProduct_mulVec]
    conv_lhs => rw [← hsym.eq]
    rw [Matrix.vecMul_transpose, dotProduct_comm]
  have hvp_g : dotProduct vp ((g4 x₀).mulVec vp) =
      dotProduct fv ((g4 x₀).mulVec fv) + alpha ^ 2 := by
    dsimp only [vp]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
      dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct, hsym_bilin, hunit]
    simp only [smul_eq_mul]
    dsimp only [alpha]; ring
  rw [hL_norm, hR_quad, hG_expand, hvp_orth]
  linarith [hvp_g]

/-- Structure packaging a local "good timelike chart ball" around a point of `(M, dev)`:
an atlas chart `e ∈ dev.atlas.charts`, center `x₀ ∈ e.target`, radius `r > 0` with
`closedBall x₀ (4 * r) ⊆ e.target`, constant unit Euclidean vector `v₀` strictly future-timelike
everywhere on `closedBall x₀ (4 * r)`, and positive cone constant `c₀ > 0` such that the linear
time functional `τ(w) = - dotProduct w ((gChart e x₀).mulVec (devUnitTimeVec4 dev e x₀))` satisfies
`c₀ * ‖w‖ ≤ τ(w)` for every future-causal vector `w` at every `x ∈ closedBall x₀ (4 * r)`. -/
structure GoodTimelikeChartBall4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) where
  e : OpenPartialHomeomorph M SpacetimePt4
  he : e ∈ dev.atlas.charts
  x₀ : SpacetimePt4
  r : ℝ
  hr_pos : 0 < r
  hball_sub : Metric.closedBall x₀ (4 * r) ⊆ e.target
  v₀ : SpacetimePt4
  hv₀_norm : ‖v₀‖ = 1
  hv₀_timelike :
    ∀ x ∈ Metric.closedBall x₀ (4 * r),
      dotProduct (fun μ => v₀ μ) ((dev.gChart e x).mulVec (fun μ => v₀ μ)) < 0 ∧
      dotProduct (fun μ => v₀ μ) ((dev.gChart e x).mulVec (dev.timeVec e x)) < 0
  c₀ : ℝ
  hc₀_pos : 0 < c₀
  timeCovec : SpacetimePt4 →L[ℝ] ℝ
  htimeCovec_apply :
    ∀ w : SpacetimePt4,
      timeCovec w =
        - dotProduct (fun μ => w μ) ((dev.gChart e x₀).mulVec (devUnitTimeVec4 dev e x₀))
  hcone_lower :
    ∀ x ∈ Metric.closedBall x₀ (4 * r), ∀ w : SpacetimePt4,
      dotProduct (fun μ => w μ) ((dev.gChart e x).mulVec (fun μ => w μ)) ≤ 0 →
      dotProduct (fun μ => w μ) ((dev.gChart e x).mulVec (dev.timeVec e x)) ≤ 0 →
      c₀ * ‖w‖ ≤ timeCovec w

/-- Around every point `p ∈ M` there exists a `GoodTimelikeChartBall4 dev` centered at `x₀ = e p`. -/
lemma exists_goodTimelikeChartBall4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) (p : M) :
    ∃ B : GoodTimelikeChartBall4 dev, p ∈ B.e.source ∧ B.x₀ = B.e p := by
  obtain ⟨e, he, hp_src⟩ := dev.atlas.covers p
  let x₀ : SpacetimePt4 := e p
  have hx₀_tgt : x₀ ∈ e.target := e.map_source hp_src
  obtain ⟨hW_cd, hW_unit, _, hW_sign⟩ := devUnitTimeVec4_props dev
  have hlor : IsLorentzianMetric4 (dev.gChart e) e.target := (dev.vacuum_g e he).lorentzian
  let u₀ : Fin 4 → ℝ := devUnitTimeVec4 dev e x₀
  have hu₀_unit : dotProduct u₀ ((dev.gChart e x₀).mulVec u₀) = -1 := hW_unit e he x₀ hx₀_tgt
  obtain ⟨c_raw, _, hc_raw_pos, _, hcone_x₀, _⟩ :=
    lorentzian_observer_cone_and_orthProj hlor hx₀_tgt hu₀_unit
  -- Unit Euclidean vector `v₀` proportional to `u₀`.
  let u₀_pt : SpacetimePt4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm u₀
  have hu₀_ne : ‖u₀_pt‖ ≠ 0 := by
    intro h0
    have hpt0 : u₀_pt = 0 := norm_eq_zero.mp h0
    have hfn0 : u₀ = 0 := by ext μ; exact congrArg (fun q : SpacetimePt4 => q μ) hpt0
    rw [hfn0] at hu₀_unit
    simp at hu₀_unit
  have hu₀_norm_pos : 0 < ‖u₀_pt‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu₀_ne)
  let v₀ : SpacetimePt4 := ‖u₀_pt‖⁻¹ • u₀_pt
  have hv₀_norm : ‖v₀‖ = 1 := by
    simp [v₀, norm_smul, inv_mul_cancel₀ hu₀_ne]
  have hv₀_tl_x₀ :
      dotProduct (fun μ => v₀ μ) ((dev.gChart e x₀).mulVec (fun μ => v₀ μ)) < 0 ∧
      dotProduct (fun μ => v₀ μ) ((dev.gChart e x₀).mulVec (dev.timeVec e x₀)) < 0 := by
    have hfn : (fun μ => v₀ μ) = ‖u₀_pt‖⁻¹ • u₀ := rfl
    have h1 : dotProduct (fun μ => v₀ μ) ((dev.gChart e x₀).mulVec (fun μ => v₀ μ)) =
        -(‖u₀_pt‖⁻¹ ^ 2) := by
      rw [hfn, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, hu₀_unit,
        smul_eq_mul, smul_eq_mul]
      ring
    refine ⟨by rw [h1]; exact neg_lt_zero.mpr (sq_pos_of_pos (inv_pos.mpr hu₀_norm_pos)), ?_⟩
    rw [← hW_sign e he x₀ hx₀_tgt]
    change dotProduct (‖u₀_pt‖⁻¹ • u₀) ((dev.gChart e x₀).mulVec u₀) < 0
    rw [smul_dotProduct, hu₀_unit, smul_eq_mul, mul_neg_one]
    exact neg_lt_zero.mpr (inv_pos.mpr hu₀_norm_pos)
  -- Linear time functional `τ(w) = - dotProduct w ((gChart e x₀).mulVec u₀)`.
  let τ_lin : SpacetimePt4 →ₗ[ℝ] ℝ :=
    { toFun := fun w => - dotProduct (fun μ => w μ) ((dev.gChart e x₀).mulVec u₀)
      map_add' := fun w₁ w₂ => by
        change - dotProduct ((fun μ => w₁ μ) + (fun μ => w₂ μ)) ((dev.gChart e x₀).mulVec u₀) = _
        rw [add_dotProduct]; ring
      map_smul' := fun a w => by
        change - dotProduct (a • (fun μ => w μ)) ((dev.gChart e x₀).mulVec u₀) = _
        rw [smul_dotProduct, smul_eq_mul]; simp only [RingHom.id_apply]; ring }
  let τ_clm : SpacetimePt4 →L[ℝ] ℝ := τ_lin.toContinuousLinearMap
  -- Choose a small radius `r > 0` where `v₀` stays future-timelike and the `x`-cone stays inside `τ ≥ (c_raw / 2) ‖w‖`.
  -- By compactness of the unit sphere `S1`, if no small `r` gave `τ ≥ (c_raw / 2) ‖w‖`, a sequence `(x_n, w_n)`
  -- (`x_n → x₀`, `‖w_n‖ = 1`) would converge on `S1` to `w_*` with `g_{x₀}(w_*, w_*) ≤ 0`, `g_{x₀}(w_*, T_{x₀}) ≤ 0`,
  -- and `τ(w_*) ≤ c_raw / 2`, contradicting `τ(w_*) ≥ c_raw`!
  obtain ⟨r_tgt, hrtgt_pos, hrtgt_sub⟩ := Metric.isOpen_iff.mp e.open_target x₀ hx₀_tgt
  have hg_cont : ∀ α β, ContinuousOn (fun x => dev.gChart e x α β) e.target :=
    fun α β => (dev.smooth_g e he α β).continuousOn
  have hT_cont : ∀ α, ContinuousOn (fun x => dev.timeVec e x α) e.target :=
    fun α => (dev.smooth_timeVec e he α).continuousOn
  have hv₀_cont_1 : ContinuousAt
      (fun x => dotProduct (fun μ => v₀ μ) ((dev.gChart e x).mulVec (fun μ => v₀ μ))) x₀ := by
    dsimp only [dotProduct, Matrix.mulVec]
    exact tendsto_finsetSum _ fun α _ =>
      tendsto_const_nhds.mul (tendsto_finsetSum _ fun β _ =>
        ((hg_cont α β).continuousAt (e.open_target.mem_nhds hx₀_tgt)).mul tendsto_const_nhds)
  have hv₀_cont_2 : ContinuousAt
      (fun x => dotProduct (fun μ => v₀ μ) ((dev.gChart e x).mulVec (dev.timeVec e x))) x₀ := by
    dsimp only [dotProduct, Matrix.mulVec]
    exact tendsto_finsetSum _ fun α _ =>
      tendsto_const_nhds.mul (tendsto_finsetSum _ fun β _ =>
        ((hg_cont α β).continuousAt (e.open_target.mem_nhds hx₀_tgt)).mul
          ((hT_cont β).continuousAt (e.open_target.mem_nhds hx₀_tgt)))
  have hev_v₀ : ∀ᶠ x in nhds x₀,
      dotProduct (fun μ => v₀ μ) ((dev.gChart e x).mulVec (fun μ => v₀ μ)) < 0 ∧
      dotProduct (fun μ => v₀ μ) ((dev.gChart e x).mulVec (dev.timeVec e x)) < 0 :=
    (hv₀_cont_1.eventually (gt_mem_nhds hv₀_tl_x₀.1)).and
      (hv₀_cont_2.eventually (gt_mem_nhds hv₀_tl_x₀.2))
  have hev_cone : ∀ᶠ x in nhds x₀, ∀ w : SpacetimePt4, ‖w‖ = 1 →
      dotProduct (fun μ => w μ) ((dev.gChart e x).mulVec (fun μ => w μ)) ≤ 0 →
      dotProduct (fun μ => w μ) ((dev.gChart e x).mulVec (dev.timeVec e x)) ≤ 0 →
      (c_raw / 2) ≤ τ_clm w := by
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    -- Extract a sequence `x_n ∈ ball x₀ (r_tgt / (n + 2))` and `w_n ∈ sphere 0 1` violating the bound.
    have hex_n : ∀ n : ℕ, ∃ x ∈ Metric.ball x₀ (r_tgt / ((n : ℝ) + 2)),
        ∃ w ∈ Metric.sphere (0 : SpacetimePt4) 1,
          dotProduct (fun μ => w μ) ((dev.gChart e x).mulVec (fun μ => w μ)) ≤ 0 ∧
          dotProduct (fun μ => w μ) ((dev.gChart e x).mulVec (dev.timeVec e x)) ≤ 0 ∧
          τ_clm w < c_raw / 2 := by
      intro n
      have hball_nhds : Metric.ball x₀ (r_tgt / ((n : ℝ) + 2)) ∈ nhds x₀ :=
        Metric.ball_mem_nhds x₀ (div_pos hrtgt_pos (by positivity))
      obtain ⟨x, hfreq_x, hx_ball⟩ := (hnot.and_eventually hball_nhds).exists
      push Not at hfreq_x
      rcases hfreq_x with ⟨w, hw1, hgw, htw, hτw⟩
      exact ⟨x, hx_ball, w, by simpa using hw1, hgw, htw, hτw⟩
    choose xn hxn_ball wn hwn_S1 hg_wn ht_wn hτ_wn using hex_n
    have hxn_tend : Tendsto xn atTop (nhds x₀) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (r_tgt / ε)
      refine ⟨N, fun n hn => lt_trans (Metric.mem_ball.mp (hxn_ball n)) ?_⟩
      have h1 : r_tgt / ε < (n : ℝ) + 2 :=
        lt_trans hN (by exact_mod_cast (by omega : N < n + 2))
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr
        (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp h1)
    obtain ⟨w_lim, hw_lim_S1, φ_sub, hφ_mono, hwn_tend⟩ :=
      (isCompact_sphere (0 : SpacetimePt4) 1).tendsto_subseq hwn_S1
    have hxn_sub_tend : Tendsto (xn ∘ φ_sub) atTop (nhds x₀) :=
      hxn_tend.comp hφ_mono.tendsto_atTop
    have hg_lim :
        dotProduct (fun μ => w_lim μ) ((dev.gChart e x₀).mulVec (fun μ => w_lim μ)) ≤ 0 := by
      have htend_q : Tendsto
          (fun k => dotProduct (fun μ => (wn (φ_sub k)) μ)
            ((dev.gChart e (xn (φ_sub k))).mulVec (fun μ => (wn (φ_sub k)) μ)))
          atTop (nhds (dotProduct (fun μ => w_lim μ) ((dev.gChart e x₀).mulVec (fun μ => w_lim μ)))) := by
        dsimp only [dotProduct, Matrix.mulVec]
        refine tendsto_finsetSum _ fun α _ =>
          (((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).continuous.tendsto w_lim).comp hwn_tend).mul
            (tendsto_finsetSum _ fun β _ =>
              (((hg_cont α β).continuousAt (e.open_target.mem_nhds hx₀_tgt)).tendsto.comp
                hxn_sub_tend).mul
                (((EuclideanSpace.proj β : SpacetimePt4 →L[ℝ] ℝ).continuous.tendsto w_lim).comp
                  hwn_tend))
      exact le_of_tendsto htend_q (Eventually.of_forall fun k => hg_wn (φ_sub k))
    have ht_lim :
        dotProduct (fun μ => w_lim μ) ((dev.gChart e x₀).mulVec (dev.timeVec e x₀)) ≤ 0 := by
      have htend_t : Tendsto
          (fun k => dotProduct (fun μ => (wn (φ_sub k)) μ)
            ((dev.gChart e (xn (φ_sub k))).mulVec (dev.timeVec e (xn (φ_sub k)))))
          atTop (nhds (dotProduct (fun μ => w_lim μ)
            ((dev.gChart e x₀).mulVec (dev.timeVec e x₀)))) := by
        dsimp only [dotProduct, Matrix.mulVec]
        refine tendsto_finsetSum _ fun α _ =>
          (((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).continuous.tendsto w_lim).comp hwn_tend).mul
            (tendsto_finsetSum _ fun β _ =>
              (((hg_cont α β).continuousAt (e.open_target.mem_nhds hx₀_tgt)).tendsto.comp
                hxn_sub_tend).mul
                (((hT_cont β).continuousAt (e.open_target.mem_nhds hx₀_tgt)).tendsto.comp
                  hxn_sub_tend))
      exact le_of_tendsto htend_t (Eventually.of_forall fun k => ht_wn (φ_sub k))
    have htu_lim : dotProduct (fun μ => w_lim μ) ((dev.gChart e x₀).mulVec u₀) ≤ 0 := by
      have hpos_s := Real.sqrt_pos.mpr (neg_pos.mpr (dev.timelike_timeVec e he x₀ hx₀_tgt))
      dsimp only [u₀, devUnitTimeVec4]
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos_s.le) ht_lim
    have hτ_le : τ_clm w_lim ≤ c_raw / 2 :=
      le_of_tendsto ((τ_clm.continuous.tendsto w_lim).comp hwn_tend)
        (Eventually.of_forall fun k => (hτ_wn (φ_sub k)).le)
    have hw_lim_norm : ‖w_lim‖ = 1 := by simpa using hw_lim_S1
    have hτ_ge : c_raw ≤ τ_clm w_lim := by
      have h1 := hcone_x₀ w_lim hg_lim htu_lim
      rw [hw_lim_norm, mul_one] at h1
      exact h1
    linarith [hc_raw_pos, hτ_le, hτ_ge]
  obtain ⟨δ, hδ_pos, hδ_props⟩ := Metric.eventually_nhds_iff.mp (hev_v₀.and hev_cone)
  let r : ℝ := (min r_tgt δ) / 8
  have hr_pos : 0 < r := div_pos (lt_min hrtgt_pos hδ_pos) (by norm_num)
  have h4r_lt_tgt : 4 * r < r_tgt := by
    dsimp only [r]; linarith [min_le_left r_tgt δ, hrtgt_pos]
  have h4r_lt_δ : 4 * r < δ := by
    dsimp only [r]; linarith [min_le_right r_tgt δ, hδ_pos]
  refine ⟨{
    e := e
    he := he
    x₀ := x₀
    r := r
    hr_pos := hr_pos
    hball_sub := (Metric.closedBall_subset_ball h4r_lt_tgt).trans hrtgt_sub
    v₀ := v₀
    hv₀_norm := hv₀_norm
    hv₀_timelike := fun x hx => (hδ_props (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) h4r_lt_δ)).1
    c₀ := c_raw / 2
    hc₀_pos := half_pos hc_raw_pos
    timeCovec := τ_clm
    htimeCovec_apply := fun _ => rfl
    hcone_lower := fun x hx w hgw htw => by
      by_cases hw0 : ‖w‖ = 0
      · have hw_zero : w = 0 := norm_eq_zero.mp hw0
        subst hw_zero; simp
      · have hn_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
        let w1 : SpacetimePt4 := ‖w‖⁻¹ • w
        have hw1_norm : ‖w1‖ = 1 := by
          simp [w1, norm_smul, inv_mul_cancel₀ hw0]
        have hfn : (fun μ => w1 μ) = ‖w‖⁻¹ • (fun μ => w μ) := rfl
        have hgw1 : dotProduct (fun μ => w1 μ) ((dev.gChart e x).mulVec (fun μ => w1 μ)) ≤ 0 := by
          rw [hfn, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hn_pos.le)
            (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hn_pos.le) hgw)
        have htw1 : dotProduct (fun μ => w1 μ) ((dev.gChart e x).mulVec (dev.timeVec e x)) ≤ 0 := by
          rw [hfn, smul_dotProduct, smul_eq_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hn_pos.le) htw
        have h1 := (hδ_props (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) h4r_lt_δ)).2
          w1 hw1_norm hgw1 htw1
        have hmap : τ_clm w1 = ‖w‖⁻¹ * τ_clm w := by simp [w1]
        rw [hmap] at h1
        have hm := mul_le_mul_of_nonneg_right h1 hn_pos.le
        have hrhs : ‖w‖⁻¹ * τ_clm w * ‖w‖ = τ_clm w := by field_simp [hw0]
        rwa [hrhs] at hm
  }, hp_src, rfl⟩

/-- Straight-line future-timelike curve inside a `GoodTimelikeChartBall4`: for any `x, y ∈
closedBall B.x₀ (4 * B.r)` such that `y - x = c • B.v₀ + u` with `c > 0` and `y - x` everywhere
future-timelike along the segment `[x, y]`, `s ∈ [a, b] ↦ B.e.symm (x + ((s - a)/(b - a)) • (y - x))`
is a `IsFutureCausalSegmentAtlas4`. -/
lemma goodBall_straight_segment_causal {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) (B : GoodTimelikeChartBall4 dev)
    {a b : ℝ} (hab : a < b) {x y : SpacetimePt4}
    (hx : x ∈ Metric.closedBall B.x₀ (4 * B.r))
    (hy : y ∈ Metric.closedBall B.x₀ (4 * B.r))
    (htl : ∀ z ∈ Metric.closedBall B.x₀ (4 * B.r),
      dotProduct (fun μ => (y - x) μ) ((dev.gChart B.e z).mulVec (fun μ => (y - x) μ)) < 0 ∧
      dotProduct (fun μ => (y - x) μ) ((dev.gChart B.e z).mulVec (dev.timeVec B.e z)) < 0) :
    let seg : ℝ → SpacetimePt4 := fun s => x + ((s - a) / (b - a)) • (y - x)
    IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec a b (B.e.symm ∘ seg) := by
  intro seg
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hseg_in_cb : ∀ s ∈ Icc a b, seg s ∈ Metric.closedBall B.x₀ (4 * B.r) := by
    intro s hs
    have hθ0 : 0 ≤ (s - a) / (b - a) := div_nonneg (sub_nonneg.mpr hs.1) hba_pos.le
    have hθ1 : (s - a) / (b - a) ≤ 1 := (div_le_one hba_pos).mpr (sub_le_sub_right hs.2 a)
    have hconv : seg s = (1 - (s - a) / (b - a)) • x + ((s - a) / (b - a)) • y := by
      dsimp only [seg]; ext μ; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    rw [hconv]
    exact convex_closedBall B.x₀ (4 * B.r) hx hy (by linarith) hθ0 (by ring)
  have hseg_tgt : ∀ s ∈ Icc a b, seg s ∈ B.e.target := fun s hs => B.hball_sub (hseg_in_cb s hs)
  have hmaps_src : MapsTo (B.e.symm ∘ seg) (Icc a b) B.e.source :=
    fun s hs => B.e.map_target (hseg_tgt s hs)
  have heq_seg : EqOn (B.e ∘ (B.e.symm ∘ seg)) seg (Icc a b) :=
    fun s hs => B.e.right_inv (hseg_tgt s hs)
  have hseg_cd : ContDiff ℝ (⊤ : ℕ∞) seg :=
    contDiff_const.add (((contDiff_id.sub contDiff_const).div_const (b - a)).smul contDiff_const)
  have hcd_comp : ContDiffOn ℝ 1 (B.e ∘ (B.e.symm ∘ seg)) (Icc a b) :=
    (hseg_cd.of_le (by simp)).contDiffOn.congr heq_seg
  refine isFutureCausalSegment_of_c1_compatible dev
    (isCompatibleOrientedChart4_of_mem_atlas dev.atlas B.he) hab.le hmaps_src hcd_comp ?_
  intro s hs
  have hev : (B.e ∘ (B.e.symm ∘ seg)) =ᶠ[nhds s] seg := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr using heq_seg (Ioo_subset_Icc_self hr)
  have hdrv : (fun α : Fin 4 => deriv (fun r => B.e ((B.e.symm ∘ seg) r) α) s) =
      (b - a)⁻¹ • (fun α : Fin 4 => (y - x) α) := by
    funext α
    have hev_α : (fun r => B.e ((B.e.symm ∘ seg) r) α) =ᶠ[nhds s] (fun r => seg r α) :=
      hev.fun_comp fun q => q α
    rw [hev_α.deriv_eq]
    have hd : HasDerivAt (fun r => x α + ((r - a) / (b - a)) * (y - x) α)
        (0 + ((1 - 0) / (b - a)) * (y - x) α) s :=
      (hasDerivAt_const s (x α)).add
        (((hasDerivAt_id s).sub (hasDerivAt_const s a)).div_const (b - a) |>.mul_const ((y - x) α))
    simpa only [seg, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Pi.smul_apply, zero_add,
      sub_zero, one_div] using hd.deriv
  have hzz : B.e ((B.e.symm ∘ seg) s) = seg s := heq_seg (Ioo_subset_Icc_self hs)
  have hq_tgt : B.e ((B.e.symm ∘ seg) s) ∈ B.e.target := by
    rw [hzz]; exact hseg_tgt s (Ioo_subset_Icc_self hs)
  have hsymm_eq : B.e.symm (B.e ((B.e.symm ∘ seg) s)) = B.e.symm (seg s) := by
    rw [hzz]
  have hcomp_id : EqOn (B.e ∘ B.e.symm) id B.e.target := fun q hq => B.e.right_inv hq
  have hjac_id : jacMatrix4 (B.e ∘ B.e.symm) (seg s) = 1 := by
    ext μ ν
    dsimp only [jacMatrix4]
    have hev_c : (fun q => (B.e ∘ B.e.symm) q μ) =ᶠ[nhds (seg s)] (fun q => q μ) := by
      filter_upwards [B.e.open_target.mem_nhds (hseg_tgt s (Ioo_subset_Icc_self hs))] with q hq
      exact congrArg (fun p : SpacetimePt4 => p μ) (B.e.right_inv hq)
    rw [Matrix.of_apply, pderivE4_eq_of_eventuallyEq ν hev_c, pderivE4_coord_self,
      Matrix.one_apply, eq_comm]
  have he_comp := isCompatibleOrientedChart4_of_mem_atlas dev.atlas B.he
  have hpm := pullbackMetric_eq_chart_pullback dev he_comp B.e.open_target Subset.rfl
    (fun _ _ => rfl) hq_tgt B.he (B.e.map_target hq_tgt)
  have hpt := pullbackTimePairing_eq_chart_pullback dev he_comp B.e.open_target Subset.rfl
    (fun _ _ => rfl) hq_tgt B.he (B.e.map_target hq_tgt)
    (fun α => deriv (fun r => B.e ((B.e.symm ∘ seg) r) α) s)
  have hzz2 : B.e (B.e.symm (seg s)) = seg s := B.e.right_inv (hseg_tgt s (Ioo_subset_Icc_self hs))
  obtain ⟨htl_g, htl_t⟩ := htl (seg s) (hseg_in_cb s (Ioo_subset_Icc_self hs))
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [hpm]
    have hq1 := (pullbackSym2Field4_quad_eq (dev.gChart B.e) (B.e ∘ B.e.symm)
      (B.e ((B.e.symm ∘ seg) s)) (fun α => deriv (fun r => B.e ((B.e.symm ∘ seg) r) α) s)).symm
    rw [hq1, hzz, hjac_id, Matrix.one_mulVec, Function.comp_apply, hzz2, hdrv,
      smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact le_of_lt (mul_neg_of_pos_of_neg (inv_pos.mpr hba_pos)
      (mul_neg_of_pos_of_neg (inv_pos.mpr hba_pos) htl_g))
  · rw [hpt, hzz, hjac_id, Matrix.one_mulVec, hzz2, hdrv, smul_dotProduct, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hba_pos) htl_t

/-- **Local Future Cone Point (`exists_local_future_cone_point`)**:
For every `p' ∈ M`, there exist `q' ∈ M` and an open neighborhood `V ∈ nhds p'` such that every
`x ∈ V` reaches `q'` via a non-trivial future-directed causal curve (`HasFutureCausalCurve4 dev x q'`). -/
lemma exists_local_future_cone_point {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) (p' : M) :
    ∃ (q' : M) (V : Set M), IsOpen V ∧ p' ∈ V ∧ ∀ x ∈ V, HasFutureCausalCurve4 dev x q' := by
  obtain ⟨B, hp'_src, hx₀_eq⟩ := exists_goodTimelikeChartBall4 dev p'
  let y : SpacetimePt4 := B.x₀ + B.r • B.v₀
  have hy_cb : y ∈ Metric.closedBall B.x₀ (4 * B.r) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    dsimp only [y]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos B.hr_pos, B.hv₀_norm]
    linarith [B.hr_pos]
  let q' : M := B.e.symm y
  -- By continuity of the quadratic form in `w` around `B.r • B.v₀` uniformly on the compact ball
  -- `closedBall B.x₀ (4 * B.r)`, find `δ ∈ (0, B.r)` so `y - x` is future-timelike on `closedBall B.x₀ (4 * B.r)`.
  let K_cb : Set SpacetimePt4 := Metric.closedBall B.x₀ (4 * B.r)
  have hK_comp : IsCompact K_cb := isCompact_closedBall B.x₀ (4 * B.r)
  let w₀ : SpacetimePt4 := B.r • B.v₀
  have hw₀_tl : ∀ z ∈ K_cb,
      dotProduct (fun μ => w₀ μ) ((dev.gChart B.e z).mulVec (fun μ => w₀ μ)) < 0 ∧
      dotProduct (fun μ => w₀ μ) ((dev.gChart B.e z).mulVec (dev.timeVec B.e z)) < 0 := by
    intro z hz
    obtain ⟨h1, h2⟩ := B.hv₀_timelike z hz
    have hfn : (fun μ => w₀ μ) = B.r • (fun μ => B.v₀ μ) := rfl
    refine ⟨?_, ?_⟩
    · rw [hfn, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      exact mul_neg_of_pos_of_neg B.hr_pos (mul_neg_of_pos_of_neg B.hr_pos h1)
    · rw [hfn, smul_dotProduct, smul_eq_mul]
      exact mul_neg_of_pos_of_neg B.hr_pos h2
  -- Uniform upper bound `< 0` and matrix bound on the compact ball `K_cb`.
  have hg_cont : ∀ α β, ContinuousOn (fun z => dev.gChart B.e z α β) K_cb :=
    fun α β => (dev.smooth_g B.e B.he α β).continuousOn.mono B.hball_sub
  have hT_cont : ∀ α, ContinuousOn (fun z => dev.timeVec B.e z α) K_cb :=
    fun α => (dev.smooth_timeVec B.e B.he α).continuousOn.mono B.hball_sub
  let f₁ : SpacetimePt4 × SpacetimePt4 → ℝ := fun p =>
    dotProduct (fun μ => p.2 μ) ((dev.gChart B.e p.1).mulVec (fun μ => p.2 μ))
  let f₂ : SpacetimePt4 × SpacetimePt4 → ℝ := fun p =>
    dotProduct (fun μ => p.2 μ) ((dev.gChart B.e p.1).mulVec (dev.timeVec B.e p.1))
  have hf₁_cont : ContinuousOn f₁ (K_cb ×ˢ Set.univ) := by
    dsimp only [f₁, dotProduct, Matrix.mulVec]
    exact continuousOn_finsetSum _ fun α _ =>
      ((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).continuous.comp continuous_snd).continuousOn.mul
        (continuousOn_finsetSum _ fun β _ =>
          ((hg_cont α β).comp continuousOn_fst fun p hp => hp.1).mul
            ((EuclideanSpace.proj β : SpacetimePt4 →L[ℝ] ℝ).continuous.comp
              continuous_snd).continuousOn)
  have hf₂_cont : ContinuousOn f₂ (K_cb ×ˢ Set.univ) := by
    dsimp only [f₂, dotProduct, Matrix.mulVec]
    exact continuousOn_finsetSum _ fun α _ =>
      ((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).continuous.comp continuous_snd).continuousOn.mul
        (continuousOn_finsetSum _ fun β _ =>
          ((hg_cont α β).comp continuousOn_fst fun p hp => hp.1).mul
            ((hT_cont β).comp continuousOn_fst fun p hp => hp.1))
  let U_good_w : Set (SpacetimePt4 × SpacetimePt4) :=
    {p ∈ K_cb ×ˢ Set.univ | f₁ p < 0 ∧ f₂ p < 0}
  have hslice_sub : K_cb ×ˢ ({w₀} : Set SpacetimePt4) ⊆ U_good_w := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    rw [mem_singleton_iff] at hw; subst hw
    exact ⟨⟨hz, trivial⟩, hw₀_tl z hz⟩
  -- Pointwise open neighborhood in `w` around `w₀` for each `z ∈ K_cb`, then finite subcover of `K_cb`!
  have hpt_open : ∀ z ∈ K_cb, ∃ rz > 0, ∃ δz > 0,
      ∀ z' ∈ K_cb, dist z' z < rz → ∀ w, dist w w₀ < δz → f₁ (z', w) < 0 ∧ f₂ (z', w) < 0 := by
    intro z hz
    have hmem : (z, w₀) ∈ K_cb ×ˢ (Set.univ : Set SpacetimePt4) := ⟨hz, trivial⟩
    have hc1 := Metric.continuousOn_iff.mp hf₁_cont (z, w₀) hmem
      (- f₁ (z, w₀) / 2) (half_pos (neg_pos.mpr (hw₀_tl z hz).1))
    have hc2 := Metric.continuousOn_iff.mp hf₂_cont (z, w₀) hmem
      (- f₂ (z, w₀) / 2) (half_pos (neg_pos.mpr (hw₀_tl z hz).2))
    rcases hc1 with ⟨η₁, hη₁_pos, hη₁⟩
    rcases hc2 with ⟨η₂, hη₂_pos, hη₂⟩
    refine ⟨min η₁ η₂, lt_min hη₁_pos hη₂_pos, min η₁ η₂, lt_min hη₁_pos hη₂_pos,
      fun z' hz' hdz w hdw => ⟨?_, ?_⟩⟩
    · have hd : dist (z', w) (z, w₀) < η₁ := by
        rw [Prod.dist_eq]
        exact max_lt (lt_of_lt_of_le hdz (min_le_left _ _)) (lt_of_lt_of_le hdw (min_le_left _ _))
      have hlt := hη₁ (z', w) ⟨hz', trivial⟩ hd
      rw [Real.dist_eq, abs_lt] at hlt
      linarith [(hw₀_tl z hz).1, hlt.2]
    · have hd : dist (z', w) (z, w₀) < η₂ := by
        rw [Prod.dist_eq]
        exact max_lt (lt_of_lt_of_le hdz (min_le_right _ _)) (lt_of_lt_of_le hdw (min_le_right _ _))
      have hlt := hη₂ (z', w) ⟨hz', trivial⟩ hd
      rw [Real.dist_eq, abs_lt] at hlt
      linarith [(hw₀_tl z hz).2, hlt.2]
  choose rz hrz_pos δz hδz_pos hpt_spec using fun z : K_cb => hpt_open z.1 z.2
  obtain ⟨F, hF_cov⟩ := hK_comp.elim_finite_subcover
    (fun z : K_cb => Metric.ball z.1 (rz z)) (fun _ => Metric.isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hrz_pos ⟨z, hz⟩)⟩)
  have hF_ne : F.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := mem_iUnion₂.mp (hF_cov (Metric.mem_closedBall_self (by linarith [B.hr_pos])))
    exact ⟨z₀, hz₀.1⟩
  let δ_w : ℝ := min B.r (F.inf' hF_ne δz)
  have hδw_pos : 0 < δ_w :=
    lt_min B.hr_pos ((Finset.lt_inf'_iff _).mpr fun z _ => hδz_pos z)
  let V : Set M := B.e.source ∩ B.e ⁻¹' Metric.ball B.x₀ δ_w
  have hV_open : IsOpen V := B.e.continuousOn.isOpen_inter_preimage B.e.open_source Metric.isOpen_ball
  have hp'_V : p' ∈ V := ⟨hp'_src, by simp [← hx₀_eq, Metric.mem_ball_self hδw_pos]⟩
  refine ⟨q', V, hV_open, hp'_V, fun m hm => ?_⟩
  let x : SpacetimePt4 := B.e m
  have hx_ball : dist x B.x₀ < δ_w := Metric.mem_ball.mp hm.2
  have hx_cb : x ∈ K_cb := Metric.mem_closedBall.mpr
    (le_trans hx_ball.le (le_trans (min_le_left _ _) (by linarith [B.hr_pos])))
  have hdw : dist (y - x) w₀ < F.inf' hF_ne δz := by
    have hdiff : (y - x) - w₀ = B.x₀ - x := by
      dsimp only [y, w₀]; abel
    rw [dist_eq_norm, hdiff, ← dist_eq_norm, dist_comm]
    exact lt_of_lt_of_le hx_ball (min_le_right _ _)
  have htl_seg : ∀ z ∈ K_cb,
      dotProduct (fun μ => (y - x) μ) ((dev.gChart B.e z).mulVec (fun μ => (y - x) μ)) < 0 ∧
      dotProduct (fun μ => (y - x) μ) ((dev.gChart B.e z).mulVec (dev.timeVec B.e z)) < 0 := by
    intro z hz
    obtain ⟨z₀, hz₀F, hz_ball⟩ := mem_iUnion₂.mp (hF_cov hz)
    exact hpt_spec z₀ z hz (Metric.mem_ball.mp hz_ball) (y - x)
      (lt_of_lt_of_le hdw (Finset.inf'_le _ hz₀F))
  let seg : ℝ → SpacetimePt4 := fun s => x + ((s - 0) / (1 - 0)) • (y - x)
  refine ⟨0, 1, B.e.symm ∘ seg, zero_lt_one,
    goodBall_straight_segment_causal dev B zero_lt_one hx_cb hy_cb htl_seg, ?_, ?_⟩
  · dsimp only [Function.comp_apply, seg]
    simp only [sub_self, zero_div, zero_smul, add_zero]
    exact B.e.left_inv hm.1
  · dsimp only [Function.comp_apply, seg, q']
    simp only [sub_zero, div_one, one_smul, add_sub_cancel]

/-- **Existence of an Inextendible Timelike Curve Through Any Point (`exists_inextendible_timelike_curve_through`)**:
On any second-countable `[SecondCountableTopology M]` 4D vacuum development `(M, dev)`, for every
`m₀ ∈ M` there exists an inextendible causal curve `Γ : ℝ → M`
(`IsInextendibleCausalCurveAtlas4 dev.atlas dev.gChart dev.timeVec Γ`) with `Γ 0 = m₀`, built by
`Nat.find` straight-line stepping across a countable open cover of `GoodTimelikeChartBall4` balls,
and restricting on `[0, 1]` to a single straight-line timelike segment inside one good chart ball. -/
theorem exists_inextendible_timelike_curve_through {M : Type*}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    (dev : VacuumDevelopment4 M) (m₀ : M) :
    ∃ (Γ : ℝ → M) (B₀ : GoodTimelikeChartBall4 dev) (y₁ : SpacetimePt4),
      IsInextendibleCausalCurveAtlas4 dev.atlas dev.gChart dev.timeVec Γ ∧
      Γ 0 = m₀ ∧
      m₀ ∈ B₀.e.source ∧
      B₀.e m₀ ∈ Metric.ball B₀.x₀ B₀.r ∧
      y₁ = B₀.e m₀ + (2 * B₀.r) • B₀.v₀ ∧
      (∀ s ∈ Icc (0 : ℝ) 1, Γ s = B₀.e.symm (B₀.e m₀ + (s * (2 * B₀.r)) • B₀.v₀)) := by
  -- 1. Countable subcover of `M` by open balls `U_p = B_p.e.symm '' ball B_p.x₀ B_p.r`.
  choose B_pt hp_src hx₀_pt using fun p : M => exists_goodTimelikeChartBall4 dev p
  let U_pt : M → Set M := fun p => (B_pt p).e.source ∩ (B_pt p).e ⁻¹' Metric.ball (B_pt p).x₀ (B_pt p).r
  have hU_open : ∀ p : M, IsOpen (U_pt p) := fun p =>
    (B_pt p).e.continuousOn.isOpen_inter_preimage (B_pt p).e.open_source Metric.isOpen_ball
  have hp_mem_U : ∀ p : M, p ∈ U_pt p := fun p =>
    ⟨hp_src p, by simp [← hx₀_pt p, Metric.mem_ball_self (B_pt p).hr_pos]⟩
  obtain ⟨T_cov, hT_count, hT_union⟩ := TopologicalSpace.isOpen_iUnion_countable U_pt hU_open
  have hT_ne : T_cov.Nonempty := by
    have hm : m₀ ∈ ⋃ p, U_pt p := mem_iUnion.mpr ⟨m₀, hp_mem_U m₀⟩
    rw [← hT_union] at hm
    obtain ⟨p, hpT, _⟩ := mem_iUnion₂.mp hm
    exact ⟨p, hpT⟩
  obtain ⟨f_enum, hf_surj⟩ := hT_count.exists_eq_range hT_ne
  let B : ℕ → GoodTimelikeChartBall4 dev := fun n => B_pt (f_enum n)
  let U_cov : ℕ → Set M := fun n => U_pt (f_enum n)
  have hcov_all : ∀ p : M, ∃ n : ℕ, p ∈ U_cov n := by
    intro p
    have hm : p ∈ ⋃ q, U_pt q := mem_iUnion.mpr ⟨p, hp_mem_U p⟩
    rw [← hT_union, hf_surj] at hm
    obtain ⟨_, ⟨n, rfl⟩, hp_mem⟩ := mem_iUnion₂.mp hm
    exact ⟨n, hp_mem⟩
  classical
  let idx : M → ℕ := fun p => Nat.find (hcov_all p)
  have hidx_mem : ∀ p : M, p ∈ U_cov (idx p) := fun p => Nat.find_spec (hcov_all p)
  -- 2. Forward stepping `posPt k` (`Γ k`) and backward stepping `negPt k` (`Γ (-k)`).
  let stepFwd : M → M := fun p =>
    let n := idx p
    (B n).e.symm ((B n).e p + (2 * (B n).r) • (B n).v₀)
  let stepBwd : M → M := fun p =>
    let n := idx p
    (B n).e.symm ((B n).e p - (2 * (B n).r) • (B n).v₀)
  let posPt : ℕ → M := fun k => stepFwd^[k] m₀
  let negPt : ℕ → M := fun k => stepBwd^[k] m₀
  -- Define `Γ s` on unit intervals `[k, k+1]` (`s ≥ 0`) and `[-(k+1), -k]` (`s < 0`).
  let segFwd (p : M) (θ : ℝ) : M :=
    let n := idx p
    (B n).e.symm ((B n).e p + (θ * (2 * (B n).r)) • (B n).v₀)
  let segBwd (p : M) (θ : ℝ) : M :=
    let n := idx p
    (B n).e.symm ((B n).e p + ((θ - 1) * (2 * (B n).r)) • (B n).v₀)
  let Γ_int : ℤ → ℝ → M := fun z s =>
    match z with
    | Int.ofNat k => segFwd (posPt k) (s - (k : ℝ))
    | Int.negSucc k => segBwd (negPt k) (s - (Int.negSucc k : ℝ))
  let Γ : ℝ → M := fun s => Γ_int ⌊s⌋ s
  -- 3. Verify endpoint matching on every integer interval `[z, z + 1]` and causal segment property!
  have hsegFwd_causal : ∀ k : ℕ,
      IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec (k : ℝ) ((k : ℝ) + 1)
        (fun s => segFwd (posPt k) (s - (k : ℝ))) ∧
      segFwd (posPt k) 0 = posPt k ∧
      segFwd (posPt k) 1 = posPt (k + 1) := by
    intro k
    let p := posPt k
    let n := idx p
    have hpU : p ∈ U_cov n := hidx_mem p
    have hx_ball : dist ((B n).e p) (B n).x₀ < (B n).r := Metric.mem_ball.mp hpU.2
    have hx_cb : (B n).e p ∈ Metric.closedBall (B n).x₀ (4 * (B n).r) :=
      Metric.mem_closedBall.mpr (le_trans hx_ball.le (by linarith [(B n).hr_pos]))
    let y := (B n).e p + (2 * (B n).r) • (B n).v₀
    have hy_cb : y ∈ Metric.closedBall (B n).x₀ (4 * (B n).r) := by
      rw [Metric.mem_closedBall]
      calc dist y (B n).x₀
          ≤ dist y ((B n).e p) + dist ((B n).e p) (B n).x₀ := dist_triangle _ _ _
        _ = 2 * (B n).r + dist ((B n).e p) (B n).x₀ := by
            dsimp only [y]
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_pos (by linarith [(B n).hr_pos]), (B n).hv₀_norm, mul_one]
        _ ≤ 4 * (B n).r := by linarith [hx_ball.le, (B n).hr_pos]
    have hyx : y - (B n).e p = (2 * (B n).r) • (B n).v₀ := add_sub_cancel_left _ _
    have htl : ∀ z ∈ Metric.closedBall (B n).x₀ (4 * (B n).r),
        dotProduct (fun μ => (y - (B n).e p) μ)
          ((dev.gChart (B n).e z).mulVec (fun μ => (y - (B n).e p) μ)) < 0 ∧
        dotProduct (fun μ => (y - (B n).e p) μ)
          ((dev.gChart (B n).e z).mulVec (dev.timeVec (B n).e z)) < 0 := by
      intro z hz
      obtain ⟨h1, h2⟩ := (B n).hv₀_timelike z hz
      have hfn : (fun μ => (y - (B n).e p) μ) = (2 * (B n).r) • (fun μ => (B n).v₀ μ) := by
        rw [hyx]; rfl
      have h2r : 0 < 2 * (B n).r := by linarith [(B n).hr_pos]
      refine ⟨?_, ?_⟩
      · rw [hfn, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        exact mul_neg_of_pos_of_neg h2r (mul_neg_of_pos_of_neg h2r h1)
      · rw [hfn, smul_dotProduct, smul_eq_mul]
        exact mul_neg_of_pos_of_neg h2r h2
    have hseg := goodBall_straight_segment_causal dev (B n) (lt_add_one (k : ℝ)) hx_cb hy_cb htl
    have hfn_eq : (fun s : ℝ => segFwd (posPt k) (s - (k : ℝ))) =
        ((B n).e.symm ∘ fun s => (B n).e p + ((s - (k : ℝ)) / (((k : ℝ) + 1) - (k : ℝ))) • (y - (B n).e p)) := by
      funext s
      dsimp only [segFwd, Function.comp_apply, p, n]
      rw [hyx, add_sub_cancel_left, div_one, smul_smul]
    refine ⟨hfn_eq ▸ hseg, ?_, ?_⟩
    · dsimp only [segFwd, p, n]
      rw [zero_mul, zero_smul, add_zero]
      exact (B n).e.left_inv hpU.1
    · dsimp only [segFwd, posPt]
      rw [Function.iterate_succ_apply', one_mul]
  have hsegBwd_causal : ∀ k : ℕ,
      IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec
        (Int.negSucc k : ℝ) ((Int.negSucc k : ℝ) + 1)
        (fun s => segBwd (negPt k) (s - (Int.negSucc k : ℝ))) ∧
      segBwd (negPt k) 0 = negPt (k + 1) ∧
      segBwd (negPt k) 1 = negPt k := by
    intro k
    let p := negPt k
    let n := idx p
    have hpU : p ∈ U_cov n := hidx_mem p
    have hx_ball : dist ((B n).e p) (B n).x₀ < (B n).r := Metric.mem_ball.mp hpU.2
    have hy_cb : (B n).e p ∈ Metric.closedBall (B n).x₀ (4 * (B n).r) :=
      Metric.mem_closedBall.mpr (le_trans hx_ball.le (by linarith [(B n).hr_pos]))
    let x := (B n).e p - (2 * (B n).r) • (B n).v₀
    have hx_cb : x ∈ Metric.closedBall (B n).x₀ (4 * (B n).r) := by
      rw [Metric.mem_closedBall]
      calc dist x (B n).x₀
          ≤ dist x ((B n).e p) + dist ((B n).e p) (B n).x₀ := dist_triangle _ _ _
        _ = 2 * (B n).r + dist ((B n).e p) (B n).x₀ := by
            dsimp only [x]
            rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
              abs_of_pos (by linarith [(B n).hr_pos]), (B n).hv₀_norm, mul_one]
        _ ≤ 4 * (B n).r := by linarith [hx_ball.le, (B n).hr_pos]
    have hyx : (B n).e p - x = (2 * (B n).r) • (B n).v₀ := sub_sub_cancel _ _
    have htl : ∀ z ∈ Metric.closedBall (B n).x₀ (4 * (B n).r),
        dotProduct (fun μ => ((B n).e p - x) μ)
          ((dev.gChart (B n).e z).mulVec (fun μ => ((B n).e p - x) μ)) < 0 ∧
        dotProduct (fun μ => ((B n).e p - x) μ)
          ((dev.gChart (B n).e z).mulVec (dev.timeVec (B n).e z)) < 0 := by
      intro z hz
      obtain ⟨h1, h2⟩ := (B n).hv₀_timelike z hz
      have hfn : (fun μ => ((B n).e p - x) μ) = (2 * (B n).r) • (fun μ => (B n).v₀ μ) := by
        rw [hyx]; rfl
      have h2r : 0 < 2 * (B n).r := by linarith [(B n).hr_pos]
      refine ⟨?_, ?_⟩
      · rw [hfn, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        exact mul_neg_of_pos_of_neg h2r (mul_neg_of_pos_of_neg h2r h1)
      · rw [hfn, smul_dotProduct, smul_eq_mul]
        exact mul_neg_of_pos_of_neg h2r h2
    have hseg := goodBall_straight_segment_causal dev (B n)
      (lt_add_one (Int.negSucc k : ℝ)) hx_cb hy_cb htl
    have hfn_eq : (fun s : ℝ => segBwd (negPt k) (s - (Int.negSucc k : ℝ))) =
        ((B n).e.symm ∘ fun s => x +
          ((s - (Int.negSucc k : ℝ)) / (((Int.negSucc k : ℝ) + 1) - (Int.negSucc k : ℝ))) •
            ((B n).e p - x)) := by
      funext s
      dsimp only [segBwd, Function.comp_apply, p, n, x]
      rw [hyx, add_sub_cancel_left, div_one]
      congr 1
      ext μ
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    refine ⟨hfn_eq ▸ hseg, ?_, ?_⟩
    · dsimp only [segBwd, negPt]
      rw [Function.iterate_succ_apply', zero_sub, neg_one_mul, neg_smul, ← sub_eq_add_neg]
    · dsimp only [segBwd, p, n]
      rw [sub_self, zero_mul, zero_smul, add_zero]
      exact (B n).e.left_inv hpU.1
  -- Integer lattice point values `Γ (z : ℝ)` and agreement of `Γ` with `Γ_int z` on `[z, z + 1]`.
  have hΓ_int_join : ∀ z : ℤ, Γ_int z ((z : ℝ) + 1) = Γ_int (z + 1) ((z : ℝ) + 1) := by
    intro z
    cases z with
    | ofNat k =>
      have hk1 : (Int.ofNat k : ℤ) + 1 = Int.ofNat (k + 1) := rfl
      have hcast_k : ((Int.ofNat k : ℤ) : ℝ) = (k : ℝ) := rfl
      rw [hk1, hcast_k]
      dsimp only [Γ_int]
      rw [add_sub_cancel_left, (hsegFwd_causal k).2.2]
      have hsub0 : ((k : ℝ) + 1) - ((k + 1 : ℕ) : ℝ) = 0 := by push_cast; ring
      rw [hsub0, (hsegFwd_causal (k + 1)).2.1]
    | negSucc k =>
      cases k with
      | zero =>
        have hz1 : Int.negSucc 0 + 1 = Int.ofNat 0 := rfl
        have hcast : ((Int.negSucc 0 : ℤ) : ℝ) + 1 = 0 := by norm_num
        rw [hz1, hcast]
        dsimp only [Γ_int]
        have h0_sub : (0 : ℝ) - (Int.negSucc 0 : ℝ) = 1 := by norm_num
        rw [h0_sub, (hsegBwd_causal 0).2.2]
        have h0_nat : ((0 : ℕ) : ℝ) = 0 := by norm_num
        rw [h0_nat, sub_zero, (hsegFwd_causal 0).2.1]
        rfl
      | succ m =>
        have hz1 : Int.negSucc (m + 1) + 1 = Int.negSucc m := rfl
        rw [hz1]
        dsimp only [Γ_int]
        rw [add_sub_cancel_left, (hsegBwd_causal (m + 1)).2.2]
        have hsub0 : ((Int.negSucc (m + 1) : ℝ) + 1) - (Int.negSucc m : ℝ) = 0 := by
          push_cast; ring
        rw [hsub0, (hsegBwd_causal m).2.1]
  have hΓ_eq_on_unit : ∀ z : ℤ, EqOn Γ (Γ_int z) (Icc (z : ℝ) ((z : ℝ) + 1)) := by
    intro z s hs
    rcases lt_or_eq_of_le hs.2 with hlt | rfl
    · have hfl : ⌊s⌋ = z := Int.floor_eq_iff.mpr ⟨hs.1, hlt⟩
      dsimp only [Γ]; rw [hfl]
    · have hfl : ⌊(z : ℝ) + 1⌋ = z + 1 := by
        rw [show (z : ℝ) + 1 = ((z + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
      dsimp only [Γ]
      rw [hfl, ← hΓ_int_join z]
  have hΓ_unit_seg : ∀ z : ℤ,
      IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec (z : ℝ) ((z : ℝ) + 1) Γ := by
    intro z
    have hbase : IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec
        (z : ℝ) ((z : ℝ) + 1) (Γ_int z) := by
      cases z with
      | ofNat k =>
        have hcast_k : ((Int.ofNat k : ℤ) : ℝ) = (k : ℝ) := rfl
        rw [hcast_k]
        exact (hsegFwd_causal k).1
      | negSucc k => exact (hsegBwd_causal k).1
    have heq : EqOn Γ (Γ_int z) (Icc (z : ℝ) ((z : ℝ) + 1)) := hΓ_eq_on_unit z
    refine {
      le_ab := by linarith
      continuousOn := hbase.continuousOn.congr heq
      locally_lipschitz := fun e he s₁ s₂ hzs₁ hs₁₂ hs₂z hmaps => by
        have hsub : Icc s₁ s₂ ⊆ Icc (z : ℝ) ((z : ℝ) + 1) := Icc_subset_Icc hzs₁ hs₂z
        obtain ⟨K, hK⟩ := hbase.locally_lipschitz e he s₁ s₂ hzs₁ hs₁₂ hs₂z
          (fun r hr => by rw [← heq (hsub hr)]; exact hmaps hr)
        exact ⟨K, lipschitzOnWith_congr_eqOn hK fun r hr => congrArg e (heq (hsub hr))⟩
      ae_future_causal := fun e he => by
        filter_upwards [hbase.ae_future_causal e he] with s hs hs_ioo hs_src
        have hev : Γ =ᶠ[nhds s] Γ_int z := by
          filter_upwards [Ioo_mem_nhds hs_ioo.1 hs_ioo.2] with r hr
          exact heq (Ioo_subset_Icc_self hr)
        have hdrv : (fun μ => deriv (fun r => e (Γ r) μ) s) =
            (fun μ => deriv (fun r => e (Γ_int z r) μ) s) :=
          funext fun μ => (hev.fun_comp fun m => e m μ).deriv_eq
        have hsrc' : Γ_int z s ∈ e.source := by
          rw [← heq (Ioo_subset_Icc_self hs_ioo)]; exact hs_src
        dsimp only
        rw [heq (Ioo_subset_Icc_self hs_ioo), hdrv]
        exact hs hs_ioo hsrc'
    }
  -- Induction across `m : ℕ` concatenates `[z, z + 1], ..., [z + m, z + m + 1]`.
  have hΓ_nat_span : ∀ (z : ℤ) (m : ℕ),
      IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec
        (z : ℝ) ((z : ℝ) + ((m + 1 : ℕ) : ℝ)) Γ := by
    intro z m
    induction m with
    | zero => simpa using hΓ_unit_seg z
    | succ m ih =>
      have hnext : IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec
          ((z : ℝ) + ((m + 1 : ℕ) : ℝ)) ((z : ℝ) + ((m + 1 + 1 : ℕ) : ℝ)) Γ := by
        have h1 := hΓ_unit_seg (z + (m + 1 : ℕ))
        have hc1 : ((z + (m + 1 : ℕ) : ℤ) : ℝ) = (z : ℝ) + ((m + 1 : ℕ) : ℝ) := by push_cast; ring
        have hc2 : (z : ℝ) + ((m + 1 : ℕ) : ℝ) + 1 = (z : ℝ) + ((m + 1 + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hc1] at h1
        rwa [hc2] at h1
      have hcat := ih.concat hnext rfl
      have hfn : (fun s : ℝ => if s ≤ (z : ℝ) + ((m + 1 : ℕ) : ℝ) then Γ s else Γ s) = Γ := by
        funext s; split_ifs <;> rfl
      rwa [hfn] at hcat
  -- Now verify `IsInextendibleCausalCurveAtlas4` for `Γ`!
  have hΓ_seg_any : ∀ a b : ℝ, a ≤ b →
      IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec a b Γ := by
    intro a b hab
    let z : ℤ := ⌊a⌋
    obtain ⟨m, hm⟩ := exists_nat_gt (b - (z : ℝ))
    have hza : (z : ℝ) ≤ a := Int.floor_le a
    have hbm : b ≤ (z : ℝ) + ((m + 1 : ℕ) : ℝ) := by
      have hlt : b - (z : ℝ) < ((m + 1 : ℕ) : ℝ) :=
        lt_trans hm (by exact_mod_cast Nat.lt_succ_self m)
      linarith
    exact (hΓ_nat_span z m).restrict hza hab hbm
  have hΓ_cont : Continuous Γ := by
    rw [continuous_iff_continuousAt]
    intro s
    exact ((hΓ_seg_any (s - 1) (s + 1) (by linarith)).continuousOn.continuousAt
      (Icc_mem_nhds (by linarith) (by linarith)))
  -- Non-convergence at `+∞` and `-∞` by `Nat.find` pigeonhole on `{0, ..., idx q}`.
  have hnot_top : ¬ ∃ q : M, Tendsto Γ atTop (nhds q) := by
    rintro ⟨q, hq_tend⟩
    let N := idx q
    have hqU : q ∈ U_cov N := hidx_mem q
    have hpos_eq : ∀ k : ℕ, Γ (k : ℝ) = posPt k := by
      intro k
      have hmem : (k : ℝ) ∈ Icc ((Int.ofNat k : ℤ) : ℝ) (((Int.ofNat k : ℤ) : ℝ) + 1) := by
        change (k : ℝ) ∈ Icc (k : ℝ) ((k : ℝ) + 1)
        exact ⟨le_rfl, by linarith⟩
      have h := hΓ_eq_on_unit (Int.ofNat k) hmem
      simpa only [Γ_int, sub_self, (hsegFwd_causal k).2.1] using h
    have hpos_tend : Tendsto posPt atTop (nhds q) := by
      have hc : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      simpa only [Function.comp_def, hpos_eq] using hq_tend.comp hc
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hpos_tend.eventually ((hU_open (f_enum N)).mem_nhds hqU))
    have hidx_le : ∀ k ≥ K₀, idx (posPt k) ≤ N := fun k hk => Nat.find_min' _ (hK₀ k hk)
    -- By pigeonhole (`Fin (N + 1)` is finite!), some `m ≤ N` occurs infinitely often among `k ≥ K₀`.
    have hex_inf : ∃ m ≤ N, ∀ M_bound : ℕ, ∃ k ≥ M_bound, idx (posPt k) = m := by
      by_contra hfin
      push Not at hfin
      choose M_bd hM_bd using fun m : Fin (N + 1) => hfin m.1 (Nat.lt_succ_iff.mp m.2)
      let M_all : ℕ := max K₀ (Finset.univ.sup M_bd)
      have hm_le : idx (posPt M_all) ≤ N := hidx_le M_all (le_max_left _ _)
      let m_fin : Fin (N + 1) := ⟨idx (posPt M_all), Nat.lt_succ_of_le hm_le⟩
      have hge : M_bd m_fin ≤ M_all := le_trans (Finset.le_sup (Finset.mem_univ m_fin)) (le_max_right _ _)
      exact hM_bd m_fin M_all hge rfl
    rcases hex_inf with ⟨m, _, hinf_m⟩
    -- Build a strictly increasing subsequence `kseq : ℕ → ℕ` with `idx (posPt (kseq j)) = m`.
    let kseq : ℕ → ℕ := fun j =>
      Nat.rec (Classical.choose (hinf_m 0))
        (fun _ prev => Classical.choose (hinf_m (prev + 1))) j
    have hkseq_mono : StrictMono kseq :=
      strictMono_nat_of_lt_succ fun j =>
        Nat.succ_le_iff.mp (Classical.choose_spec (hinf_m (kseq j + 1))).1
    have hkseq_idx : ∀ j : ℕ, idx (posPt (kseq j)) = m := by
      intro j
      cases j with
      | zero => exact (Classical.choose_spec (hinf_m 0)).2
      | succ j => exact (Classical.choose_spec (hinf_m (kseq j + 1))).2
    let xseq : ℕ → SpacetimePt4 := fun j => (B m).e (posPt (kseq j))
    have hxseq_cb : ∀ j : ℕ, xseq j ∈ Metric.closedBall (B m).x₀ (4 * (B m).r) := by
      intro j
      have hpU : posPt (kseq j) ∈ U_cov m := hkseq_idx j ▸ hidx_mem (posPt (kseq j))
      exact Metric.mem_closedBall.mpr
        (le_trans (Metric.mem_ball.mp hpU.2).le (by linarith [(B m).hr_pos]))
    obtain ⟨x_lim, hx_lim_cb, ψ_sub, hψ_mono, hx_tend⟩ :=
      (isCompact_closedBall (B m).x₀ (4 * (B m).r)).tendsto_subseq hxseq_cb
    let y_lim : SpacetimePt4 := x_lim + (2 * (B m).r) • (B m).v₀
    have hy_tend : Tendsto (fun l => xseq (ψ_sub l) + (2 * (B m).r) • (B m).v₀)
        atTop (nhds y_lim) := hx_tend.add tendsto_const_nhds
    have hy_cb_all : ∀ l : ℕ,
        xseq (ψ_sub l) + (2 * (B m).r) • (B m).v₀ ∈ Metric.closedBall (B m).x₀ (4 * (B m).r) := by
      intro l
      have hpU : posPt (kseq (ψ_sub l)) ∈ U_cov m :=
        hkseq_idx (ψ_sub l) ▸ hidx_mem (posPt (kseq (ψ_sub l)))
      have hd : dist (xseq (ψ_sub l)) (B m).x₀ < (B m).r := Metric.mem_ball.mp hpU.2
      rw [Metric.mem_closedBall]
      calc dist (xseq (ψ_sub l) + (2 * (B m).r) • (B m).v₀) (B m).x₀
          ≤ dist (xseq (ψ_sub l) + (2 * (B m).r) • (B m).v₀) (xseq (ψ_sub l)) +
              dist (xseq (ψ_sub l)) (B m).x₀ := dist_triangle _ _ _
        _ = 2 * (B m).r + dist (xseq (ψ_sub l)) (B m).x₀ := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_pos (by linarith [(B m).hr_pos]), (B m).hv₀_norm, mul_one]
        _ ≤ 4 * (B m).r := by linarith [hd.le, (B m).hr_pos]
    have hy_lim_cb : y_lim ∈ Metric.closedBall (B m).x₀ (4 * (B m).r) :=
      Metric.isClosed_closedBall.mem_of_tendsto hy_tend (Eventually.of_forall hy_cb_all)
    have hsymm_x : Tendsto (fun l => posPt (kseq (ψ_sub l))) atTop
        (nhds ((B m).e.symm x_lim)) := by
      have h1 := ((B m).e.continuousOn_symm.continuousAt
        ((B m).e.open_target.mem_nhds ((B m).hball_sub hx_lim_cb))).tendsto.comp hx_tend
      refine h1.congr fun l => ?_
      have hpU : posPt (kseq (ψ_sub l)) ∈ U_cov m :=
        hkseq_idx (ψ_sub l) ▸ hidx_mem (posPt (kseq (ψ_sub l)))
      exact (B m).e.left_inv hpU.1
    have hsymm_y : Tendsto (fun l => posPt (kseq (ψ_sub l) + 1)) atTop
        (nhds ((B m).e.symm y_lim)) := by
      have h1 := ((B m).e.continuousOn_symm.continuousAt
        ((B m).e.open_target.mem_nhds ((B m).hball_sub hy_lim_cb))).tendsto.comp hy_tend
      refine h1.congr fun l => ?_
      dsimp only [Function.comp_apply, posPt]
      rw [Function.iterate_succ_apply']
      dsimp only [stepFwd, xseq]
      rw [hkseq_idx (ψ_sub l)]
    have hq_x : (B m).e.symm x_lim = q :=
      tendsto_nhds_unique hsymm_x (hpos_tend.comp (hkseq_mono.comp hψ_mono).tendsto_atTop)
    have hq_y : (B m).e.symm y_lim = q :=
      tendsto_nhds_unique hsymm_y
        (hpos_tend.comp ((tendsto_add_atTop_nat 1).comp (hkseq_mono.comp hψ_mono).tendsto_atTop))
    have hxy_eq : x_lim = y_lim := by
      have hs : (B m).e.symm x_lim = (B m).e.symm y_lim := hq_x.trans hq_y.symm
      calc x_lim = (B m).e ((B m).e.symm x_lim) := ((B m).e.right_inv ((B m).hball_sub hx_lim_cb)).symm
        _ = (B m).e ((B m).e.symm y_lim) := congrArg (B m).e hs
        _ = y_lim := (B m).e.right_inv ((B m).hball_sub hy_lim_cb)
    have hnorm0 : ‖y_lim - x_lim‖ = 0 := by rw [hxy_eq, sub_self, norm_zero]
    have hnorm2r : ‖y_lim - x_lim‖ = 2 * (B m).r := by
      dsimp only [y_lim]
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith [(B m).hr_pos]), (B m).hv₀_norm, mul_one]
    linarith [(B m).hr_pos, hnorm0, hnorm2r]
  have hnot_bot : ¬ ∃ q : M, Tendsto Γ atBot (nhds q) := by
    rintro ⟨q, hq_tend⟩
    let N := idx q
    have hqU : q ∈ U_cov N := hidx_mem q
    have hneg_eq : ∀ k : ℕ, Γ (-(k : ℝ)) = negPt k := by
      intro k
      cases k with
      | zero =>
        rw [Nat.cast_zero, neg_zero]
        have h : Γ 0 = Γ_int 0 0 := hΓ_eq_on_unit 0 ⟨by norm_num, by norm_num⟩
        rw [h]
        change segFwd (posPt 0) (0 - ((0 : ℕ) : ℝ)) = negPt 0
        rw [Nat.cast_zero, sub_zero, (hsegFwd_causal 0).2.1]
        rfl
      | succ k =>
        have hcast : -((k + 1 : ℕ) : ℝ) = (Int.negSucc k : ℝ) := by push_cast; ring
        rw [hcast]
        have h := hΓ_eq_on_unit (Int.negSucc k) ⟨le_rfl, by linarith⟩
        simpa only [Γ_int, sub_self, (hsegBwd_causal k).2.1] using h
    have hneg_tend : Tendsto negPt atTop (nhds q) := by
      have hc : Tendsto (fun k : ℕ => -(k : ℝ)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
      simpa only [Function.comp_def, hneg_eq] using hq_tend.comp hc
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hneg_tend.eventually ((hU_open (f_enum N)).mem_nhds hqU))
    have hidx_le : ∀ k ≥ K₀, idx (negPt k) ≤ N := fun k hk => Nat.find_min' _ (hK₀ k hk)
    have hex_inf : ∃ m ≤ N, ∀ M_bound : ℕ, ∃ k ≥ M_bound, idx (negPt k) = m := by
      by_contra hfin
      push Not at hfin
      choose M_bd hM_bd using fun m : Fin (N + 1) => hfin m.1 (Nat.lt_succ_iff.mp m.2)
      let M_all : ℕ := max K₀ (Finset.univ.sup M_bd)
      have hm_le : idx (negPt M_all) ≤ N := hidx_le M_all (le_max_left _ _)
      let m_fin : Fin (N + 1) := ⟨idx (negPt M_all), Nat.lt_succ_of_le hm_le⟩
      have hge : M_bd m_fin ≤ M_all := le_trans (Finset.le_sup (Finset.mem_univ m_fin)) (le_max_right _ _)
      exact hM_bd m_fin M_all hge rfl
    rcases hex_inf with ⟨m, _, hinf_m⟩
    let kseq : ℕ → ℕ := fun j =>
      Nat.rec (Classical.choose (hinf_m 0))
        (fun _ prev => Classical.choose (hinf_m (prev + 1))) j
    have hkseq_mono : StrictMono kseq :=
      strictMono_nat_of_lt_succ fun j =>
        Nat.succ_le_iff.mp (Classical.choose_spec (hinf_m (kseq j + 1))).1
    have hkseq_idx : ∀ j : ℕ, idx (negPt (kseq j)) = m := by
      intro j
      cases j with
      | zero => exact (Classical.choose_spec (hinf_m 0)).2
      | succ j => exact (Classical.choose_spec (hinf_m (kseq j + 1))).2
    let xseq : ℕ → SpacetimePt4 := fun j => (B m).e (negPt (kseq j))
    have hxseq_cb : ∀ j : ℕ, xseq j ∈ Metric.closedBall (B m).x₀ (4 * (B m).r) := by
      intro j
      have hpU : negPt (kseq j) ∈ U_cov m := hkseq_idx j ▸ hidx_mem (negPt (kseq j))
      exact Metric.mem_closedBall.mpr
        (le_trans (Metric.mem_ball.mp hpU.2).le (by linarith [(B m).hr_pos]))
    obtain ⟨x_lim, hx_lim_cb, ψ_sub, hψ_mono, hx_tend⟩ :=
      (isCompact_closedBall (B m).x₀ (4 * (B m).r)).tendsto_subseq hxseq_cb
    let y_lim : SpacetimePt4 := x_lim - (2 * (B m).r) • (B m).v₀
    have hy_tend : Tendsto (fun l => xseq (ψ_sub l) - (2 * (B m).r) • (B m).v₀)
        atTop (nhds y_lim) := hx_tend.sub tendsto_const_nhds
    have hy_cb_all : ∀ l : ℕ,
        xseq (ψ_sub l) - (2 * (B m).r) • (B m).v₀ ∈ Metric.closedBall (B m).x₀ (4 * (B m).r) := by
      intro l
      have hpU : negPt (kseq (ψ_sub l)) ∈ U_cov m :=
        hkseq_idx (ψ_sub l) ▸ hidx_mem (negPt (kseq (ψ_sub l)))
      have hd : dist (xseq (ψ_sub l)) (B m).x₀ < (B m).r := Metric.mem_ball.mp hpU.2
      rw [Metric.mem_closedBall]
      calc dist (xseq (ψ_sub l) - (2 * (B m).r) • (B m).v₀) (B m).x₀
          ≤ dist (xseq (ψ_sub l) - (2 * (B m).r) • (B m).v₀) (xseq (ψ_sub l)) +
              dist (xseq (ψ_sub l)) (B m).x₀ := dist_triangle _ _ _
        _ = 2 * (B m).r + dist (xseq (ψ_sub l)) (B m).x₀ := by
            rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
              abs_of_pos (by linarith [(B m).hr_pos]), (B m).hv₀_norm, mul_one]
        _ ≤ 4 * (B m).r := by linarith [hd.le, (B m).hr_pos]
    have hy_lim_cb : y_lim ∈ Metric.closedBall (B m).x₀ (4 * (B m).r) :=
      Metric.isClosed_closedBall.mem_of_tendsto hy_tend (Eventually.of_forall hy_cb_all)
    have hsymm_x : Tendsto (fun l => negPt (kseq (ψ_sub l))) atTop
        (nhds ((B m).e.symm x_lim)) := by
      have h1 := ((B m).e.continuousOn_symm.continuousAt
        ((B m).e.open_target.mem_nhds ((B m).hball_sub hx_lim_cb))).tendsto.comp hx_tend
      refine h1.congr fun l => ?_
      have hpU : negPt (kseq (ψ_sub l)) ∈ U_cov m :=
        hkseq_idx (ψ_sub l) ▸ hidx_mem (negPt (kseq (ψ_sub l)))
      exact (B m).e.left_inv hpU.1
    have hsymm_y : Tendsto (fun l => negPt (kseq (ψ_sub l) + 1)) atTop
        (nhds ((B m).e.symm y_lim)) := by
      have h1 := ((B m).e.continuousOn_symm.continuousAt
        ((B m).e.open_target.mem_nhds ((B m).hball_sub hy_lim_cb))).tendsto.comp hy_tend
      refine h1.congr fun l => ?_
      dsimp only [Function.comp_apply, negPt]
      rw [Function.iterate_succ_apply']
      dsimp only [stepBwd, xseq]
      rw [hkseq_idx (ψ_sub l)]
    have hq_x : (B m).e.symm x_lim = q :=
      tendsto_nhds_unique hsymm_x (hneg_tend.comp (hkseq_mono.comp hψ_mono).tendsto_atTop)
    have hq_y : (B m).e.symm y_lim = q :=
      tendsto_nhds_unique hsymm_y
        (hneg_tend.comp ((tendsto_add_atTop_nat 1).comp (hkseq_mono.comp hψ_mono).tendsto_atTop))
    have hxy_eq : x_lim = y_lim := by
      have hs : (B m).e.symm x_lim = (B m).e.symm y_lim := hq_x.trans hq_y.symm
      calc x_lim = (B m).e ((B m).e.symm x_lim) := ((B m).e.right_inv ((B m).hball_sub hx_lim_cb)).symm
        _ = (B m).e ((B m).e.symm y_lim) := congrArg (B m).e hs
        _ = y_lim := (B m).e.right_inv ((B m).hball_sub hy_lim_cb)
    have hnorm0 : ‖x_lim - y_lim‖ = 0 := by rw [hxy_eq, sub_self, norm_zero]
    have hnorm2r : ‖x_lim - y_lim‖ = 2 * (B m).r := by
      dsimp only [y_lim]
      rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith [(B m).hr_pos]), (B m).hv₀_norm, mul_one]
    linarith [(B m).hr_pos, hnorm0, hnorm2r]
  -- Assemble `IsInextendibleCausalCurveAtlas4` and `[0, 1]` straight-segment data.
  have hΓ_inext : IsInextendibleCausalCurveAtlas4 dev.atlas dev.gChart dev.timeVec Γ :=
    { continuous_γ := hΓ_cont
      locally_lipschitz := fun e he s₁ s₂ hs₁₂ hmaps =>
        (hΓ_seg_any s₁ s₂ hs₁₂).locally_lipschitz e he s₁ s₂ le_rfl hs₁₂ le_rfl hmaps
      ae_future_causal := fun e he => by
        have hcov_z : ∀ z : ℤ, ∀ᵐ s : ℝ ∂volume,
            s ∈ Ioo ((z : ℝ) - 1) ((z : ℝ) + 2) → Γ s ∈ e.source →
            let v : Fin 4 → ℝ := fun μ => deriv (fun r => e (Γ r) μ) s
            dotProduct v ((dev.gChart e (e (Γ s))).mulVec v) ≤ 0 ∧
            dotProduct v ((dev.gChart e (e (Γ s))).mulVec (dev.timeVec e (e (Γ s)))) < 0 := fun z =>
          (hΓ_seg_any ((z : ℝ) - 1) ((z : ℝ) + 2) (by linarith)).ae_future_causal e he
        filter_upwards [ae_all_iff.mpr hcov_z] with s hs hs_src
        have hmem : s ∈ Ioo ((⌊s⌋ : ℝ) - 1) ((⌊s⌋ : ℝ) + 2) :=
          ⟨by linarith [Int.floor_le s], by linarith [Int.lt_floor_add_one s]⟩
        exact hs ⌊s⌋ hmem hs_src
      future_inextendible := hnot_top
      past_inextendible := hnot_bot }
  let n₀ := idx m₀
  have hm₀_U : m₀ ∈ U_cov n₀ := hidx_mem m₀
  refine ⟨Γ, B n₀, (B n₀).e m₀ + (2 * (B n₀).r) • (B n₀).v₀, hΓ_inext, ?_,
    hm₀_U.1, hm₀_U.2, rfl, ?_⟩
  · have h : Γ 0 = Γ_int 0 0 := hΓ_eq_on_unit 0 ⟨by norm_num, by norm_num⟩
    rw [h]
    change segFwd (posPt 0) (0 - ((0 : ℕ) : ℝ)) = m₀
    rw [Nat.cast_zero, sub_zero, (hsegFwd_causal 0).2.1]
    rfl
  · intro s hs
    have h : Γ s = Γ_int 0 s := hΓ_eq_on_unit 0 (by simpa using hs)
    rw [h]
    change segFwd (posPt 0) (s - ((0 : ℕ) : ℝ)) = _
    rw [Nat.cast_zero, sub_zero]
    rfl

/-- **Acausality of `dev.cauchySlice`**: no non-trivial future-directed causal curve connects two
points of `dev.cauchySlice` in a second-countable Hausdorff 4D vacuum development `(M, dev)`. -/
theorem cauchySlice_isAcausal {M : Type*}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    (dev : VacuumDevelopment4 M) :
    IsAcausalSet4 dev dev.cauchySlice := by
  intro p hp q hq ⟨a, b, γ, hab, hseg, hγa, hγb⟩
  obtain ⟨Γ_p, _, _, hΓ_p, hΓ_p0, _, _, _, _⟩ := exists_inextendible_timelike_curve_through dev p
  obtain ⟨Γ_q, _, _, hΓ_q, hΓ_q0, _, _, _, _⟩ := exists_inextendible_timelike_curve_through dev q
  -- Concatenate `s ≤ a ↦ Γ_p (s - a)`, `a ≤ s ≤ b ↦ γ s`, `b < s ↦ Γ_q (s - b)`.
  let Γ_left : ℝ → M := fun s => Γ_p (s + (-a))
  let Γ_right : ℝ → M := fun s => Γ_q (s + (-b))
  let Γ_mid : ℝ → M := fun s => if s ≤ b then γ s else Γ_right s
  let Γ_full : ℝ → M := fun s => if s ≤ a then Γ_left s else Γ_mid s
  have hshift_seg : ∀ (Γ₀ : ℝ → M),
      IsInextendibleCausalCurveAtlas4 dev.atlas dev.gChart dev.timeVec Γ₀ →
      ∀ (c u₁ u₂ : ℝ), u₁ ≤ u₂ →
        IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec u₁ u₂ (fun s => Γ₀ (s + (-c))) := by
    intro Γ₀ hΓ₀ c u₁ u₂ hu₁₂
    have hbase := hΓ₀.segment (a := u₁ + (-c)) (b := u₂ + (-c)) (by linarith)
    have hcd_φ : ContDiff ℝ 1 (fun s : ℝ => s + (-c)) := contDiff_id.add contDiff_const
    have hpos_φ : ∀ t : ℝ, 0 < deriv (fun s : ℝ => s + (-c)) t := by
      intro t
      have hd : HasDerivAt (fun s : ℝ => s + (-c)) 1 t :=
        (hasDerivAt_id t).add_const (-c)
      rw [hd.deriv]; exact zero_lt_one
    exact hbase.comp_contDiff_strictMono hu₁₂ hcd_φ hpos_φ rfl rfl
  have hseg_any : ∀ u₁ u₂ : ℝ, u₁ ≤ u₂ →
      IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec u₁ u₂ Γ_full := by
    intro u₁ u₂ hu₁₂
    let L := min u₁ a - 1
    let R := max u₂ b + 1
    have hLa : L ≤ a := by dsimp only [L]; linarith [min_le_right u₁ a]
    have hbR : b ≤ R := by dsimp only [R]; linarith [le_max_right u₂ b]
    have hs1 := hshift_seg Γ_p hΓ_p a L a hLa
    have hs3 := hshift_seg Γ_q hΓ_q b b R hbR
    have hs23 := hseg.concat hs3 (by rw [add_neg_cancel, hγb, hΓ_q0])
    have hs123 := hs1.concat hs23 (by
      rw [add_neg_cancel, hΓ_p0]
      simp only [hab.le, ↓reduceIte, hγa])
    exact hs123.restrict (by dsimp only [L]; linarith [min_le_left u₁ a]) hu₁₂
      (by dsimp only [R]; linarith [le_max_left u₂ b])
  have hΓ_cont : Continuous Γ_full := by
    rw [continuous_iff_continuousAt]
    intro s
    exact ((hseg_any (s - 1) (s + 1) (by linarith)).continuousOn.continuousAt
      (Icc_mem_nhds (by linarith) (by linarith)))
  have hnot_top : ¬ ∃ m : M, Tendsto Γ_full atTop (nhds m) := by
    rintro ⟨m, hm_tend⟩
    apply hΓ_q.future_inextendible
    refine ⟨m, ?_⟩
    have hc : Tendsto (fun t : ℝ => t + b) atTop atTop := tendsto_atTop_add_const_right atTop b tendsto_id
    have ht := hm_tend.comp hc
    refine ht.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht_pos
    have htb : ¬ (t + b ≤ b) := by linarith
    have hta : ¬ (t + b ≤ a) := by linarith [hab]
    dsimp only [Function.comp_apply, Γ_full, Γ_mid, Γ_right]
    simp only [hta, htb, ↓reduceIte]
    rw [show t + b + -b = t by ring]
  have hnot_bot : ¬ ∃ m : M, Tendsto Γ_full atBot (nhds m) := by
    rintro ⟨m, hm_tend⟩
    apply hΓ_p.past_inextendible
    refine ⟨m, ?_⟩
    have hc : Tendsto (fun t : ℝ => t + a) atBot atBot := tendsto_atBot_add_const_right atBot a tendsto_id
    have ht := hm_tend.comp hc
    refine ht.congr' ?_
    filter_upwards [Filter.eventually_lt_atBot (0 : ℝ)] with t ht_neg
    have hta : t + a ≤ a := by linarith
    dsimp only [Function.comp_apply, Γ_full, Γ_left]
    simp only [hta, ↓reduceIte]
    rw [show t + a + -a = t by ring]
  have hΓ_inext : IsInextendibleCausalCurveAtlas4 dev.atlas dev.gChart dev.timeVec Γ_full :=
    { continuous_γ := hΓ_cont
      locally_lipschitz := fun e he s₁ s₂ hs₁₂ hmaps =>
        (hseg_any s₁ s₂ hs₁₂).locally_lipschitz e he s₁ s₂ le_rfl hs₁₂ le_rfl hmaps
      ae_future_causal := fun e he => by
        have hcov_z : ∀ z : ℤ, ∀ᵐ s : ℝ ∂volume,
            s ∈ Ioo ((z : ℝ) - 1) ((z : ℝ) + 2) → Γ_full s ∈ e.source →
            let v : Fin 4 → ℝ := fun μ => deriv (fun r => e (Γ_full r) μ) s
            dotProduct v ((dev.gChart e (e (Γ_full s))).mulVec v) ≤ 0 ∧
            dotProduct v ((dev.gChart e (e (Γ_full s))).mulVec (dev.timeVec e (e (Γ_full s)))) < 0 :=
          fun z => (hseg_any ((z : ℝ) - 1) ((z : ℝ) + 2) (by linarith)).ae_future_causal e he
        filter_upwards [ae_all_iff.mpr hcov_z] with s hs hs_src
        exact hs ⌊s⌋ ⟨by linarith [Int.floor_le s], by linarith [Int.lt_floor_add_one s]⟩ hs_src
      future_inextendible := hnot_top
      past_inextendible := hnot_bot }
  obtain ⟨s_uniq, _, huniq⟩ := dev.cauchy_property Γ_full hΓ_inext
  have ha_mem : Γ_full a ∈ dev.cauchySlice := by
    dsimp only [Γ_full, Γ_left]
    simp only [le_rfl, ↓reduceIte, add_neg_cancel, hΓ_p0]
    exact hp
  have hb_mem : Γ_full b ∈ dev.cauchySlice := by
    dsimp only [Γ_full, Γ_mid]
    simp only [not_le_of_gt hab, le_rfl, ↓reduceIte, hγb]
    exact hq
  have ha_eq : a = s_uniq := huniq a ha_mem
  have hb_eq : b = s_uniq := huniq b hb_mem
  linarith [hab, ha_eq, hb_eq]

/-- **Open Past Neighborhood of `dev.cauchySlice` Along Any Causal Segment Ending on `Σ`**:
If `β : [a, b] → M` (`a < b`) is a `IsFutureCausalSegmentAtlas4` with `β b ∈ dev.cauchySlice`,
then there exist `s₁ ∈ [a, b)` and an open neighborhood `V ∈ nhds (β s₁)` such that every `m ∈ V`
reaches `dev.cauchySlice` via a non-trivial future-directed causal curve. -/
lemma exists_open_nbhd_reaching_cauchySlice_of_segment_end {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {a b : ℝ} (hab : a < b) {β : ℝ → M}
    (hβ : IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec a b β)
    (hβb : β b ∈ dev.cauchySlice) :
    ∃ s₁ ∈ Ico a b, ∃ V : Set M, IsOpen V ∧ β s₁ ∈ V ∧
      ∀ m ∈ V, ∃ q_sl ∈ dev.cauchySlice, HasFutureCausalCurve4 dev m q_sl := by
  let q_star : M := β b
  obtain ⟨e_sl, he_sl_comp, hq_src, hslice_img, hposDef_slice⟩ :=
    dev.spacelike_cauchySlice q_star hβb
  let x_star : SpacetimePt4 := e_sl q_star
  have hx_tgt : x_star ∈ e_sl.target := e_sl.map_source hq_src
  have hx_zero : x_star 0 = 0 := by
    have hmem : x_star ∈ e_sl '' (e_sl.source ∩ dev.cauchySlice) := ⟨q_star, ⟨hq_src, hβb⟩, rfl⟩
    rw [hslice_img] at hmem
    exact hmem.2
  let g_sl : Sym2Field4 := dev.pullbackMetric e_sl.symm
  have hvac_sl : SatisfiesEinsteinVacuum4 g_sl e_sl.target :=
    satisfiesEinsteinVacuum4_pullbackMetric_of_compatible dev he_sl_comp e_sl.open_target
      Subset.rfl fun _ _ => rfl
  have hg_cd : ∀ α ν, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g_sl x α ν) e_sl.target :=
    contDiffOn_pullbackMetric_of_compatible dev he_sl_comp e_sl.open_target
      Subset.rfl fun _ _ => rfl
  have htp_cont : ∀ V_vec : Fin 4 → ℝ,
      ContinuousOn (fun x => dev.pullbackTimePairing e_sl.symm x V_vec) e_sl.target :=
    fun _ => continuousOn_pullbackTimePairing_of_compatible dev he_sl_comp e_sl.open_target
      Subset.rfl (fun _ _ => rfl) (fun _ => continuousOn_const)
  -- Construct a future-timelike vector `T_*` at `x_star` in `e_sl` by pulling back `dev.timeVec e₀` from an atlas chart `e₀`.
  obtain ⟨e₀, he₀, hq_src₀⟩ := dev.atlas.covers q_star
  have hsymm_q : e_sl.symm x_star = q_star := e_sl.left_inv hq_src
  have hdet_unit : IsUnit (jacMatrix4 (e₀ ∘ e_sl.symm) x_star).det := by
    have hU_tr_open : IsOpen (e_sl.symm ⁻¹' e₀.source ∩ e_sl.target) := by
      rw [inter_comm]
      exact e_sl.continuousOn_symm.isOpen_inter_preimage e_sl.open_target e₀.open_source
    have hx_U_tr : x_star ∈ e_sl.symm ⁻¹' e₀.source ∩ e_sl.target :=
      ⟨show e_sl.symm x_star ∈ e₀.source by rw [hsymm_q]; exact hq_src₀, hx_tgt⟩
    have hcd1 : ContDiffOn ℝ (1 : ℕ) (e₀ ∘ e_sl.symm) (e_sl.symm ⁻¹' e₀.source ∩ e_sl.target) :=
      (he_sl_comp.contDiff_to_atlas e₀ he₀).of_le (by simp)
    have hdiff_x : DifferentiableAt ℝ (e₀ ∘ e_sl.symm) x_star :=
      (hcd1.differentiableOn (by simp)).differentiableAt (hU_tr_open.mem_nhds hx_U_tr)
    rw [isUnit_iff_ne_zero, jacMatrix4_det_eq_linearMap_det hdiff_x]
    exact ne_of_gt (he_sl_comp.orient_to_atlas e₀ he₀ x_star hx_U_tr)
  let J_inv := (jacMatrix4 (e₀ ∘ e_sl.symm) x_star)⁻¹
  let T_vec : Fin 4 → ℝ := J_inv.mulVec (dev.timeVec e₀ (e₀ q_star))
  let T_pt : SpacetimePt4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm T_vec
  have hJ_T : (jacMatrix4 (e₀ ∘ e_sl.symm) x_star).mulVec T_vec = dev.timeVec e₀ (e₀ q_star) := by
    dsimp only [T_vec, J_inv]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_unit, Matrix.one_mulVec]
  have hpm_x := pullbackMetric_eq_chart_pullback dev he_sl_comp e_sl.open_target Subset.rfl
    (fun _ _ => rfl) hx_tgt he₀ (by rw [hsymm_q]; exact hq_src₀)
  have hpt_x := pullbackTimePairing_eq_chart_pullback dev he_sl_comp e_sl.open_target Subset.rfl
    (fun _ _ => rfl) hx_tgt he₀ (by rw [hsymm_q]; exact hq_src₀) T_vec
  have hT_tl_x : dotProduct T_vec ((g_sl x_star).mulVec T_vec) < 0 := by
    change dotProduct T_vec ((dev.pullbackMetric e_sl.symm x_star).mulVec T_vec) < 0
    rw [hpm_x, ← pullbackSym2Field4_quad_eq, hJ_T]
    simp only [Function.comp_apply, hsymm_q]
    exact dev.timelike_timeVec e₀ he₀ (e₀ q_star) (e₀.map_source hq_src₀)
  have hT_tp_x : dev.pullbackTimePairing e_sl.symm x_star T_vec < 0 := by
    rw [hpt_x, hJ_T, hsymm_q]
    exact dev.timelike_timeVec e₀ he₀ (e₀ q_star) (e₀.map_source hq_src₀)
  -- Non-zero causal vectors at `x_star` cannot have `0`-th component equal to `0` since `admSpatialBlock4` is `PosDef`.
  have hcausal_zero_ne : ∀ v : Fin 4 → ℝ, v ≠ 0 →
      dotProduct v ((g_sl x_star).mulVec v) ≤ 0 → v 0 ≠ 0 := by
    intro v hv_ne hgv hv0
    let w : Fin 3 → ℝ := fun i => v (spatialIdx4 i)
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hv_ne
      ext μ
      fin_cases μ
      · exact hv0
      · exact congrFun hw0 0
      · exact congrFun hw0 1
      · exact congrFun hw0 2
    have hquad_eq : dotProduct v ((g_sl x_star).mulVec v) =
        dotProduct w ((admSpatialBlock4 g_sl x_star).mulVec w) := by
      dsimp only [dotProduct, Matrix.mulVec, admSpatialBlock4, Matrix.of_apply, w]
      simp only [Fin.sum_univ_four, Fin.sum_univ_three]
      have hs0 : spatialIdx4 0 = 1 := rfl
      have hs1 : spatialIdx4 1 = 2 := rfl
      have hs2 : spatialIdx4 2 = 3 := rfl
      rw [hs0, hs1, hs2, hv0]
      ring
    have hw_pos : 0 < dotProduct w ((admSpatialBlock4 g_sl x_star).mulVec w) := by
      have hp := (hposDef_slice x_star hx_tgt hx_zero).dotProduct_mulVec_pos hw_ne
      dsimp only [star, id] at hp
      exact hp
    linarith [hgv, hquad_eq, hw_pos]
  have hT_ne : T_vec ≠ 0 := by
    intro h0; rw [h0] at hT_tl_x; simp at hT_tl_x
  have hT0_ne : T_vec 0 ≠ 0 := hcausal_zero_ne T_vec hT_ne hT_tl_x.le
  let σ_sgn : ℝ := if 0 < T_vec 0 then 1 else -1
  have hσ_T0_pos : 0 < σ_sgn * T_vec 0 := by
    dsimp only [σ_sgn]
    split_ifs with hpos
    · linarith
    · have hneg : T_vec 0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hT0_ne
      linarith
  -- Every future-causal unit vector `v` at `x_star` has `0 < σ_sgn * v 0` (by connecting `v` to `T_vec`).
  have hcone_sgn_x : ∀ v : SpacetimePt4, ‖v‖ = 1 →
      dotProduct (fun μ => v μ) ((g_sl x_star).mulVec (fun μ => v μ)) ≤ 0 →
      dev.pullbackTimePairing e_sl.symm x_star (fun μ => v μ) ≤ 0 →
      0 < σ_sgn * v 0 := by
    intro v hv1 hgv htpv
    let fv : Fin 4 → ℝ := fun μ => v μ
    -- Also normalize `T_vec` to unit timelike `u_star` to see `g_sl(fv, T_vec) < 0`.
    let normT := Real.sqrt (- dotProduct T_vec ((g_sl x_star).mulVec T_vec))
    have hnormT_pos : 0 < normT := Real.sqrt_pos.mpr (neg_pos.mpr hT_tl_x)
    let u_star : Fin 4 → ℝ := normT⁻¹ • T_vec
    have hu_unit : dotProduct u_star ((g_sl x_star).mulVec u_star) = -1 := by
      dsimp only [u_star, normT]
      rw [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      set S := - dotProduct T_vec ((g_sl x_star).mulVec T_vec)
      have hss : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt (neg_pos.mpr hT_tl_x).le
      have hdot : dotProduct T_vec ((g_sl x_star).mulVec T_vec) = -S := by dsimp only [S]; ring
      rw [hdot]
      calc (Real.sqrt S)⁻¹ * ((Real.sqrt S)⁻¹ * (-S))
          = - ((Real.sqrt S * Real.sqrt S)⁻¹ * S) := by rw [mul_inv]; ring
        _ = -1 := by rw [hss, inv_mul_cancel₀ (neg_pos.mpr hT_tl_x).ne']
    -- Notice `pullbackTimePairing e_sl.symm x_star fv ≤ 0` and `J fv` is causal in `e₀`!
    have hJfv_tp : dotProduct ((jacMatrix4 (e₀ ∘ e_sl.symm) x_star).mulVec fv)
        ((dev.gChart e₀ (e₀ q_star)).mulVec (dev.timeVec e₀ (e₀ q_star))) ≤ 0 := by
      have hp := pullbackTimePairing_eq_chart_pullback dev he_sl_comp e_sl.open_target Subset.rfl
        (fun _ _ => rfl) hx_tgt he₀ (by rw [hsymm_q]; exact hq_src₀) fv
      rw [hsymm_q] at hp; rwa [← hp]
    have hfv_T_le : dotProduct fv ((g_sl x_star).mulVec T_vec) ≤ 0 := by
      change dotProduct fv ((dev.pullbackMetric e_sl.symm x_star).mulVec T_vec) ≤ 0
      rw [hpm_x, pullbackSym2Field4_eq_matrix_mul]
      simp only [Function.comp_apply, hsymm_q]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hJ_T,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      exact hJfv_tp
    -- Along `θ ∈ [0, 1]`, `w_θ = (1 - θ) fv + θ T_vec` is nonzero and causal (`g_sl(w_θ, w_θ) ≤ 0`), so `w_θ 0 ≠ 0`.
    have hsym_sl : (g_sl x_star).IsSymm := hvac_sl.lorentzian.symm x_star hx_tgt
    have hno_zero : ∀ θ ∈ Icc (0 : ℝ) 1, ((1 - θ) * fv 0 + θ * T_vec 0) ≠ 0 := by
      intro θ hθ
      let w : Fin 4 → ℝ := (1 - θ) • fv + θ • T_vec
      have hw0_eq : w 0 = (1 - θ) * fv 0 + θ * T_vec 0 := by simp [w]
      rw [← hw0_eq]
      have hgw : dotProduct w ((g_sl x_star).mulVec w) ≤ 0 := by
        have hsym_ft : dotProduct T_vec ((g_sl x_star).mulVec fv) =
            dotProduct fv ((g_sl x_star).mulVec T_vec) := by
          rw [Matrix.dotProduct_mulVec]
          conv_lhs => rw [← hsym_sl.eq]
          rw [Matrix.vecMul_transpose, dotProduct_comm]
        dsimp only [w]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
          dotProduct_add, add_dotProduct, add_dotProduct,
          dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
          smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct, hsym_ft]
        simp only [smul_eq_mul]
        have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
        have h2 : 0 ≤ θ := hθ.1
        nlinarith [hgv, hT_tl_x, hfv_T_le, mul_nonneg h1 h2, sq_nonneg (1 - θ), sq_nonneg θ]
      have hw_ne : w ≠ 0 := by
        by_cases hθ0 : θ = 0
        · subst hθ0
          have hw_fv : w = fv := by ext μ; simp [w]
          rw [hw_fv]
          intro h0
          have hn : ‖v‖ = 0 := by
            rw [EuclideanSpace.norm_eq]
            have hs : (∑ i : Fin 4, ‖v i‖ ^ 2) = 0 :=
              Finset.sum_eq_zero fun i _ => by
                have hi : v i = 0 := congrFun h0 i
                rw [hi]; simp
            rw [hs, Real.sqrt_zero]
          linarith [hv1, hn]
        · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hθ0)
          -- For `θ > 0`, `g_sl(w, w) < 0` strictly!
          intro h0
          have hgw_neg : dotProduct w ((g_sl x_star).mulVec w) < 0 := by
            have hsym_ft : dotProduct T_vec ((g_sl x_star).mulVec fv) =
                dotProduct fv ((g_sl x_star).mulVec T_vec) := by
              rw [Matrix.dotProduct_mulVec]
              conv_lhs => rw [← hsym_sl.eq]
              rw [Matrix.vecMul_transpose, dotProduct_comm]
            dsimp only [w]
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
              dotProduct_add, add_dotProduct, add_dotProduct,
              dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
              smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct, hsym_ft]
            simp only [smul_eq_mul]
            have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
            nlinarith [hgv, hT_tl_x, hfv_T_le, mul_nonneg h1 hθ_pos.le, sq_nonneg (1 - θ),
              sq_pos_of_pos hθ_pos]
          rw [h0] at hgw_neg; simp at hgw_neg
      exact hcausal_zero_ne w hw_ne hgw
    by_contra hnot_pos
    have hle : σ_sgn * fv 0 ≤ 0 := not_lt.mp hnot_pos
    -- By IVT on `ϕ(θ) := σ_sgn * ((1 - θ) * fv 0 + θ * T_vec 0)`, `ϕ 0 ≤ 0 < ϕ 1`, so `ϕ θ = 0` for some `θ ∈ [0, 1]`.
    let ϕ : ℝ → ℝ := fun θ => σ_sgn * ((1 - θ) * fv 0 + θ * T_vec 0)
    have hϕ_cont : ContinuousOn ϕ (Icc 0 1) :=
      (continuous_const.mul (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const))).continuousOn
    have h0_mem : (0 : ℝ) ∈ Icc (ϕ 0) (ϕ 1) :=
      ⟨by dsimp only [ϕ]; simpa using hle, by dsimp only [ϕ]; simpa using hσ_T0_pos.le⟩
    obtain ⟨θ₀, hθ₀_mem, hϕ_zero⟩ := intermediate_value_Icc zero_le_one hϕ_cont h0_mem
    have hσ_ne : σ_sgn ≠ 0 := by
      dsimp only [σ_sgn]; split_ifs <;> norm_num
    have hlin_zero : (1 - θ₀) * fv 0 + θ₀ * T_vec 0 = 0 :=
      (mul_eq_zero.mp hϕ_zero).resolve_left hσ_ne
    exact hno_zero θ₀ hθ₀_mem hlin_zero
  -- By compactness of `sphere 0 1`, find `r_sl > 0` (`closedBall x_star (2 * r_sl) ⊆ e_sl.target`) so that
  -- on `closedBall x_star (2 * r_sl)`, `T_vec` is future-timelike and every future-causal `w ≠ 0` has `0 < σ_sgn * w 0`.
  obtain ⟨r_tgt, hrtgt_pos, hrtgt_sub⟩ := Metric.isOpen_iff.mp e_sl.open_target x_star hx_tgt
  have hT_cont1 : ContinuousAt (fun x => dotProduct T_vec ((g_sl x).mulVec T_vec)) x_star := by
    dsimp only [dotProduct, Matrix.mulVec]
    exact tendsto_finsetSum _ fun α _ =>
      tendsto_const_nhds.mul (tendsto_finsetSum _ fun ν _ =>
        ((hg_cd α ν).continuousOn.continuousAt (e_sl.open_target.mem_nhds hx_tgt)).mul
          tendsto_const_nhds)
  have hT_cont2 : ContinuousAt (fun x => dev.pullbackTimePairing e_sl.symm x T_vec) x_star :=
    (htp_cont T_vec).continuousAt (e_sl.open_target.mem_nhds hx_tgt)
  have hev_T : ∀ᶠ x in nhds x_star,
      dotProduct T_vec ((g_sl x).mulVec T_vec) < 0 ∧
      dev.pullbackTimePairing e_sl.symm x T_vec < 0 :=
    (hT_cont1.eventually (gt_mem_nhds hT_tl_x)).and (hT_cont2.eventually (gt_mem_nhds hT_tp_x))
  have hev_sgn : ∀ᶠ x in nhds x_star, ∀ w : SpacetimePt4, ‖w‖ = 1 →
      dotProduct (fun μ => w μ) ((g_sl x).mulVec (fun μ => w μ)) ≤ 0 →
      dev.pullbackTimePairing e_sl.symm x (fun μ => w μ) ≤ 0 →
      0 < σ_sgn * w 0 := by
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hex_n : ∀ n : ℕ, ∃ x ∈ Metric.ball x_star (r_tgt / ((n : ℝ) + 2)),
        ∃ w ∈ Metric.sphere (0 : SpacetimePt4) 1,
          dotProduct (fun μ => w μ) ((g_sl x).mulVec (fun μ => w μ)) ≤ 0 ∧
          dev.pullbackTimePairing e_sl.symm x (fun μ => w μ) ≤ 0 ∧
          σ_sgn * w 0 ≤ 0 := by
      intro n
      have hb : Metric.ball x_star (r_tgt / ((n : ℝ) + 2)) ∈ nhds x_star :=
        Metric.ball_mem_nhds x_star (div_pos hrtgt_pos (by positivity))
      obtain ⟨x, hfx, hxb⟩ := (hnot.and_eventually hb).exists
      push Not at hfx
      rcases hfx with ⟨w, hw1, hgw, htw, hsw⟩
      exact ⟨x, hxb, w, by simpa using hw1, hgw, htw, hsw⟩
    choose xn hxn_b wn hwn_s hgw_n htw_n hsw_n using hex_n
    have hxn_tend : Tendsto xn atTop (nhds x_star) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (r_tgt / ε)
      refine ⟨N, fun n hn => lt_trans (Metric.mem_ball.mp (hxn_b n)) ?_⟩
      have h1 : r_tgt / ε < (n : ℝ) + 2 := lt_trans hN (by exact_mod_cast (by omega : N < n + 2))
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr
        (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp h1)
    obtain ⟨w_lim, hw_lim_s, φ_sub, hφ_mono, hwn_tend⟩ :=
      (isCompact_sphere (0 : SpacetimePt4) 1).tendsto_subseq hwn_s
    have hxn_sub : Tendsto (xn ∘ φ_sub) atTop (nhds x_star) := hxn_tend.comp hφ_mono.tendsto_atTop
    have hg_lim : dotProduct (fun μ => w_lim μ) ((g_sl x_star).mulVec (fun μ => w_lim μ)) ≤ 0 := by
      have htq : Tendsto
          (fun k => dotProduct (fun μ => (wn (φ_sub k)) μ)
            ((g_sl (xn (φ_sub k))).mulVec (fun μ => (wn (φ_sub k)) μ)))
          atTop (nhds (dotProduct (fun μ => w_lim μ) ((g_sl x_star).mulVec (fun μ => w_lim μ)))) := by
        dsimp only [dotProduct, Matrix.mulVec]
        refine tendsto_finsetSum _ fun α _ =>
          (((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).continuous.tendsto w_lim).comp hwn_tend).mul
            (tendsto_finsetSum _ fun ν _ =>
              (((hg_cd α ν).continuousOn.continuousAt (e_sl.open_target.mem_nhds hx_tgt)).tendsto.comp
                hxn_sub).mul
                (((EuclideanSpace.proj ν : SpacetimePt4 →L[ℝ] ℝ).continuous.tendsto w_lim).comp
                  hwn_tend))
      exact le_of_tendsto htq (Eventually.of_forall fun k => hgw_n (φ_sub k))
    have htp_lim : dev.pullbackTimePairing e_sl.symm x_star (fun μ => w_lim μ) ≤ 0 := by
      -- Express `pullbackTimePairing` on `nhds x_star` in `e₀` where it is bilinear in `(x, w)`.
      have hsrc_ev : ∀ᶠ k in atTop, e_sl.symm (xn (φ_sub k)) ∈ e₀.source ∧ xn (φ_sub k) ∈ e_sl.target := by
        have hc : ContinuousAt e_sl.symm x_star :=
          e_sl.continuousOn_symm.continuousAt (e_sl.open_target.mem_nhds hx_tgt)
        exact ((hc.tendsto.comp hxn_sub).eventually
          (e₀.open_source.mem_nhds (by rw [hsymm_q]; exact hq_src₀))).and
          (hxn_sub.eventually (e_sl.open_target.mem_nhds hx_tgt))
      have ht_e₀ : Tendsto
          (fun k => dotProduct
            ((jacMatrix4 (e₀ ∘ e_sl.symm) (xn (φ_sub k))).mulVec (fun μ => (wn (φ_sub k)) μ))
            ((dev.gChart e₀ (e₀ (e_sl.symm (xn (φ_sub k))))).mulVec
              (dev.timeVec e₀ (e₀ (e_sl.symm (xn (φ_sub k)))))))
          atTop
          (nhds (dotProduct ((jacMatrix4 (e₀ ∘ e_sl.symm) x_star).mulVec (fun μ => w_lim μ))
            ((dev.gChart e₀ (e₀ (e_sl.symm x_star))).mulVec
              (dev.timeVec e₀ (e₀ (e_sl.symm x_star)))))) := by
        let U_tr : Set SpacetimePt4 := e_sl.symm ⁻¹' e₀.source ∩ e_sl.target
        have hU_open : IsOpen U_tr := by
          rw [show U_tr = e_sl.target ∩ e_sl.symm ⁻¹' e₀.source from inter_comm _ _]
          exact e_sl.continuousOn_symm.isOpen_inter_preimage e_sl.open_target e₀.open_source
        have hx_U : x_star ∈ U_tr := ⟨by rw [mem_preimage, hsymm_q]; exact hq_src₀, hx_tgt⟩
        have htr_cd : ContDiffOn ℝ (⊤ : ℕ∞) (e₀ ∘ e_sl.symm) U_tr :=
          he_sl_comp.contDiff_to_atlas e₀ he₀
        have hjac_cont : ∀ μ α, ContinuousAt (fun x => jacMatrix4 (e₀ ∘ e_sl.symm) x μ α) x_star := by
          intro μ α
          have hμ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (e₀ ∘ e_sl.symm) x μ) U_tr :=
            ((EuclideanSpace.proj μ : SpacetimePt4 →L[ℝ] ℝ).contDiff.comp_contDiffOn htr_cd)
          have hp_cd : ContDiffOn ℝ (1 : ℕ) (pderivE4 α (fun x => (e₀ ∘ e_sl.symm) x μ)) U_tr :=
            contDiffOn_pderivE4 hU_open (hμ_cd.of_le (by simp)) α
          exact hp_cd.continuousOn.continuousAt (hU_open.mem_nhds hx_U)
        have he₀_cont : ContinuousAt (e₀ ∘ e_sl.symm) x_star :=
          htr_cd.continuousOn.continuousAt (hU_open.mem_nhds hx_U)
        have hy_tgt : (e₀ ∘ e_sl.symm) x_star ∈ e₀.target := by
          simp only [Function.comp_apply, hsymm_q]; exact e₀.map_source hq_src₀
        dsimp only [dotProduct, Matrix.mulVec]
        refine tendsto_finsetSum _ fun μ _ =>
          (tendsto_finsetSum _ fun α _ =>
            ((hjac_cont μ α).tendsto.comp hxn_sub).mul
              (((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).continuous.tendsto w_lim).comp
                hwn_tend)).mul
          (tendsto_finsetSum _ fun ν _ =>
            (((dev.smooth_g e₀ he₀ μ ν).continuousOn.continuousAt
              (e₀.open_target.mem_nhds hy_tgt)).tendsto.comp (he₀_cont.tendsto.comp hxn_sub)).mul
            (((dev.smooth_timeVec e₀ he₀ ν).continuousOn.continuousAt
              (e₀.open_target.mem_nhds hy_tgt)).tendsto.comp (he₀_cont.tendsto.comp hxn_sub)))
      have ht_tp : Tendsto
          (fun k => dev.pullbackTimePairing e_sl.symm (xn (φ_sub k)) (fun μ => (wn (φ_sub k)) μ))
          atTop (nhds (dev.pullbackTimePairing e_sl.symm x_star (fun μ => w_lim μ))) := by
        have hp_lim := pullbackTimePairing_eq_chart_pullback dev he_sl_comp e_sl.open_target
          Subset.rfl (fun _ _ => rfl) hx_tgt he₀ (by rw [hsymm_q]; exact hq_src₀) (fun μ => w_lim μ)
        rw [hp_lim]
        refine ht_e₀.congr' ?_
        filter_upwards [hsrc_ev] with k ⟨hk_src, hk_tgt⟩
        exact (pullbackTimePairing_eq_chart_pullback dev he_sl_comp e_sl.open_target Subset.rfl
          (fun _ _ => rfl) hk_tgt he₀ hk_src (fun μ => (wn (φ_sub k)) μ)).symm
      exact le_of_tendsto ht_tp (Eventually.of_forall fun k => htw_n (φ_sub k))
    have hsw_lim : σ_sgn * w_lim 0 ≤ 0 :=
      le_of_tendsto
        (tendsto_const_nhds.mul
          (((EuclideanSpace.proj 0 : SpacetimePt4 →L[ℝ] ℝ).continuous.tendsto w_lim).comp hwn_tend))
        (Eventually.of_forall fun k => hsw_n (φ_sub k))
    have hw_norm1 : ‖w_lim‖ = 1 := by simpa using hw_lim_s
    linarith [hcone_sgn_x w_lim hw_norm1 hg_lim htp_lim, hsw_lim]
  obtain ⟨δ_sl, hδsl_pos, hδsl_props⟩ := Metric.eventually_nhds_iff.mp (hev_T.and hev_sgn)
  let r_sl : ℝ := (min r_tgt δ_sl) / 4
  have hrsl_pos : 0 < r_sl := div_pos (lt_min hrtgt_pos hδsl_pos) (by norm_num)
  have h2r_lt_tgt : 2 * r_sl < r_tgt := by dsimp only [r_sl]; linarith [min_le_left r_tgt δ_sl, hrtgt_pos]
  have h2r_lt_δ : 2 * r_sl < δ_sl := by dsimp only [r_sl]; linarith [min_le_right r_tgt δ_sl, hδsl_pos]
  have hcb_sub_tgt : Metric.closedBall x_star (2 * r_sl) ⊆ e_sl.target :=
    (Metric.closedBall_subset_ball h2r_lt_tgt).trans hrtgt_sub
  -- Pick `s₁ ∈ [a, b)` close to `b` so `β([s₁, b]) ⊆ e_sl.symm '' ball x_star r_sl` and `|x 0| / |T_vec 0| * ‖T_pt‖ < r_sl`.
  let η_rad : ℝ := min (r_sl / 2) ((r_sl / 2) * |T_vec 0| / (‖T_pt‖ + 1))
  have hηrad_pos : 0 < η_rad :=
    lt_min (half_pos hrsl_pos) (div_pos (mul_pos (half_pos hrsl_pos) (abs_pos.mpr hT0_ne)) (by positivity))
  let W_src : Set M := e_sl.source ∩ e_sl ⁻¹' Metric.ball x_star η_rad
  have hW_open : IsOpen W_src := e_sl.continuousOn.isOpen_inter_preimage e_sl.open_source Metric.isOpen_ball
  have hq_W : q_star ∈ W_src := ⟨hq_src, Metric.mem_ball_self hηrad_pos⟩
  have hnhds_b : Icc a b ∩ β ⁻¹' W_src ∈ nhdsWithin b (Icc a b) :=
    inter_mem self_mem_nhdsWithin ((hβ.continuousOn b ⟨hab.le, le_rfl⟩).eventually (hW_open.mem_nhds hq_W))
  rw [Metric.mem_nhdsWithin_iff] at hnhds_b
  obtain ⟨δ_b, hδb_pos, hδb_sub⟩ := hnhds_b
  let s₁ : ℝ := max a (b - δ_b / 2)
  have hs₁_lt_b : s₁ < b := max_lt hab (by linarith)
  have hs₁_ge_a : a ≤ s₁ := le_max_left _ _
  have hmaps_W : MapsTo β (Icc s₁ b) W_src := by
    intro s hs
    refine (hδb_sub ⟨?_, ⟨le_trans hs₁_ge_a hs.1, hs.2⟩⟩).2
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : b - δ_b / 2 ≤ s₁ := le_max_right _ _
    exact ⟨by linarith [hs.1, h1, hδb_pos], by linarith [hs.2, hδb_pos]⟩
  have hmaps_src : MapsTo β (Icc s₁ b) e_sl.source := fun s hs => (hmaps_W hs).1
  obtain ⟨⟨K_β, hK_β⟩, hae_β⟩ :=
    compatible_chart_props_of_isFutureCausalSegment dev he_sl_comp hβ hs₁_ge_a hs₁_lt_b.le le_rfl hmaps_src
  obtain ⟨hae_diff_β, hftc_β⟩ := lipschitzOnWith_spacetimePt4_ftc hs₁_lt_b.le hK_β
  -- Show `σ_sgn * (e_sl (β s₁)) 0 < 0` via FTC and `intervalIntegral.integral_pos_of_ae_pos` (or contradiction with `integral = 0`)!
  have hae_pos_0 : ∀ᵐ s : ℝ ∂volume, s ∈ Ioo s₁ b →
      0 < σ_sgn * deriv (fun r => e_sl (β r) 0) s := by
    filter_upwards [hae_β, hae_diff_β] with s hcas hdiff hs_ioo
    obtain ⟨hg_s, htp_s⟩ := hcas hs_ioo
    let v_pt : SpacetimePt4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm
      (fun α => deriv (fun r => e_sl (β r) α) s)
    have hv_ne : ‖v_pt‖ ≠ 0 := by
      intro h0
      have hpt0 : v_pt = 0 := norm_eq_zero.mp h0
      have hfn0 : (fun α => deriv (fun r => e_sl (β r) α) s) = 0 := by
        ext α; exact congrArg (fun q : SpacetimePt4 => q α) hpt0
      rw [hfn0] at htp_s
      dsimp only [VacuumDevelopment4.pullbackTimePairing, pullbackTimePairingAtlas4] at htp_s
      simp at htp_s
    have hn_pos : 0 < ‖v_pt‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv_ne)
    let w1 : SpacetimePt4 := ‖v_pt‖⁻¹ • v_pt
    have hw1_norm : ‖w1‖ = 1 := by simp [w1, norm_smul, inv_mul_cancel₀ hv_ne]
    have hx_ball : dist (e_sl (β s)) x_star < δ_sl :=
      lt_trans (Metric.mem_ball.mp (hmaps_W (Ioo_subset_Icc_self hs_ioo)).2)
        (lt_of_le_of_lt (le_trans (min_le_left _ _) (by linarith [hrsl_pos])) h2r_lt_δ)
    have hfn : (fun μ => w1 μ) = ‖v_pt‖⁻¹ • (fun α => deriv (fun r => e_sl (β r) α) s) := rfl
    have hgw1 : dotProduct (fun μ => w1 μ) ((g_sl (e_sl (β s))).mulVec (fun μ => w1 μ)) ≤ 0 := by
      rw [hfn, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hn_pos.le)
        (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hn_pos.le) hg_s)
    have htpw1 : dev.pullbackTimePairing e_sl.symm (e_sl (β s)) (fun μ => w1 μ) ≤ 0 := by
      dsimp only [VacuumDevelopment4.pullbackTimePairing, pullbackTimePairingAtlas4] at htp_s ⊢
      have hlin : (∑ μ : Fin 4, ∑ ν : Fin 4,
          dev.gChart (Classical.choose (dev.atlas.covers (e_sl.symm (e_sl (β s)))))
            ((Classical.choose (dev.atlas.covers (e_sl.symm (e_sl (β s))))) (e_sl.symm (e_sl (β s)))) μ ν *
          (∑ α : Fin 4, pderivE4 α (fun y =>
            (Classical.choose (dev.atlas.covers (e_sl.symm (e_sl (β s))))) (e_sl.symm y) μ) (e_sl (β s)) *
            w1 α) *
          dev.timeVec (Classical.choose (dev.atlas.covers (e_sl.symm (e_sl (β s)))))
            ((Classical.choose (dev.atlas.covers (e_sl.symm (e_sl (β s))))) (e_sl.symm (e_sl (β s)))) ν) =
        ‖v_pt‖⁻¹ * (∑ μ : Fin 4, ∑ ν : Fin 4,
          dev.gChart (Classical.choose (dev.atlas.covers (e_sl.symm (e_sl (β s)))))
            ((Classical.choose (dev.atlas.covers (e_sl.symm (e_sl (β s))))) (e_sl.symm (e_sl (β s)))) μ ν *
          (∑ α : Fin 4, pderivE4 α (fun y =>
            (Classical.choose (dev.atlas.covers (e_sl.symm (e_sl (β s))))) (e_sl.symm y) μ) (e_sl (β s)) *
            deriv (fun r => e_sl (β r) α) s) *
          dev.timeVec (Classical.choose (dev.atlas.covers (e_sl.symm (e_sl (β s)))))
            ((Classical.choose (dev.atlas.covers (e_sl.symm (e_sl (β s))))) (e_sl.symm (e_sl (β s)))) ν) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        have hinner : (∑ α : Fin 4, pderivE4 α (fun y =>
            (Classical.choose (dev.atlas.covers (e_sl.symm (e_sl (β s))))) (e_sl.symm y) μ) (e_sl (β s)) *
            w1 α) =
          ‖v_pt‖⁻¹ * (∑ α : Fin 4, pderivE4 α (fun y =>
            (Classical.choose (dev.atlas.covers (e_sl.symm (e_sl (β s))))) (e_sl.symm y) μ) (e_sl (β s)) *
            deriv (fun r => e_sl (β r) α) s) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          change _ * (‖v_pt‖⁻¹ * deriv (fun r => e_sl (β r) α) s) = _
          ring
        rw [hinner]; ring
      rw [hlin]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hn_pos.le) htp_s.le
    have hpos_w1 := (hδsl_props hx_ball).2 w1 hw1_norm hgw1 htpw1
    have hw1_0 : σ_sgn * w1 0 = ‖v_pt‖⁻¹ * (σ_sgn * deriv (fun r => e_sl (β r) 0) s) := by
      change σ_sgn * (‖v_pt‖⁻¹ * deriv (fun r => e_sl (β r) 0) s) = _
      ring
    rw [hw1_0] at hpos_w1
    have hm := mul_lt_mul_of_pos_left hpos_w1 hn_pos
    rwa [mul_zero, ← mul_assoc, mul_inv_cancel₀ hv_ne, one_mul] at hm
  have hint_0 : IntervalIntegrable (fun s => σ_sgn * deriv (fun r => e_sl (β r) 0) s) volume s₁ b :=
    (hftc_β 0).1.const_mul σ_sgn
  have hint_val : (∫ s in s₁..b, σ_sgn * deriv (fun r => e_sl (β r) 0) s) =
      - (σ_sgn * (e_sl (β s₁)) 0) := by
    have hftc0 : (∫ s in s₁..b, deriv (fun r => e_sl (β r) 0) s) =
        e_sl (β b) 0 - e_sl (β s₁) 0 := (hftc_β 0).2
    rw [intervalIntegral.integral_const_mul, hftc0]
    have hβb_eq : e_sl (β b) 0 = 0 := by rw [show β b = q_star from rfl]; exact hx_zero
    rw [hβb_eq]; ring
  have hint_pos : 0 < ∫ s in s₁..b, σ_sgn * deriv (fun r => e_sl (β r) 0) s := by
    rw [intervalIntegral.integral_of_le hs₁_lt_b.le]
    let f0 : ℝ → ℝ := fun s => σ_sgn * deriv (fun r => e_sl (β r) 0) s
    change 0 < ∫ s in Ioc s₁ b, f0 s
    have hae_res : ∀ᵐ s : ℝ ∂(volume.restrict (Ioc s₁ b)), 0 < f0 s := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hne_b : ∀ᵐ s : ℝ ∂volume, s ≠ b := by simp [ae_iff, measure_singleton]
      filter_upwards [hae_pos_0, hne_b] with s hs hsb hs_ioc
      exact hs ⟨hs_ioc.1, lt_of_le_of_ne hs_ioc.2 hsb⟩
    have hae_nn : 0 ≤ᵐ[volume.restrict (Ioc s₁ b)] f0 :=
      hae_res.mono fun _ hs => hs.le
    have hint_on : IntegrableOn f0 (Ioc s₁ b) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs₁_lt_b.le).mp hint_0
    have hnn_int : 0 ≤ ∫ s in Ioc s₁ b, f0 s := integral_nonneg_of_ae hae_nn
    refine lt_of_le_of_ne hnn_int fun hzero => ?_
    have hae_zero : f0 =ᵐ[volume.restrict (Ioc s₁ b)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hae_nn hint_on.integrable).mp hzero.symm
    have hae_false : ∀ᵐ _ : ℝ ∂(volume.restrict (Ioc s₁ b)), False := by
      filter_upwards [hae_res, hae_zero] with s hpos hz
      change f0 s = 0 at hz
      linarith
    have hmeas_zero : (volume.restrict (Ioc s₁ b)) {s : ℝ | ¬ False} = 0 :=
      ae_iff.mp hae_false
    simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ,
      Real.volume_Ioc] at hmeas_zero
    have hpos_m : 0 < ENNReal.ofReal (b - s₁) := ENNReal.ofReal_pos.mpr (sub_pos.mpr hs₁_lt_b)
    exact hpos_m.ne' hmeas_zero
  have hsgn_x1_neg : σ_sgn * (e_sl (β s₁)) 0 < 0 := by linarith [hint_val, hint_pos]
  -- Define the open neighborhood `V = {m ∈ W_src | σ_sgn * (e_sl m) 0 < 0}`.
  let V : Set M := {m ∈ W_src | σ_sgn * (e_sl m) 0 < 0}
  have hV_open : IsOpen V := by
    have hsub : V = e_sl.source ∩ e_sl ⁻¹' (Metric.ball x_star η_rad ∩
        {x : SpacetimePt4 | σ_sgn * x 0 < 0}) := by
      ext m; simp only [V, W_src, mem_ofPred_eq, mem_inter_iff, mem_preimage]; tauto
    rw [hsub]
    refine e_sl.continuousOn.isOpen_inter_preimage e_sl.open_source
      (Metric.isOpen_ball.inter (isOpen_lt ?_ continuous_const))
    exact continuous_const.mul (EuclideanSpace.proj 0 : SpacetimePt4 →L[ℝ] ℝ).continuous
  refine ⟨s₁, ⟨hs₁_ge_a, hs₁_lt_b⟩, V, hV_open, ⟨hmaps_W ⟨le_rfl, hs₁_lt_b.le⟩, hsgn_x1_neg⟩,
    fun m ⟨hm_W, hm_neg⟩ => ?_⟩
  let x : SpacetimePt4 := e_sl m
  let t_hit : ℝ := - (x 0) / (T_vec 0)
  have ht_hit_pos : 0 < t_hit := by
    dsimp only [t_hit]
    have hnum_div : - (x 0) / (T_vec 0) = (- (σ_sgn * x 0)) / (σ_sgn * T_vec 0) := by
      calc - (x 0) / (T_vec 0)
          = (- x 0) / (T_vec 0) := by ring
        _ = (σ_sgn * (- x 0)) / (σ_sgn * T_vec 0) := by
            have hσ_ne : σ_sgn ≠ 0 := by dsimp only [σ_sgn]; split_ifs <;> norm_num
            exact (mul_div_mul_left (- x 0) (T_vec 0) hσ_ne).symm
        _ = (- (σ_sgn * x 0)) / (σ_sgn * T_vec 0) := by ring
    rw [hnum_div]
    exact div_pos (neg_pos.mpr hm_neg) hσ_T0_pos
  have hx_dist : dist x x_star < η_rad := Metric.mem_ball.mp hm_W.2
  have ht_norm_lt : t_hit * ‖T_pt‖ < r_sl / 2 := by
    have hx0_abs : |x 0| < η_rad := by
      have h1 : |x 0 - x_star 0| ≤ ‖x - x_star‖ := by
        simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - x_star) 0
      rw [hx_zero, sub_zero, ← dist_eq_norm] at h1
      exact lt_of_le_of_lt h1 hx_dist
    have hth_abs : t_hit = |x 0| / |T_vec 0| := by
      rw [← abs_of_pos ht_hit_pos]
      dsimp only [t_hit]
      rw [abs_div, abs_neg]
    rw [hth_abs]
    have h1 : |x 0| / |T_vec 0| * ‖T_pt‖ ≤ η_rad / |T_vec 0| * ‖T_pt‖ :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hx0_abs.le (abs_nonneg _)) (norm_nonneg _)
    have h2 : η_rad ≤ (r_sl / 2) * |T_vec 0| / (‖T_pt‖ + 1) := min_le_right _ _
    have h3 : η_rad / |T_vec 0| * ‖T_pt‖ ≤
        ((r_sl / 2) * |T_vec 0| / (‖T_pt‖ + 1)) / |T_vec 0| * ‖T_pt‖ :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right h2 (abs_nonneg _)) (norm_nonneg _)
    have h4 : ((r_sl / 2) * |T_vec 0| / (‖T_pt‖ + 1)) / |T_vec 0| * ‖T_pt‖ =
        (r_sl / 2) * (‖T_pt‖ / (‖T_pt‖ + 1)) := by
      have hTp1 : ‖T_pt‖ + 1 ≠ 0 := by positivity
      have hT0a : |T_vec 0| ≠ 0 := abs_ne_zero.mpr hT0_ne
      field_simp [hTp1, hT0a]
    have h5 : ‖T_pt‖ / (‖T_pt‖ + 1) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [norm_nonneg T_pt])
    calc |x 0| / |T_vec 0| * ‖T_pt‖
        ≤ (r_sl / 2) * (‖T_pt‖ / (‖T_pt‖ + 1)) := le_trans h1 (h4 ▸ h3)
      _ < (r_sl / 2) * 1 := mul_lt_mul_of_pos_left h5 (half_pos hrsl_pos)
      _ = r_sl / 2 := mul_one _
  let seg : ℝ → SpacetimePt4 := fun t => x + t • T_pt
  have hseg_cb : ∀ t ∈ Icc (0 : ℝ) t_hit, seg t ∈ Metric.closedBall x_star (2 * r_sl) := by
    intro t ht
    rw [Metric.mem_closedBall]
    calc dist (seg t) x_star
        ≤ dist (seg t) x + dist x x_star := dist_triangle _ _ _
      _ = t * ‖T_pt‖ + dist x x_star := by
          dsimp only [seg]
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      _ ≤ t_hit * ‖T_pt‖ + η_rad :=
          add_le_add (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)) hx_dist.le
      _ ≤ r_sl / 2 + r_sl / 2 := add_le_add ht_norm_lt.le (min_le_left _ _)
      _ ≤ 2 * r_sl := by linarith [hrsl_pos]
  have hseg_tgt : ∀ t ∈ Icc (0 : ℝ) t_hit, seg t ∈ e_sl.target :=
    fun t ht => hcb_sub_tgt (hseg_cb t ht)
  have hmaps_seg : MapsTo (e_sl.symm ∘ seg) (Icc 0 t_hit) e_sl.source :=
    fun t ht => e_sl.map_target (hseg_tgt t ht)
  have heq_seg : EqOn (e_sl ∘ (e_sl.symm ∘ seg)) seg (Icc 0 t_hit) :=
    fun t ht => e_sl.right_inv (hseg_tgt t ht)
  have hseg_cd : ContDiff ℝ (⊤ : ℕ∞) seg :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hseg_causal : IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec
      0 t_hit (e_sl.symm ∘ seg) := by
    refine isFutureCausalSegment_of_c1_compatible dev he_sl_comp ht_hit_pos.le hmaps_seg
      ((hseg_cd.of_le (by simp)).contDiffOn.congr heq_seg) ?_
    intro t ht
    have hev : (e_sl ∘ (e_sl.symm ∘ seg)) =ᶠ[nhds t] seg := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr using heq_seg (Ioo_subset_Icc_self hr)
    have hdrv : (fun α : Fin 4 => deriv (fun r => e_sl ((e_sl.symm ∘ seg) r) α) t) = T_vec := by
      funext α
      have hev_α : (fun r => e_sl ((e_sl.symm ∘ seg) r) α) =ᶠ[nhds t] (fun r => seg r α) :=
        hev.fun_comp fun q => q α
      rw [hev_α.deriv_eq]
      have hd : HasDerivAt (fun r => x α + r * T_vec α) (0 + 1 * T_vec α) t :=
        (hasDerivAt_const t (x α)).add ((hasDerivAt_id t).mul_const (T_vec α))
      have hTp_apply : ∀ β_idx, T_pt β_idx = T_vec β_idx := fun _ => rfl
      have hseg_apply : ∀ r, seg r α = x α + r * T_vec α := fun r => by
        dsimp only [seg]
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hTp_apply]
      simp_rw [hseg_apply]
      simpa only [zero_add, one_mul] using hd.deriv
    have hzz : e_sl ((e_sl.symm ∘ seg) t) = seg t := heq_seg (Ioo_subset_Icc_self ht)
    have hd_lt : dist (seg t) x_star < δ_sl :=
      lt_of_le_of_lt (Metric.mem_closedBall.mp (hseg_cb t (Ioo_subset_Icc_self ht))) h2r_lt_δ
    obtain ⟨h1, h2⟩ := (hδsl_props hd_lt).1
    dsimp only
    rw [hdrv, hzz]
    exact ⟨h1.le, h2⟩
  let y_end : SpacetimePt4 := seg t_hit
  have hy_tgt : y_end ∈ e_sl.target := hseg_tgt t_hit ⟨ht_hit_pos.le, le_rfl⟩
  have hy_zero : y_end 0 = 0 := by
    change x 0 + t_hit * T_vec 0 = 0
    dsimp only [t_hit]
    rw [div_mul_cancel₀ _ hT0_ne]
    ring
  have hy_mem_img : y_end ∈ e_sl '' (e_sl.source ∩ dev.cauchySlice) := by
    rw [hslice_img]; exact ⟨hy_tgt, hy_zero⟩
  rcases hy_mem_img with ⟨q_sl, ⟨hqsl_src, hqsl_slice⟩, hqsl_eq⟩
  have hsymm_y : e_sl.symm y_end = q_sl := by
    rw [← hqsl_eq]; exact e_sl.left_inv hqsl_src
  refine ⟨q_sl, hqsl_slice, 0, t_hit, e_sl.symm ∘ seg, ht_hit_pos, hseg_causal, ?_, hsymm_y⟩
  dsimp only [Function.comp_apply, seg]
  rw [zero_smul, add_zero]
  exact e_sl.left_inv hm_W.1

/-! ## Section 3. Locally Finite Auxiliary Proper Exhaustion and Uniform Future Causal Length -/

/-- A `LipschitzOnWith K` real map sends Lebesgue-null subsets of its domain to Lebesgue-null
sets. -/
lemma lipschitzOnWith_volume_image_zero {K : ℝ≥0} {f : ℝ → ℝ} {S E : Set ℝ}
    (hf : LipschitzOnWith K f S) (hES : E ⊆ S) (hE : volume E = 0) :
    volume (f '' E) = 0 := by
  have h1 := (hf.mono hES).hausdorffMeasure_image_le (d := (1 : ℝ)) zero_le_one
  rw [hausdorffMeasure_real, hE, mul_zero] at h1
  exact nonpos_iff_eq_zero.mp h1

/-- Any `GoodTimelikeChartBall4 dev` centered at `p ∈ M` can be shrunk so that its closed `4 r`-ball
preimage lies inside a prescribed open neighborhood `Ω` of `p`. -/
lemma exists_goodTimelikeChartBall4_subset_open {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {p : M} {Ω : Set M} (hΩ : IsOpen Ω) (hpΩ : p ∈ Ω) :
    ∃ B : GoodTimelikeChartBall4 dev,
      p ∈ B.e.source ∧ B.x₀ = B.e p ∧
      B.e.symm '' Metric.closedBall B.x₀ (4 * B.r) ⊆ Ω := by
  obtain ⟨B₀, hp_src, hx₀_eq⟩ := exists_goodTimelikeChartBall4 dev p
  have hx₀_tgt : B₀.x₀ ∈ B₀.e.target := hx₀_eq ▸ B₀.e.map_source hp_src
  have hsymm_x₀ : B₀.e.symm B₀.x₀ = p := by rw [hx₀_eq]; exact B₀.e.left_inv hp_src
  have hW_open : IsOpen (B₀.e.target ∩ B₀.e.symm ⁻¹' Ω) :=
    B₀.e.continuousOn_symm.isOpen_inter_preimage B₀.e.open_target hΩ
  have hx₀_W : B₀.x₀ ∈ B₀.e.target ∩ B₀.e.symm ⁻¹' Ω :=
    ⟨hx₀_tgt, by rw [mem_preimage, hsymm_x₀]; exact hpΩ⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hW_open B₀.x₀ hx₀_W
  let r' : ℝ := min B₀.r (δ / 8)
  have hr'_pos : 0 < r' := lt_min B₀.hr_pos (by positivity)
  have h4r'_le : 4 * r' ≤ 4 * B₀.r := by dsimp only [r']; linarith [min_le_left B₀.r (δ / 8)]
  have h4r'_lt_δ : 4 * r' < δ := by
    have hle : r' ≤ δ / 8 := min_le_right B₀.r (δ / 8)
    linarith
  have hcb_sub : Metric.closedBall B₀.x₀ (4 * r') ⊆ Metric.closedBall B₀.x₀ (4 * B₀.r) :=
    Metric.closedBall_subset_closedBall h4r'_le
  refine ⟨{
    e := B₀.e
    he := B₀.he
    x₀ := B₀.x₀
    r := r'
    hr_pos := hr'_pos
    hball_sub := hcb_sub.trans B₀.hball_sub
    v₀ := B₀.v₀
    hv₀_norm := B₀.hv₀_norm
    hv₀_timelike := fun x hx => B₀.hv₀_timelike x (hcb_sub hx)
    c₀ := B₀.c₀
    hc₀_pos := B₀.hc₀_pos
    timeCovec := B₀.timeCovec
    htimeCovec_apply := B₀.htimeCovec_apply
    hcone_lower := fun x hx => B₀.hcone_lower x (hcb_sub hx)
  }, hp_src, hx₀_eq, ?_⟩
  rintro q ⟨y, hy_cb, rfl⟩
  exact (hδ_sub ((Metric.closedBall_subset_ball h4r'_lt_δ) hy_cb)).2

/-- Smooth locally finite auxiliary exhaustion and embedding family on `(M, dev)`. -/
structure AuxExhaustionData4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) where
  K_exh : ℕ → Set M
  hK_zero : K_exh 0 = ∅
  hK_compact : ∀ j : ℕ, IsCompact (K_exh j)
  hK_sub_int : ∀ j : ℕ, K_exh j ⊆ interior (K_exh (j + 1))
  hK_cover : ∀ p : M, ∃ j : ℕ, p ∈ interior (K_exh (j + 1))
  numBalls : ℕ → ℕ
  ball : ∀ j : ℕ, Fin (numBalls j) → GoodTimelikeChartBall4 dev
  hball_annulus_cover :
    ∀ j : ℕ, ∀ p ∈ K_exh (j + 1) \ interior (K_exh j),
      ∃ i : Fin (numBalls j),
        p ∈ (ball j i).e.source ∧ dist ((ball j i).e p) (ball j i).x₀ < (ball j i).r / 4
  hball_disjoint :
    ∀ J j : ℕ, J + 2 ≤ j → ∀ i : Fin (numBalls j),
      ∀ p ∈ K_exh (J + 1),
        p ∉ (ball j i).e.symm '' Metric.closedBall (ball j i).x₀ (2 * (ball j i).r)
  χ_aux : ∀ j : ℕ, Fin (numBalls j) → M → ℝ
  F_aux : ∀ j : ℕ, Fin (numBalls j) → M → EuclideanSpace ℝ (Fin 5)
  hχ_bounds : ∀ j i p, 0 ≤ χ_aux j i p ∧ χ_aux j i p ≤ 1
  hχ_one_half :
    ∀ j i p, p ∈ (ball j i).e.source →
      dist ((ball j i).e p) (ball j i).x₀ ≤ (ball j i).r / 2 → χ_aux j i p = 1
  hF_zero_coord : ∀ j i p, F_aux j i p 0 = ((j : ℝ) + 1) * χ_aux j i p
  hF_chart_coord :
    ∀ j i p (α : Fin 4), p ∈ (ball j i).e.source →
      F_aux j i p ⟨α.val + 1, by omega⟩ =
        χ_aux j i p * ((ball j i).e p α - (ball j i).x₀ α)
  hF_zero_outside :
    ∀ j i p, p ∉ (ball j i).e.symm '' Metric.closedBall (ball j i).x₀ (ball j i).r →
      χ_aux j i p = 0 ∧ F_aux j i p = 0
  hF_cont : ∀ j i, Continuous (F_aux j i)
  hF_smooth_chart :
    ∀ j i (e : OpenPartialHomeomorph M SpacetimePt4),
      IsCompatibleOrientedChart4 dev.atlas e →
      ContDiffOn ℝ (⊤ : ℕ∞) (F_aux j i ∘ e.symm) e.target

/-- Existence of `AuxExhaustionData4 dev` on any second-countable Hausdorff 4D vacuum
development `(M, dev)`. -/
theorem exists_auxExhaustionData4 {M : Type*} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] (dev : VacuumDevelopment4 M) :
    Nonempty (AuxExhaustionData4 dev) := by
  classical
  by_cases hne : Nonempty M
  · -- Step 1: Countable precompact open cover via `SecondCountableTopology` (Lindelöf).
    choose B_pt hp_B_src hx₀_B using fun p : M => exists_goodTimelikeChartBall4 dev p
    let U_pt : M → Set M := fun p =>
      (B_pt p).e.symm '' Metric.ball (B_pt p).x₀ ((B_pt p).r / 2)
    let W_pt : M → Set M := fun p =>
      (B_pt p).e.symm '' Metric.closedBall (B_pt p).x₀ ((B_pt p).r / 2)
    have hU_open : ∀ p : M, IsOpen (U_pt p) := fun p => by
      have hsub : Metric.ball (B_pt p).x₀ ((B_pt p).r / 2) ⊆ (B_pt p).e.target :=
        (Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (by linarith [(B_pt p).hr_pos]))).trans
          (B_pt p).hball_sub
      have heq : U_pt p = (B_pt p).e.source ∩
          (B_pt p).e ⁻¹' Metric.ball (B_pt p).x₀ ((B_pt p).r / 2) := by
        ext q; constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨(B_pt p).e.map_target (hsub hy),
            by rw [mem_preimage, (B_pt p).e.right_inv (hsub hy)]; exact hy⟩
        · rintro ⟨hq_s, hq_b⟩
          exact ⟨(B_pt p).e q, hq_b, (B_pt p).e.left_inv hq_s⟩
      rw [heq]
      exact (B_pt p).e.continuousOn.isOpen_inter_preimage (B_pt p).e.open_source Metric.isOpen_ball
    have hW_cpt : ∀ p : M, IsCompact (W_pt p) := fun p => by
      have hsub : Metric.closedBall (B_pt p).x₀ ((B_pt p).r / 2) ⊆ (B_pt p).e.target :=
        (Metric.closedBall_subset_closedBall (by linarith [(B_pt p).hr_pos])).trans
          (B_pt p).hball_sub
      exact (isCompact_closedBall _ _).image_of_continuousOn
        ((B_pt p).e.continuousOn_symm.mono hsub)
    have hU_sub_W : ∀ p : M, U_pt p ⊆ W_pt p :=
      fun p => image_mono Metric.ball_subset_closedBall
    have hp_in_U : ∀ p : M, p ∈ U_pt p := fun p =>
      ⟨(B_pt p).x₀, Metric.mem_ball_self (half_pos (B_pt p).hr_pos),
        by rw [hx₀_B p]; exact (B_pt p).e.left_inv (hp_B_src p)⟩
    obtain ⟨S_cnt, hS_cnt, hS_eq⟩ := TopologicalSpace.isOpen_iUnion_countable U_pt hU_open
    have hS_univ : (⋃ p ∈ S_cnt, U_pt p) = univ := by
      rw [hS_eq]; exact eq_univ_of_forall fun p => mem_iUnion.mpr ⟨p, hp_in_U p⟩
    have hS_ne : S_cnt.Nonempty := by
      rcases hne with ⟨p₀⟩
      have hm : p₀ ∈ ⋃ p ∈ S_cnt, U_pt p := by rw [hS_univ]; exact mem_univ p₀
      rcases mem_iUnion₂.mp hm with ⟨p, hpS, _⟩
      exact ⟨p, hpS⟩
    obtain ⟨p_seq, hp_seq_range⟩ := hS_cnt.exists_eq_range hS_ne
    let V_seq : ℕ → Set M := fun n => U_pt (p_seq n)
    let W_seq : ℕ → Set M := fun n => W_pt (p_seq n)
    have hV_open : ∀ n, IsOpen (V_seq n) := fun n => hU_open (p_seq n)
    have hW_seq_cpt : ∀ n, IsCompact (W_seq n) := fun n => hW_cpt (p_seq n)
    have hV_sub_W : ∀ n, V_seq n ⊆ W_seq n := fun n => hU_sub_W (p_seq n)
    have hV_cover : ∀ q : M, ∃ n : ℕ, q ∈ V_seq n := fun q => by
      have hm : q ∈ ⋃ p ∈ S_cnt, U_pt p := by rw [hS_univ]; exact mem_univ q
      rcases mem_iUnion₂.mp hm with ⟨p, hpS, hqp⟩
      rw [hp_seq_range] at hpS
      rcases hpS with ⟨n, rfl⟩
      exact ⟨n, hqp⟩
    -- Step 2: Recursive compact exhaustion `K_raw : ℕ → {K : Set M // IsCompact K}`, shifted by `0 ↦ ∅`.
    have hex_fin_cov : ∀ K : Set M, IsCompact K → ∃ N : ℕ, K ⊆ ⋃ n ∈ Finset.range (N + 1), V_seq n := by
      intro K hK
      have hcov : K ⊆ ⋃ n : ℕ, V_seq n := fun q _ => mem_iUnion.mpr (hV_cover q)
      obtain ⟨F, hF_cov⟩ := hK.elim_finite_subcover V_seq hV_open hcov
      refine ⟨F.sup id, hF_cov.trans fun q hq => ?_⟩
      rcases mem_iUnion₂.mp hq with ⟨n, hnF, hqn⟩
      exact mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hnF)), hqn⟩
    let step_K : {K : Set M // IsCompact K} → ℕ → {K : Set M // IsCompact K} := fun ⟨K, hK⟩ j =>
      let N := max (j + 1) (Classical.choose (hex_fin_cov K hK))
      ⟨⋃ n ∈ Finset.range (N + 1), W_seq n,
        (Finset.range (N + 1)).finite_toSet.isCompact_biUnion fun n _ => hW_seq_cpt n⟩
    let K_raw : ℕ → {K : Set M // IsCompact K} :=
      Nat.rec ⟨W_seq 0, hW_seq_cpt 0⟩ (fun j Kj => step_K Kj j)
    let K_exh : ℕ → Set M := fun j =>
      match j with
      | 0 => ∅
      | j' + 1 => (K_raw j').1
    have hK_zero : K_exh 0 = ∅ := rfl
    have hK_compact : ∀ j : ℕ, IsCompact (K_exh j) := fun j => by
      cases j with
      | zero => exact isCompact_empty
      | succ j' => exact (K_raw j').2
    have hK_sub_int : ∀ j : ℕ, K_exh j ⊆ interior (K_exh (j + 1)) := fun j => by
      cases j with
      | zero => simp [K_exh]
      | succ j' =>
          change (K_raw j').1 ⊆ interior (step_K (K_raw j') j').1
          let N₀ := Classical.choose (hex_fin_cov (K_raw j').1 (K_raw j').2)
          have hN₀ : (K_raw j').1 ⊆ ⋃ n ∈ Finset.range (N₀ + 1), V_seq n :=
            Classical.choose_spec (hex_fin_cov (K_raw j').1 (K_raw j').2)
          let N := max (j' + 1) N₀
          have hopen_V : IsOpen (⋃ n ∈ Finset.range (N + 1), V_seq n) :=
            isOpen_biUnion fun n _ => hV_open n
          have hV_sub_step : (⋃ n ∈ Finset.range (N + 1), V_seq n) ⊆ (step_K (K_raw j') j').1 := by
            intro q hq
            rcases mem_iUnion₂.mp hq with ⟨n, hn, hqn⟩
            exact mem_iUnion₂.mpr ⟨n, hn, hV_sub_W n hqn⟩
          refine hN₀.trans ( Subset.trans ?_ (interior_maximal hV_sub_step hopen_V) )
          intro q hq
          rcases mem_iUnion₂.mp hq with ⟨n, hn, hqn⟩
          have hn' : n ∈ Finset.range (N + 1) :=
            Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hn)
              (Nat.add_le_add_right (le_max_right _ _) 1))
          exact mem_iUnion₂.mpr ⟨n, hn', hqn⟩
    have hK_mono : ∀ m n : ℕ, m ≤ n → K_exh m ⊆ K_exh n := by
      intro m n hmn
      induction hmn with
      | refl => exact Subset.rfl
      | @step k _ ih => exact ih.trans ((hK_sub_int k).trans interior_subset)
    have hK_cover : ∀ p : M, ∃ j : ℕ, p ∈ interior (K_exh (j + 1)) := fun p => by
      obtain ⟨n, hn⟩ := hV_cover p
      have hp_W : p ∈ W_seq n := hV_sub_W n hn
      have hW_in : W_seq n ⊆ K_exh (n + 2) := by
        change W_seq n ⊆ (step_K (K_raw n) n).1
        let N := max (n + 1) (Classical.choose (hex_fin_cov (K_raw n).1 (K_raw n).2))
        have hn_mem : n ∈ Finset.range (N + 1) :=
          Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self n)
            (le_trans (le_max_left _ _) (Nat.le_succ _)))
        exact fun q hq => mem_iUnion₂.mpr ⟨n, hn_mem, hq⟩
      exact ⟨n + 2, hK_sub_int (n + 2) (hW_in hp_W)⟩
    -- Step 3: Finite good-ball cover of each compact annulus `A j = K_exh (j + 1) \ interior (K_exh j)`
    -- inside the open shell `Ω j = interior (K_exh (j + 2)) \ K_prev j`.
    let K_prev : ℕ → Set M := fun j =>
      match j with
      | 0 => ∅
      | j' + 1 => K_exh j'
    have hK_prev_closed : ∀ j, IsClosed (K_prev j) := fun j => by
      cases j with
      | zero => exact isClosed_empty
      | succ j' => exact (hK_compact j').isClosed
    let Ω_shell : ℕ → Set M := fun j => interior (K_exh (j + 2)) \ K_prev j
    have hΩ_open : ∀ j, IsOpen (Ω_shell j) :=
      fun j => isOpen_interior.sdiff (hK_prev_closed j)
    let A_ann : ℕ → Set M := fun j => K_exh (j + 1) \ interior (K_exh j)
    have hA_cpt : ∀ j, IsCompact (A_ann j) :=
      fun j => (hK_compact (j + 1)).diff isOpen_interior
    have hA_sub_Ω : ∀ j, A_ann j ⊆ Ω_shell j := fun j p ⟨hp_in, hp_not⟩ => by
      refine ⟨hK_sub_int (j + 1) hp_in, ?_⟩
      cases j with
      | zero => simp [K_prev]
      | succ j' =>
          intro hp_prev
          exact hp_not (hK_sub_int j' hp_prev)
    have hex_shell_balls : ∀ j : ℕ, ∃ (m : ℕ) (balls : Fin m → GoodTimelikeChartBall4 dev),
        (∀ p ∈ A_ann j, ∃ i : Fin m,
          p ∈ (balls i).e.source ∧ dist ((balls i).e p) (balls i).x₀ < (balls i).r / 4) ∧
        (∀ i : Fin m,
          (balls i).e.symm '' Metric.closedBall (balls i).x₀ (4 * (balls i).r) ⊆ Ω_shell j) := by
      intro j
      choose B_sh hp_sh_src hx₀_sh hsub_sh using
        fun p : A_ann j =>
          exists_goodTimelikeChartBall4_subset_open dev (hΩ_open j) (hA_sub_Ω j p.2)
      let U_q : A_ann j → Set M := fun p =>
        (B_sh p).e.symm '' Metric.ball (B_sh p).x₀ ((B_sh p).r / 4)
      have hUq_open : ∀ p : A_ann j, IsOpen (U_q p) := fun p => by
        have hsub : Metric.ball (B_sh p).x₀ ((B_sh p).r / 4) ⊆ (B_sh p).e.target :=
          (Metric.ball_subset_closedBall.trans
            (Metric.closedBall_subset_closedBall (by linarith [(B_sh p).hr_pos]))).trans
            (B_sh p).hball_sub
        have heq : U_q p = (B_sh p).e.source ∩
            (B_sh p).e ⁻¹' Metric.ball (B_sh p).x₀ ((B_sh p).r / 4) := by
          ext q; constructor
          · rintro ⟨y, hy, rfl⟩
            exact ⟨(B_sh p).e.map_target (hsub hy),
              by rw [mem_preimage, (B_sh p).e.right_inv (hsub hy)]; exact hy⟩
          · rintro ⟨hq_s, hq_b⟩
            exact ⟨(B_sh p).e q, hq_b, (B_sh p).e.left_inv hq_s⟩
        rw [heq]
        exact (B_sh p).e.continuousOn.isOpen_inter_preimage (B_sh p).e.open_source
          Metric.isOpen_ball
      have hcov_A : A_ann j ⊆ ⋃ p : A_ann j, U_q p := fun q hq =>
        mem_iUnion.mpr ⟨⟨q, hq⟩, ⟨(B_sh ⟨q, hq⟩).x₀,
          Metric.mem_ball_self (by linarith [(B_sh ⟨q, hq⟩).hr_pos]),
          by rw [hx₀_sh ⟨q, hq⟩]; exact (B_sh ⟨q, hq⟩).e.left_inv (hp_sh_src ⟨q, hq⟩)⟩⟩
      obtain ⟨F_sh, hF_sh⟩ := (hA_cpt j).elim_finite_subcover U_q hUq_open hcov_A
      let e_fin := F_sh.equivFin
      refine ⟨F_sh.card, fun i => B_sh (e_fin.symm i).1, ?_, fun i => hsub_sh (e_fin.symm i).1⟩
      intro q hq
      rcases mem_iUnion₂.mp (hF_sh hq) with ⟨p, hpF, y, hy_b, rfl⟩
      let i : Fin F_sh.card := e_fin ⟨p, hpF⟩
      have hsym_i : (e_fin.symm i).1 = p := by simp [i]
      have hy_tgt : y ∈ (B_sh p).e.target :=
        (B_sh p).hball_sub (Metric.closedBall_subset_closedBall
          (by linarith [(B_sh p).hr_pos]) (Metric.ball_subset_closedBall hy_b))
      refine ⟨i, ?_, ?_⟩
      · dsimp only; rw [hsym_i]; exact (B_sh p).e.map_target hy_tgt
      · dsimp only; rw [hsym_i, (B_sh p).e.right_inv hy_tgt]; exact Metric.mem_ball.mp hy_b
    choose numBalls ball hball_annulus_cover hball_in_Ω using hex_shell_balls
    have hball_disjoint : ∀ J j : ℕ, J + 2 ≤ j → ∀ i : Fin (numBalls j),
        ∀ p ∈ K_exh (J + 1),
          p ∉ (ball j i).e.symm '' Metric.closedBall (ball j i).x₀ (2 * (ball j i).r) := by
      intro J j hJj i p hp_K hp_img
      have h2_sub_4 : (ball j i).e.symm '' Metric.closedBall (ball j i).x₀ (2 * (ball j i).r) ⊆
          (ball j i).e.symm '' Metric.closedBall (ball j i).x₀ (4 * (ball j i).r) :=
        image_mono (Metric.closedBall_subset_closedBall (by linarith [(ball j i).hr_pos]))
      have hp_Ω : p ∈ Ω_shell j := hball_in_Ω j i (h2_sub_4 hp_img)
      cases j with
      | zero => omega
      | succ j' =>
          have hJ_le : J + 1 ≤ j' := by omega
          exact hp_Ω.2 (hK_mono (J + 1) j' hJ_le hp_K)
    -- Step 4: Smooth radial cutoffs `χ_aux` and feature maps `F_aux`.
    let bump_eucl : ∀ (j : ℕ) (i : Fin (numBalls j)), SpacetimePt4 → ℝ := fun j i x =>
      (⟨(ball j i).r / 2, (ball j i).r, half_pos (ball j i).hr_pos,
        by linarith [(ball j i).hr_pos]⟩ : ContDiffBump (ball j i).x₀) x
    have hbump_cd : ∀ j i, ContDiff ℝ (⊤ : ℕ∞) (bump_eucl j i) := fun j i => by
      let fb : SpacetimePt4 → ContDiffBump (ball j i).x₀ :=
        fun _ => ⟨(ball j i).r / 2, (ball j i).r, half_pos (ball j i).hr_pos,
          by linarith [(ball j i).hr_pos]⟩
      change ContDiff ℝ (⊤ : ℕ∞) (fun x : SpacetimePt4 => fb x x)
      exact ContDiff.contDiffBump (c := fun _ : SpacetimePt4 => (ball j i).x₀)
        (f := fb) (g := id) contDiff_const (contDiff_const (c := (ball j i).r / 2))
        (contDiff_const (c := (ball j i).r)) contDiff_id
    let χ_aux : ∀ j : ℕ, Fin (numBalls j) → M → ℝ := fun j i p =>
      if p ∈ (ball j i).e.source then bump_eucl j i ((ball j i).e p) else 0
    let F_eucl : ∀ (j : ℕ) (i : Fin (numBalls j)),
        SpacetimePt4 → EuclideanSpace ℝ (Fin 5) := fun j i x =>
      (WithLp.equiv 2 (Fin 5 → ℝ)).symm fun k =>
        if hk : k.val = 0 then ((j : ℝ) + 1) * bump_eucl j i x
        else bump_eucl j i x * (x ⟨k.val - 1, by omega⟩ - (ball j i).x₀ ⟨k.val - 1, by omega⟩)
    have hF_eucl_cd : ∀ j i, ContDiff ℝ (⊤ : ℕ∞) (F_eucl j i) := fun j i => by
      have hpi : ContDiff ℝ (⊤ : ℕ∞) (fun x : SpacetimePt4 => fun k : Fin 5 =>
          if hk : k.val = 0 then ((j : ℝ) + 1) * bump_eucl j i x
          else bump_eucl j i x *
            (x ⟨k.val - 1, by omega⟩ - (ball j i).x₀ ⟨k.val - 1, by omega⟩)) := by
        rw [contDiff_pi]
        intro k
        by_cases hk : k.val = 0
        · simp only [hk, ↓reduceDIte]
          exact contDiff_const.mul (hbump_cd j i)
        · simp only [hk, ↓reduceDIte]
          exact (hbump_cd j i).mul
            (((EuclideanSpace.proj ⟨k.val - 1, by omega⟩ : SpacetimePt4 →L[ℝ] ℝ).contDiff).sub
              contDiff_const)
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)).symm.contDiff.comp hpi
    let F_aux : ∀ j : ℕ, Fin (numBalls j) → M → EuclideanSpace ℝ (Fin 5) := fun j i p =>
      if p ∈ (ball j i).e.source then F_eucl j i ((ball j i).e p) else 0
    have hχ_bounds : ∀ j i p, 0 ≤ χ_aux j i p ∧ χ_aux j i p ≤ 1 := fun j i p => by
      dsimp only [χ_aux]
      split_ifs
      · exact ⟨ContDiffBump.nonneg _, ContDiffBump.le_one _⟩
      · exact ⟨le_rfl, zero_le_one⟩
    have hF_zero_coord : ∀ j i p, F_aux j i p 0 = ((j : ℝ) + 1) * χ_aux j i p := fun j i p => by
      dsimp only [F_aux, χ_aux]
      split_ifs with hp
      · change ((WithLp.equiv 2 (Fin 5 → ℝ)).symm _ : EuclideanSpace ℝ (Fin 5)) 0 = _
        simp
      · simp
    have hF_chart_coord : ∀ j i p (α : Fin 4), p ∈ (ball j i).e.source →
        F_aux j i p ⟨α.val + 1, by omega⟩ =
          χ_aux j i p * ((ball j i).e p α - (ball j i).x₀ α) := fun j i p α hp => by
      dsimp only [F_aux, χ_aux, F_eucl]
      simp only [hp, ↓reduceIte]
      change (if hk : α.val + 1 = 0 then ((j : ℝ) + 1) * bump_eucl j i ((ball j i).e p)
        else bump_eucl j i ((ball j i).e p) *
          ((ball j i).e p ⟨α.val + 1 - 1, by omega⟩ -
            (ball j i).x₀ ⟨α.val + 1 - 1, by omega⟩)) = _
      simp
    have hF_zero_outside : ∀ j i p,
        p ∉ (ball j i).e.symm '' Metric.closedBall (ball j i).x₀ (ball j i).r →
          χ_aux j i p = 0 ∧ F_aux j i p = 0 := fun j i p hp_out => by
      dsimp only [χ_aux, F_aux]
      split_ifs with hp_src
      · have hgt : (ball j i).r < dist ((ball j i).e p) (ball j i).x₀ := by
          by_contra hnot
          have hle : dist ((ball j i).e p) (ball j i).x₀ ≤ (ball j i).r := not_lt.mp hnot
          exact hp_out ⟨(ball j i).e p, Metric.mem_closedBall.mpr hle,
            (ball j i).e.left_inv hp_src⟩
        have hb0 : bump_eucl j i ((ball j i).e p) = 0 :=
          ContDiffBump.zero_of_le_dist _ hgt.le
        refine ⟨hb0, ?_⟩
        ext k
        change (if hk : k.val = 0 then _ else _) = 0
        split_ifs <;> simp [hb0]
      · exact ⟨rfl, rfl⟩
    have hKsupp_closed : ∀ j i,
        IsClosed ((ball j i).e.symm '' Metric.closedBall (ball j i).x₀ (ball j i).r) :=
      fun j i => by
        have hsub : Metric.closedBall (ball j i).x₀ (ball j i).r ⊆ (ball j i).e.target :=
          (Metric.closedBall_subset_closedBall (by linarith [(ball j i).hr_pos])).trans
            (ball j i).hball_sub
        exact ((isCompact_closedBall _ _).image_of_continuousOn
          ((ball j i).e.continuousOn_symm.mono hsub)).isClosed
    have hKsupp_sub_src : ∀ j i,
        (ball j i).e.symm '' Metric.closedBall (ball j i).x₀ (ball j i).r ⊆
          (ball j i).e.source := fun j i => by
      rintro q ⟨y, hy, rfl⟩
      exact (ball j i).e.map_target
        ((Metric.closedBall_subset_closedBall (by linarith [(ball j i).hr_pos])).trans
          (ball j i).hball_sub hy)
    have hF_cont : ∀ j i, Continuous (F_aux j i) := fun j i => by
      rw [continuous_iff_continuousAt]
      intro p
      by_cases hp : p ∈ (ball j i).e.source
      · have hev : (F_eucl j i ∘ (ball j i).e) =ᶠ[nhds p] F_aux j i := by
          filter_upwards [(ball j i).e.open_source.mem_nhds hp] with q hq
          dsimp only [Function.comp_apply, F_aux]; simp only [hq, ↓reduceIte]
        exact (((hF_eucl_cd j i).continuous.continuousAt).comp
          ((ball j i).e.continuousOn.continuousAt
            ((ball j i).e.open_source.mem_nhds hp))).congr hev
      · have hp_not : p ∈ ((ball j i).e.symm ''
            Metric.closedBall (ball j i).x₀ (ball j i).r)ᶜ :=
          fun hm => hp (hKsupp_sub_src j i hm)
        have hev : (fun _ : M => (0 : EuclideanSpace ℝ (Fin 5))) =ᶠ[nhds p] F_aux j i := by
          filter_upwards [(hKsupp_closed j i).isOpen_compl.mem_nhds hp_not] with q hq
          exact ((hF_zero_outside j i q hq).2).symm
        exact continuousAt_const.congr hev
    have hF_smooth_chart : ∀ j i (e : OpenPartialHomeomorph M SpacetimePt4),
        IsCompatibleOrientedChart4 dev.atlas e →
        ContDiffOn ℝ (⊤ : ℕ∞) (F_aux j i ∘ e.symm) e.target := fun j i e he_comp => by
      intro x hx_tgt
      by_cases hx_src : e.symm x ∈ (ball j i).e.source
      · let U_tr : Set SpacetimePt4 := e.symm ⁻¹' (ball j i).e.source ∩ e.target
        have hU_open : IsOpen U_tr := by
          rw [show U_tr = e.target ∩ e.symm ⁻¹' (ball j i).e.source from inter_comm _ _]
          exact e.continuousOn_symm.isOpen_inter_preimage e.open_target (ball j i).e.open_source
        have hx_U : x ∈ U_tr := ⟨hx_src, hx_tgt⟩
        have htr_cd : ContDiffOn ℝ (⊤ : ℕ∞) ((ball j i).e ∘ e.symm) U_tr :=
          he_comp.contDiff_to_atlas (ball j i).e (ball j i).he
        have hev : (F_aux j i ∘ e.symm) =ᶠ[nhds x]
            fun y => F_eucl j i (((ball j i).e ∘ e.symm) y) := by
          filter_upwards [hU_open.mem_nhds hx_U] with y hy
          have hy_s : e.symm y ∈ (ball j i).e.source := hy.1
          dsimp only [Function.comp_apply, F_aux]
          simp only [hy_s, ↓reduceIte]
        exact (((hF_eucl_cd j i).contDiffAt.comp x
          (htr_cd.contDiffAt (hU_open.mem_nhds hx_U))).congr_of_eventuallyEq hev).contDiffWithinAt
      · let W_out : Set SpacetimePt4 :=
          e.target ∩ e.symm ⁻¹'
            ((ball j i).e.symm '' Metric.closedBall (ball j i).x₀ (ball j i).r)ᶜ
        have hW_open : IsOpen W_out :=
          e.continuousOn_symm.isOpen_inter_preimage e.open_target
            (hKsupp_closed j i).isOpen_compl
        have hx_W : x ∈ W_out :=
          ⟨hx_tgt, fun hm => hx_src (hKsupp_sub_src j i hm)⟩
        have hev : (F_aux j i ∘ e.symm) =ᶠ[nhds x]
            fun _ => (0 : EuclideanSpace ℝ (Fin 5)) := by
          filter_upwards [hW_open.mem_nhds hx_W] with y hy
          exact (hF_zero_outside j i (e.symm y) hy.2).2
        exact ((contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 5)))).congr_of_eventuallyEq
          hev).contDiffWithinAt
    exact ⟨{
      K_exh := K_exh
      hK_zero := hK_zero
      hK_compact := hK_compact
      hK_sub_int := hK_sub_int
      hK_cover := hK_cover
      numBalls := numBalls
      ball := ball
      hball_annulus_cover := hball_annulus_cover
      hball_disjoint := hball_disjoint
      χ_aux := χ_aux
      F_aux := F_aux
      hχ_bounds := fun j i p => hχ_bounds j i p
      hχ_one_half := fun j i p hp hdist => by
        dsimp only [χ_aux]; simp only [hp, ↓reduceIte]
        exact ContDiffBump.one_of_mem_closedBall _ (Metric.mem_closedBall.mpr hdist)
      hF_zero_coord := hF_zero_coord
      hF_chart_coord := hF_chart_coord
      hF_zero_outside := hF_zero_outside
      hF_cont := hF_cont
      hF_smooth_chart := hF_smooth_chart
    }⟩
  · have hEmp : IsEmpty M := not_nonempty_iff.mp hne
    exact ⟨{
      K_exh := fun _ => ∅
      hK_zero := rfl
      hK_compact := fun _ => isCompact_empty
      hK_sub_int := fun _ => empty_subset _
      hK_cover := fun p => hEmp.elim p
      numBalls := fun _ => 0
      ball := fun _ i => Fin.elim0 i
      hball_annulus_cover := fun _ p _ => hEmp.elim p
      hball_disjoint := fun _ _ _ i => Fin.elim0 i
      χ_aux := fun _ i => Fin.elim0 i
      F_aux := fun _ i => Fin.elim0 i
      hχ_bounds := fun _ i => Fin.elim0 i
      hχ_one_half := fun _ i => Fin.elim0 i
      hF_zero_coord := fun _ i => Fin.elim0 i
      hF_chart_coord := fun _ i => Fin.elim0 i
      hF_zero_outside := fun _ i => Fin.elim0 i
      hF_cont := fun _ i => Fin.elim0 i
      hF_smooth_chart := fun _ i => Fin.elim0 i
    }⟩

/-- Monotonicity of `aux.K_exh` and `interior (aux.K_exh _)`. -/
lemma AuxExhaustionData4.K_exh_mono {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} (aux : AuxExhaustionData4 dev) {m n : ℕ} (hmn : m ≤ n) :
    aux.K_exh m ⊆ aux.K_exh n := by
  induction hmn with
  | refl => exact Subset.rfl
  | @step k _ ih => exact ih.trans ((aux.hK_sub_int k).trans interior_subset)

/-- Every point `p ∈ M` lies in the `r / 4`-ball of some `aux.ball j i` in its first covering
shell `j = Nat.find (aux.hK_cover p)`. -/
lemma AuxExhaustionData4.exists_first_shell_ball {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} (aux : AuxExhaustionData4 dev) (p : M) :
    ∃ j : ℕ, ∃ i : Fin (aux.numBalls j),
      p ∈ interior (aux.K_exh (j + 1)) ∧
      p ∈ (aux.ball j i).e.source ∧
      dist ((aux.ball j i).e p) (aux.ball j i).x₀ < (aux.ball j i).r / 4 := by
  classical
  let j : ℕ := Nat.find (aux.hK_cover p)
  have hj_in : p ∈ interior (aux.K_exh (j + 1)) := Nat.find_spec (aux.hK_cover p)
  have hj_not : p ∉ interior (aux.K_exh j) := by
    cases hEq : j with
    | zero => simp [aux.hK_zero]
    | succ j' =>
        have hlt : j' < j := by omega
        exact Nat.find_min (aux.hK_cover p) hlt
  obtain ⟨i, hp_src, hdist⟩ :=
    aux.hball_annulus_cover j p ⟨interior_subset hj_in, hj_not⟩
  exact ⟨j, i, hj_in, hp_src, hdist⟩

/-- Vanishing of `χ_aux j i` and `F_aux j i` on `aux.K_exh (J + 1)` for all shells `j ≥ J + 2`. -/
lemma AuxExhaustionData4.zero_on_K_exh_of_ge {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} (aux : AuxExhaustionData4 dev)
    {J j : ℕ} (hJj : J + 2 ≤ j) (i : Fin (aux.numBalls j))
    {p : M} (hp : p ∈ aux.K_exh (J + 1)) :
    aux.χ_aux j i p = 0 ∧ aux.F_aux j i p = 0 := by
  refine aux.hF_zero_outside j i p fun hmem => ?_
  have hsub : (aux.ball j i).e.symm '' Metric.closedBall (aux.ball j i).x₀ (aux.ball j i).r ⊆
      (aux.ball j i).e.symm '' Metric.closedBall (aux.ball j i).x₀ (2 * (aux.ball j i).r) :=
    image_mono (Metric.closedBall_subset_closedBall (by linarith [(aux.ball j i).hr_pos]))
  exact aux.hball_disjoint J j hJj i p hp (hsub hmem)

/-- Point separation of `{aux.F_aux j i}` on `M`. -/
lemma AuxExhaustionData4.F_aux_separates_points {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} (aux : AuxExhaustionData4 dev) {p q : M}
    (h : ∀ (j : ℕ) (i : Fin (aux.numBalls j)), aux.F_aux j i p = aux.F_aux j i q) :
    p = q := by
  obtain ⟨j, i, _, hp_src, hdist_p⟩ := aux.exists_first_shell_ball p
  have hχ_p : aux.χ_aux j i p = 1 :=
    aux.hχ_one_half j i p hp_src (le_of_lt (lt_trans hdist_p (by linarith [(aux.ball j i).hr_pos])))
  have hF0_p : aux.F_aux j i p 0 = (j : ℝ) + 1 := by
    rw [aux.hF_zero_coord, hχ_p, mul_one]
  have hF0_q : aux.F_aux j i q 0 = (j : ℝ) + 1 := by
    rw [← h j i]; exact hF0_p
  have hFq_ne : aux.F_aux j i q ≠ 0 := by
    intro h0
    have h1 : aux.F_aux j i q 0 = 0 := by rw [h0]; simp
    have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    linarith
  have hq_in_cb : q ∈ (aux.ball j i).e.symm ''
      Metric.closedBall (aux.ball j i).x₀ (aux.ball j i).r := by
    by_contra hnot
    exact hFq_ne (aux.hF_zero_outside j i q hnot).2
  have hq_src : q ∈ (aux.ball j i).e.source := by
    rcases hq_in_cb with ⟨y, hy, rfl⟩
    exact (aux.ball j i).e.map_target
      ((Metric.closedBall_subset_closedBall (by linarith [(aux.ball j i).hr_pos])).trans
        (aux.ball j i).hball_sub hy)
  have hχ_q : aux.χ_aux j i q = 1 := by
    have h1 := aux.hF_zero_coord j i q
    rw [hF0_q] at h1
    have hj_ne : ((j : ℝ) + 1) ≠ 0 := by positivity
    exact mul_left_cancel₀ hj_ne (by linarith)
  have he_eq : (aux.ball j i).e p = (aux.ball j i).e q := by
    ext α
    have hc_p := aux.hF_chart_coord j i p α hp_src
    have hc_q := aux.hF_chart_coord j i q α hq_src
    rw [hχ_p, one_mul] at hc_p
    rw [hχ_q, one_mul, ← h j i, hc_p] at hc_q
    linarith
  exact (aux.ball j i).e.injOn hp_src hq_src he_eq

/-- Proper continuous exhaustion function `Ψ_exh(p) = ∑_{j, i} (F_aux j i p)_0`. -/
def AuxExhaustionData4.Ψ_exh {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} (aux : AuxExhaustionData4 dev) (p : M) : ℝ :=
  let J := Classical.choose (aux.hK_cover p)
  ∑ j ∈ Finset.range (J + 2), ∑ i : Fin (aux.numBalls j), aux.F_aux j i p 0

/-- On `aux.K_exh (J + 1)`, `aux.Ψ_exh p` agrees with the finite sum up to shell `J + 1`. -/
lemma AuxExhaustionData4.Ψ_exh_eq_finsetSum_of_mem {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} (aux : AuxExhaustionData4 dev)
    {J : ℕ} {p : M} (hp : p ∈ aux.K_exh (J + 1)) :
    aux.Ψ_exh p =
      ∑ j ∈ Finset.range (J + 2), ∑ i : Fin (aux.numBalls j), aux.F_aux j i p 0 := by
  dsimp only [AuxExhaustionData4.Ψ_exh]
  set J₀ := Classical.choose (aux.hK_cover p)
  have hp₀ : p ∈ aux.K_exh (J₀ + 1) :=
    interior_subset (Classical.choose_spec (aux.hK_cover p))
  let M_top : ℕ := max (J₀ + 2) (J + 2)
  have h1 : (∑ j ∈ Finset.range (J₀ + 2), ∑ i : Fin (aux.numBalls j), aux.F_aux j i p 0) =
      ∑ j ∈ Finset.range M_top, ∑ i : Fin (aux.numBalls j), aux.F_aux j i p 0 := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun j _ hj_not => ?_
    have hge : J₀ + 2 ≤ j := not_lt.mp (by simpa [Finset.mem_range] using hj_not)
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [(aux.zero_on_K_exh_of_ge hge i hp₀).2]; simp
  have h2 : (∑ j ∈ Finset.range (J + 2), ∑ i : Fin (aux.numBalls j), aux.F_aux j i p 0) =
      ∑ j ∈ Finset.range M_top, ∑ i : Fin (aux.numBalls j), aux.F_aux j i p 0 := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun j _ hj_not => ?_
    have hge : J + 2 ≤ j := not_lt.mp (by simpa [Finset.mem_range] using hj_not)
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [(aux.zero_on_K_exh_of_ge hge i hp).2]; simp
  exact h1.trans h2.symm

/-- Nonnegativity of `aux.F_aux j i p 0` and `aux.Ψ_exh p`. -/
lemma AuxExhaustionData4.F_aux_zero_nonneg {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} (aux : AuxExhaustionData4 dev)
    (j : ℕ) (i : Fin (aux.numBalls j)) (p : M) :
    0 ≤ aux.F_aux j i p 0 := by
  rw [aux.hF_zero_coord]
  exact mul_nonneg (by positivity) (aux.hχ_bounds j i p).1

lemma AuxExhaustionData4.Ψ_exh_nonneg {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} (aux : AuxExhaustionData4 dev) (p : M) :
    0 ≤ aux.Ψ_exh p :=
  Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => aux.F_aux_zero_nonneg j i p

/-- Continuity of `aux.Ψ_exh`. -/
lemma AuxExhaustionData4.continuous_Ψ_exh {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} (aux : AuxExhaustionData4 dev) :
    Continuous aux.Ψ_exh := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨J, hpJ⟩ := aux.hK_cover p
  have hev : (fun q => ∑ j ∈ Finset.range (J + 2), ∑ i : Fin (aux.numBalls j),
      aux.F_aux j i q 0) =ᶠ[nhds p] aux.Ψ_exh := by
    filter_upwards [isOpen_interior.mem_nhds hpJ] with q hq
    exact (aux.Ψ_exh_eq_finsetSum_of_mem (interior_subset hq)).symm
  have hcont_sum : Continuous (fun q => ∑ j ∈ Finset.range (J + 2),
      ∑ i : Fin (aux.numBalls j), aux.F_aux j i q 0) :=
    continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ =>
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).continuous.comp
        (aux.hF_cont j i)
  exact hcont_sum.continuousAt.congr hev

/-- Every sublevel set `{p : M | aux.Ψ_exh p ≤ B}` is compact in `M`. -/
lemma AuxExhaustionData4.isCompact_sublevel_Ψ_exh {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} (aux : AuxExhaustionData4 dev) (B : ℝ) :
    IsCompact {p : M | aux.Ψ_exh p ≤ B} := by
  obtain ⟨N_B, hNB⟩ := exists_nat_gt B
  refine (aux.hK_compact N_B).of_isClosed_subset
    (isClosed_le aux.continuous_Ψ_exh continuous_const) fun p hp_le => ?_
  have hp_B : aux.Ψ_exh p ≤ B := hp_le
  obtain ⟨j, i, hj_in, hp_src, hdist⟩ := aux.exists_first_shell_ball p
  have hχ1 : aux.χ_aux j i p = 1 :=
    aux.hχ_one_half j i p hp_src (le_of_lt (lt_trans hdist (by linarith [(aux.ball j i).hr_pos])))
  have hF0 : aux.F_aux j i p 0 = (j : ℝ) + 1 := by
    rw [aux.hF_zero_coord, hχ1, mul_one]
  have hΨ_eq := aux.Ψ_exh_eq_finsetSum_of_mem (interior_subset hj_in)
  have hterm_le : aux.F_aux j i p 0 ≤ aux.Ψ_exh p := by
    rw [hΨ_eq]
    have h1 : aux.F_aux j i p 0 ≤ ∑ i' : Fin (aux.numBalls j), aux.F_aux j i' p 0 :=
      Finset.single_le_sum (f := fun i' => aux.F_aux j i' p 0)
        (fun i' _ => aux.F_aux_zero_nonneg j i' p) (Finset.mem_univ i)
    have hj_mem : j ∈ Finset.range (j + 2) := Finset.mem_range.mpr (by omega)
    have h2 : (∑ i' : Fin (aux.numBalls j), aux.F_aux j i' p 0) ≤
        ∑ j' ∈ Finset.range (j + 2), ∑ i' : Fin (aux.numBalls j'), aux.F_aux j' i' p 0 :=
      Finset.single_le_sum
        (f := fun j' => ∑ i' : Fin (aux.numBalls j'), aux.F_aux j' i' p 0)
        (fun j' _ => Finset.sum_nonneg fun i' _ => aux.F_aux_zero_nonneg j' i' p) hj_mem
    exact le_trans h1 h2
  have hj_lt : (j : ℝ) + 1 < (N_B : ℝ) := by
    linarith [hF0, hterm_le, hp_B, hNB]
  have hj1_le : j + 1 ≤ N_B := by
    have hlt_nat : j + 1 < N_B := by exact_mod_cast hj_lt
    omega
  exact aux.K_exh_mono hj1_le (interior_subset hj_in)

/-- Instantaneous auxiliary speed `∑_{j, i} ‖(F_aux j i ∘ γ)'(s)‖` of a curve `γ : ℝ → M`. -/
def AuxExhaustionData4.auxSpeed {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} (aux : AuxExhaustionData4 dev) (γ : ℝ → M) (s : ℝ) : ℝ :=
  let J := Classical.choose (aux.hK_cover (γ s))
  ∑ j ∈ Finset.range (J + 2), ∑ i : Fin (aux.numBalls j),
    ‖deriv (aux.F_aux j i ∘ γ) s‖

/-- Auxiliary arc-length `∫_a^b aux.auxSpeed γ s ds` of a curve `γ : ℝ → M` on `[a, b]`. -/
def AuxExhaustionData4.auxLength {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} (aux : AuxExhaustionData4 dev)
    (a b : ℝ) (γ : ℝ → M) : ℝ :=
  ∫ s in a..b, aux.auxSpeed γ s

lemma AuxExhaustionData4.auxSpeed_nonneg {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} (aux : AuxExhaustionData4 dev) (γ : ℝ → M) (s : ℝ) :
    0 ≤ aux.auxSpeed γ s :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- Any compact subset `K ⊆ M` is contained in `interior (aux.K_exh (J + 1))` for some `J : ℕ`. -/
lemma AuxExhaustionData4.exists_K_exh_superset_of_isCompact {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} (aux : AuxExhaustionData4 dev) {K : Set M} (hK : IsCompact K) :
    ∃ J : ℕ, K ⊆ interior (aux.K_exh (J + 1)) := by
  have hcov : K ⊆ ⋃ j : ℕ, interior (aux.K_exh (j + 1)) :=
    fun p _ => mem_iUnion.mpr (aux.hK_cover p)
  obtain ⟨F, hF_cov⟩ := hK.elim_finite_subcover (fun j => interior (aux.K_exh (j + 1)))
    (fun _ => isOpen_interior) hcov
  refine ⟨F.sup id, hF_cov.trans fun p hp => ?_⟩
  rcases mem_iUnion₂.mp hp with ⟨j, hjF, hpj⟩
  have hle : j + 1 ≤ F.sup id + 1 := Nat.add_le_add_right (Finset.le_sup (f := id) hjF) 1
  exact interior_mono (aux.K_exh_mono hle) hpj

/-- At any `s` where `γ` is continuous and `γ s ∈ interior (aux.K_exh (J + 1))`,
`aux.auxSpeed γ s` equals the finite sum up to shell `J + 1`. -/
lemma AuxExhaustionData4.auxSpeed_eq_finsetSum_of_continuousAt {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} (aux : AuxExhaustionData4 dev) {γ : ℝ → M} {s : ℝ} {J : ℕ}
    (hcont : ContinuousAt γ s) (hsJ : γ s ∈ interior (aux.K_exh (J + 1))) :
    aux.auxSpeed γ s =
      ∑ j ∈ Finset.range (J + 2), ∑ i : Fin (aux.numBalls j),
        ‖deriv (aux.F_aux j i ∘ γ) s‖ := by
  dsimp only [AuxExhaustionData4.auxSpeed]
  set J₀ := Classical.choose (aux.hK_cover (γ s))
  have hsJ₀ : γ s ∈ interior (aux.K_exh (J₀ + 1)) :=
    Classical.choose_spec (aux.hK_cover (γ s))
  have hdrv_zero : ∀ {J_b j : ℕ}, γ s ∈ interior (aux.K_exh (J_b + 1)) → J_b + 2 ≤ j →
      ∀ i : Fin (aux.numBalls j), deriv (aux.F_aux j i ∘ γ) s = 0 := by
    intro J_b j hmem hge i
    have hev : (aux.F_aux j i ∘ γ) =ᶠ[nhds s] fun _ => (0 : EuclideanSpace ℝ (Fin 5)) := by
      filter_upwards [hcont.eventually (isOpen_interior.mem_nhds hmem)] with r hr
      exact (aux.zero_on_K_exh_of_ge hge i (interior_subset hr)).2
    rw [hev.deriv_eq, deriv_const]
  let M_top : ℕ := max (J₀ + 2) (J + 2)
  have h1 : (∑ j ∈ Finset.range (J₀ + 2), ∑ i : Fin (aux.numBalls j),
      ‖deriv (aux.F_aux j i ∘ γ) s‖) =
      ∑ j ∈ Finset.range M_top, ∑ i : Fin (aux.numBalls j),
        ‖deriv (aux.F_aux j i ∘ γ) s‖ := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun j _ hj_not => ?_
    have hge : J₀ + 2 ≤ j := not_lt.mp (by simpa [Finset.mem_range] using hj_not)
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hdrv_zero hsJ₀ hge i, norm_zero]
  have h2 : (∑ j ∈ Finset.range (J + 2), ∑ i : Fin (aux.numBalls j),
      ‖deriv (aux.F_aux j i ∘ γ) s‖) =
      ∑ j ∈ Finset.range M_top, ∑ i : Fin (aux.numBalls j),
        ‖deriv (aux.F_aux j i ∘ γ) s‖ := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun j _ hj_not => ?_
    have hge : J + 2 ≤ j := not_lt.mp (by simpa [Finset.mem_range] using hj_not)
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hdrv_zero hsJ hge i, norm_zero]
  exact h1.trans h2.symm

/-- Pointwise `Finset.sum` of `IntervalIntegrable` functions is `IntervalIntegrable`. -/
lemma intervalIntegrable_finsetSum_fn {E : Type*} [NormedAddCommGroup E] {ι : Type*}
    (S : Finset ι) {a b : ℝ} {f : ι → ℝ → E}
    (hf : ∀ idx ∈ S, IntervalIntegrable (f idx) volume a b) :
    IntervalIntegrable (fun s => ∑ idx ∈ S, f idx s) volume a b := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp
  | @insert x₀ S hx₀ ih =>
      have heq : (fun s => ∑ idx ∈ insert x₀ S, f idx s) =
          ((fun s => f x₀ s) + (fun s => ∑ idx ∈ S, f idx s)) := by
        ext s; exact Finset.sum_insert hx₀
      rw [heq]
      exact (hf x₀ (Finset.mem_insert_self x₀ S)).add
        (ih fun idx hidx => hf idx (Finset.mem_insert_of_mem hidx))

/-- Regularity, integrability, boundedness, and endpoint difference estimates of `aux.F_aux`,
`aux.Ψ_exh`, `aux.auxSpeed`, and `aux.auxLength` along any future causal segment `γ` on `[a, b]`. -/
lemma AuxExhaustionData4.causalSegment_aux_props {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} (aux : AuxExhaustionData4 dev)
    {a b : ℝ} {γ : ℝ → M}
    (hγ : IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec a b γ) :
    (∀ (j : ℕ) (i : Fin (aux.numBalls j)),
      ∃ K_ji : ℝ≥0, LipschitzOnWith K_ji (aux.F_aux j i ∘ γ) (Icc a b)) ∧
    IntervalIntegrable (aux.auxSpeed γ) volume a b ∧
    (∃ M_spd : ℝ, 0 ≤ M_spd ∧ ∀ᵐ s : ℝ ∂volume, s ∈ Ioo a b → aux.auxSpeed γ s ≤ M_spd) ∧
    0 ≤ aux.auxLength a b γ ∧
    (∀ (j : ℕ) (i : Fin (aux.numBalls j)),
      ‖aux.F_aux j i (γ b) - aux.F_aux j i (γ a)‖ ≤ aux.auxLength a b γ) ∧
    |aux.Ψ_exh (γ b) - aux.Ψ_exh (γ a)| ≤ aux.auxLength a b γ := by
  have hab : a ≤ b := hγ.le_ab
  -- 1. Show `aux.F_aux j i ∘ γ` is `LipschitzOnWith` on `Icc a b` by finite chart subdivision.
  have hlip_F : ∀ (j : ℕ) (i : Fin (aux.numBalls j)),
      ∃ K_ji : ℝ≥0, LipschitzOnWith K_ji (aux.F_aux j i ∘ γ) (Icc a b) := by
    intro j i
    have hloc : ∀ t : Icc a b, ∃ δ > 0, ∃ C_t : ℝ≥0,
        LipschitzOnWith C_t (aux.F_aux j i ∘ γ) (Metric.ball t.1 δ ∩ Icc a b) := by
      intro t
      obtain ⟨e, he, hgt_src⟩ := dev.atlas.covers (γ t.1)
      have hnhds : Icc a b ∩ γ ⁻¹' e.source ∈ nhdsWithin t.1 (Icc a b) :=
        inter_mem self_mem_nhdsWithin
          ((hγ.continuousOn t.1 t.2).eventually (e.open_source.mem_nhds hgt_src))
      rw [Metric.mem_nhdsWithin_iff] at hnhds
      obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hnhds
      let s₁ : ℝ := max a (t.1 - δ₀ / 2)
      let s₂ : ℝ := min b (t.1 + δ₀ / 2)
      have has₁ : a ≤ s₁ := le_max_left _ _
      have hs₂b : s₂ ≤ b := min_le_left _ _
      have hs₁₂ : s₁ ≤ s₂ := by
        have ht1 := t.2.1; have ht2 := t.2.2
        dsimp only [s₁, s₂]
        exact max_le (le_min hab (by linarith)) (le_min (by linarith) (by linarith))
      have hmaps_s : MapsTo γ (Icc s₁ s₂) e.source := fun s hs => by
        refine (hδ₀_sub ⟨Metric.mem_ball.mpr ?_, ⟨le_trans has₁ hs.1, le_trans hs.2 hs₂b⟩⟩).2
        rw [Real.dist_eq, abs_lt]
        have h1 : t.1 - δ₀ / 2 ≤ s₁ := le_max_right _ _
        have h2 : s₂ ≤ t.1 + δ₀ / 2 := min_le_right _ _
        exact ⟨by linarith [hs.1, h1], by linarith [hs.2, h2]⟩
      obtain ⟨K_chart, hK_chart⟩ := hγ.locally_lipschitz e he s₁ s₂ has₁ hs₁₂ hs₂b hmaps_s
      let g_F : SpacetimePt4 → EuclideanSpace ℝ (Fin 5) := aux.F_aux j i ∘ e.symm
      have hg_cd : ContDiffOn ℝ (⊤ : ℕ∞) g_F e.target :=
        aux.hF_smooth_chart j i e (isCompatibleOrientedChart4_of_mem_atlas dev.atlas he)
      -- `K_img = (e ∘ γ) '' Icc s₁ s₂` is a compact subset of `e.target`, covered by finitely
      -- many convex balls inside `e.target` on which `g_F` has bounded `fderiv`, and in fact each
      -- coordinate of `g_F ∘ (e ∘ γ)` is Lipschitz on `Icc s₁ s₂`!
      have hcoord_lip : ∀ k : Fin 5, ∃ C_k : ℝ≥0,
          LipschitzOnWith C_k (fun s => g_F ((e ∘ γ) s) k) (Icc s₁ s₂) := by
        intro k
        -- Embed `fun y => g_F y k` into component 0 of `SpacetimePt4` and reuse `lipschitzOnWith_comp_contDiffOn4`!
        let ψ_k : SpacetimePt4 → SpacetimePt4 := fun y => (g_F y k) • basisE4 0
        have hψ_cd : ContDiffOn ℝ 1 ψ_k e.target :=
          (((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).contDiff.comp_contDiffOn
            hg_cd).of_le (by simp)).smul contDiffOn_const
        have hmaps_tgt : MapsTo (e ∘ γ) (Icc s₁ s₂) e.target :=
          fun s hs => e.map_source (hmaps_s hs)
        obtain ⟨⟨C_k, hC_k⟩, _⟩ :=
          lipschitzOnWith_comp_contDiffOn4 hs₁₂ hK_chart e.open_target hψ_cd hmaps_tgt
        refine ⟨C_k, ?_⟩
        have heq_k : (fun s => (ψ_k ∘ (e ∘ γ)) s 0) = fun s => g_F ((e ∘ γ) s) k := by
          ext s; simp [ψ_k, basisE4]
        rw [← heq_k]
        exact lipschitzOnWith_coord4 hC_k 0
      choose C_k hC_k using hcoord_lip
      let C_sum : ℝ≥0 := ∑ k : Fin 5, C_k k
      have hF_s12 : LipschitzOnWith C_sum (aux.F_aux j i ∘ γ) (Icc s₁ s₂) := by
        refine LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ => ?_
        have heq1 : aux.F_aux j i (γ u₁) = g_F ((e ∘ γ) u₁) := by
          dsimp only [g_F, Function.comp_apply]; rw [e.left_inv (hmaps_s hu₁)]
        have heq2 : aux.F_aux j i (γ u₂) = g_F ((e ∘ γ) u₂) := by
          dsimp only [g_F, Function.comp_apply]; rw [e.left_inv (hmaps_s hu₂)]
        dsimp only [Function.comp_apply]
        rw [heq1, heq2, dist_eq_norm, EuclideanSpace.norm_eq]
        have hsq_le : (∑ k : Fin 5, ‖(g_F ((e ∘ γ) u₁) - g_F ((e ∘ γ) u₂)) k‖ ^ 2) ≤
            ((C_sum : ℝ) * dist u₁ u₂) ^ 2 := by
          calc (∑ k : Fin 5, ‖(g_F ((e ∘ γ) u₁) - g_F ((e ∘ γ) u₂)) k‖ ^ 2)
              ≤ (∑ k : Fin 5, ‖(g_F ((e ∘ γ) u₁) - g_F ((e ∘ γ) u₂)) k‖) ^ 2 :=
                Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => norm_nonneg _
            _ ≤ (∑ k : Fin 5, (C_k k : ℝ) * dist u₁ u₂) ^ 2 := by
                refine sq_le_sq' ?_ (Finset.sum_le_sum fun k _ => ?_)
                · have hnn1 : 0 ≤ ∑ k : Fin 5, ‖(g_F ((e ∘ γ) u₁) - g_F ((e ∘ γ) u₂)) k‖ :=
                    Finset.sum_nonneg fun k _ => norm_nonneg _
                  have hnn2 : 0 ≤ ∑ k : Fin 5, (C_k k : ℝ) * dist u₁ u₂ :=
                    Finset.sum_nonneg fun k _ => by positivity
                  linarith
                · rw [PiLp.sub_apply, ← dist_eq_norm]
                  exact (hC_k k).dist_le_mul u₁ hu₁ u₂ hu₂
            _ = ((C_sum : ℝ) * dist u₁ u₂) ^ 2 := by
                dsimp only [C_sum]; push_cast; rw [Finset.sum_mul]
        exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_le⟩
      refine ⟨δ₀ / 2, half_pos hδ₀_pos, C_sum, hF_s12.mono fun s ⟨hs_b, hs_icc⟩ => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs_b
      exact ⟨max_le hs_icc.1 (by linarith [hs_b.1]), le_min hs_icc.2 (by linarith [hs_b.2])⟩
    choose δ hδ_pos C_loc hC_loc using hloc
    have hcov : Icc a b ⊆ ⋃ t : Icc a b, Metric.ball t.1 (δ t / 2) := fun s hs =>
      mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (half_pos (hδ_pos ⟨s, hs⟩))⟩
    obtain ⟨F_cov, hF_cov⟩ :=
      isCompact_Icc.elim_finite_subcover (fun t : Icc a b => Metric.ball t.1 (δ t / 2))
        (fun _ => Metric.isOpen_ball) hcov
    let δ_min : ℝ := F_cov.inf' (by
      rcases nonempty_Icc.mpr hab with ⟨s₀, hs₀⟩
      obtain ⟨t₀, ht₀⟩ := mem_iUnion₂.mp (hF_cov hs₀)
      exact ⟨t₀, ht₀.1⟩) (fun t => δ t / 2)
    have hδmin_pos : 0 < δ_min :=
      (Finset.lt_inf'_iff _).mpr fun t _ => half_pos (hδ_pos t)
    let C_max : ℝ≥0 := F_cov.sup C_loc
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ_min)
    refine ⟨C_max, LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ => ?_⟩
    let σ : ℕ → ℝ := fun k => s₁ + ((k : ℝ) / ((N + 1 : ℕ) : ℝ)) * (s₂ - s₁)
    have hσ0 : σ 0 = s₁ := by simp [σ]
    have hσN : σ (N + 1) = s₂ := by
      dsimp only [σ]
      rw [div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)), one_mul, add_sub_cancel]
    have hσ_mem : ∀ k ≤ N + 1, σ k ∈ Icc a b := by
      intro k hk
      have hθ0 : (0 : ℝ) ≤ (k : ℝ) / ((N + 1 : ℕ) : ℝ) := by positivity
      have hθ1 : (k : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast hk)
      have hconv : σ k = (1 - (k : ℝ) / ((N + 1 : ℕ) : ℝ)) * s₁ +
          ((k : ℝ) / ((N + 1 : ℕ) : ℝ)) * s₂ := by dsimp only [σ]; ring
      rw [hconv]
      exact convex_Icc a b hs₁ hs₂ (by linarith) hθ0 (by ring)
    have hstep : ∀ k < N + 1,
        dist ((aux.F_aux j i ∘ γ) (σ k)) ((aux.F_aux j i ∘ γ) (σ (k + 1))) ≤
          (C_max : ℝ) * (dist s₁ s₂ / (N + 1 : ℕ)) := by
      intro k hk
      have hkm : σ k ∈ Icc a b := hσ_mem k (le_of_lt hk)
      have hk1m : σ (k + 1) ∈ Icc a b := hσ_mem (k + 1) hk
      obtain ⟨t, htF, hσk_ball⟩ := mem_iUnion₂.mp (hF_cov hkm)
      have hstep_dist : dist (σ k) (σ (k + 1)) = dist s₁ s₂ / (N + 1 : ℕ) := by
        dsimp only [σ]
        rw [Real.dist_eq, Real.dist_eq]
        have hdiff : s₁ + ((k : ℝ) / (N + 1 : ℕ)) * (s₂ - s₁) -
            (s₁ + (((k + 1 : ℕ) : ℝ) / (N + 1 : ℕ)) * (s₂ - s₁)) =
            (s₁ - s₂) / (N + 1 : ℕ) := by push_cast; ring
        rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (N + 1 : ℕ))]
      have hstep_lt : dist (σ k) (σ (k + 1)) < δ_min := by
        rw [hstep_dist]
        have hd_le : dist s₁ s₂ ≤ b - a := by
          rw [Real.dist_eq, abs_le]
          exact ⟨by linarith [hs₁.1, hs₂.2], by linarith [hs₁.2, hs₂.1]⟩
        have hlt1 : (b - a) / δ_min < (N + 1 : ℕ) :=
          lt_trans hN (by exact_mod_cast Nat.lt_succ_self N)
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N + 1 : ℕ))]
        linarith [hd_le, (div_lt_iff₀ hδmin_pos).mp hlt1]
      have hδ_le : δ_min ≤ δ t / 2 := Finset.inf'_le _ htF
      have hσk_in : σ k ∈ Metric.ball t.1 (δ t) ∩ Icc a b :=
        ⟨Metric.ball_subset_ball (half_le_self (hδ_pos t).le) hσk_ball, hkm⟩
      have hσk1_in : σ (k + 1) ∈ Metric.ball t.1 (δ t) ∩ Icc a b := by
        refine ⟨Metric.mem_ball.mpr ?_, hk1m⟩
        calc dist (σ (k + 1)) t.1
            ≤ dist (σ (k + 1)) (σ k) + dist (σ k) t.1 := dist_triangle _ _ _
          _ = dist (σ k) (σ (k + 1)) + dist (σ k) t.1 := by rw [dist_comm (σ (k + 1))]
          _ < δ_min + δ t / 2 := add_lt_add hstep_lt (Metric.mem_ball.mp hσk_ball)
          _ ≤ δ t := by linarith [hδ_le]
      calc dist ((aux.F_aux j i ∘ γ) (σ k)) ((aux.F_aux j i ∘ γ) (σ (k + 1)))
          ≤ (C_loc t : ℝ) * dist (σ k) (σ (k + 1)) := (hC_loc t).dist_le_mul _ hσk_in _ hσk1_in
        _ = (C_loc t : ℝ) * (dist s₁ s₂ / (N + 1 : ℕ)) := by rw [hstep_dist]
        _ ≤ (C_max : ℝ) * (dist s₁ s₂ / (N + 1 : ℕ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.le_sup htF) (by positivity)
    calc dist ((aux.F_aux j i ∘ γ) s₁) ((aux.F_aux j i ∘ γ) s₂)
        = dist ((aux.F_aux j i ∘ γ) (σ 0)) ((aux.F_aux j i ∘ γ) (σ (N + 1))) := by rw [hσ0, hσN]
      _ ≤ ∑ k ∈ Finset.range (N + 1),
            dist ((aux.F_aux j i ∘ γ) (σ k)) ((aux.F_aux j i ∘ γ) (σ (k + 1))) :=
          dist_le_range_sum_dist (fun k => (aux.F_aux j i ∘ γ) (σ k)) (N + 1)
      _ ≤ ∑ k ∈ Finset.range (N + 1), (C_max : ℝ) * (dist s₁ s₂ / (N + 1 : ℕ)) :=
          Finset.sum_le_sum fun k hk => hstep k (Finset.mem_range.mp hk)
      _ = (C_max : ℝ) * dist s₁ s₂ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)]
  -- 2. FTC and integrability for each `F_aux j i ∘ γ`.
  choose K_ji hK_ji using hlip_F
  have hF_ftc : ∀ (j : ℕ) (i : Fin (aux.numBalls j)),
      (∀ᵐ s : ℝ ∂volume, s ∈ Ioo a b →
        DifferentiableAt ℝ (aux.F_aux j i ∘ γ) s ∧
        ‖deriv (aux.F_aux j i ∘ γ) s‖ ≤ 5 * (K_ji j i : ℝ) ∧
        ∀ k : Fin 5, deriv (aux.F_aux j i ∘ γ) s k = deriv (fun r => aux.F_aux j i (γ r) k) s) ∧
      IntervalIntegrable (fun s => ‖deriv (aux.F_aux j i ∘ γ) s‖) volume a b ∧
      ∀ k : Fin 5,
        IntervalIntegrable (deriv fun r => aux.F_aux j i (γ r) k) volume a b ∧
        (∫ s in a..b, deriv (fun r => aux.F_aux j i (γ r) k) s) =
          aux.F_aux j i (γ b) k - aux.F_aux j i (γ a) k := by
    intro j i
    have hpt4_lip : ∀ k : Fin 5,
        LipschitzOnWith (K_ji j i)
          (fun r => (aux.F_aux j i (γ r) k) • basisE4 0) (Icc a b) := fun k => by
      refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ => ?_
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
      have hb1 : ‖basisE4 0‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        simp [basisE4]
      rw [hb1, mul_one]
      have h1 := PiLp.norm_apply_le (aux.F_aux j i (γ s₁) - aux.F_aux j i (γ s₂)) k
      rw [PiLp.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at h1
      exact le_trans h1 ((hK_ji j i).dist_le_mul s₁ hs₁ s₂ hs₂)
    have hftc_k : ∀ k : Fin 5,
        (∀ᵐ s : ℝ ∂volume, s ∈ Ioo a b →
          DifferentiableAt ℝ (fun r => aux.F_aux j i (γ r) k) s ∧
          ‖deriv (fun r => aux.F_aux j i (γ r) k) s‖ ≤ (K_ji j i : ℝ)) ∧
        IntervalIntegrable (deriv fun r => aux.F_aux j i (γ r) k) volume a b ∧
        (∫ s in a..b, deriv (fun r => aux.F_aux j i (γ r) k) s) =
          aux.F_aux j i (γ b) k - aux.F_aux j i (γ a) k := by
      intro k
      obtain ⟨hae1, hftc1⟩ := lipschitzOnWith_spacetimePt4_ftc hab (hpt4_lip k)
      have heq0 : (fun r => ((aux.F_aux j i (γ r) k) • basisE4 0) 0) =
          fun r => aux.F_aux j i (γ r) k := by
        ext r; simp [basisE4]
      refine ⟨?_, ?_, ?_⟩
      · filter_upwards [hae1] with s hs hs_ioo
        simpa only [heq0] using (hs hs_ioo).2 0
      · simpa only [heq0] using (hftc1 0).1
      · have h2 := (hftc1 0).2
        have hval : ∀ r, ((aux.F_aux j i (γ r) k) • basisE4 0) 0 = aux.F_aux j i (γ r) k :=
          fun r => by simp [basisE4]
        simpa only [heq0, hval] using h2
    have hae_all : ∀ᵐ s : ℝ ∂volume, ∀ k : Fin 5, s ∈ Ioo a b →
        DifferentiableAt ℝ (fun r => aux.F_aux j i (γ r) k) s ∧
        ‖deriv (fun r => aux.F_aux j i (γ r) k) s‖ ≤ (K_ji j i : ℝ) :=
      ae_all_iff.mpr fun k => (hftc_k k).1
    have hae_vec : ∀ᵐ s : ℝ ∂volume, s ∈ Ioo a b →
        DifferentiableAt ℝ (aux.F_aux j i ∘ γ) s ∧
        ‖deriv (aux.F_aux j i ∘ γ) s‖ ≤ 5 * (K_ji j i : ℝ) ∧
        ∀ k : Fin 5, deriv (aux.F_aux j i ∘ γ) s k =
          deriv (fun r => aux.F_aux j i (γ r) k) s := by
      filter_upwards [hae_all] with s hs hs_ioo
      let e5 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)
      have hdiff_pi : DifferentiableAt ℝ (fun r => fun k : Fin 5 => aux.F_aux j i (γ r) k) s :=
        differentiableAt_pi.mpr fun k => (hs k hs_ioo).1
      have hfn_eq : aux.F_aux j i ∘ γ =
          e5.symm ∘ (fun r => fun k : Fin 5 => aux.F_aux j i (γ r) k) := rfl
      have hdiff_v : DifferentiableAt ℝ (aux.F_aux j i ∘ γ) s := by
        rw [hfn_eq]; exact e5.symm.differentiableAt.comp s hdiff_pi
      have hcoord_d : ∀ k : Fin 5,
          deriv (aux.F_aux j i ∘ γ) s k = deriv (fun r => aux.F_aux j i (γ r) k) s := by
        intro k
        let pk : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ := EuclideanSpace.proj k
        have hhd : HasDerivAt (pk ∘ (aux.F_aux j i ∘ γ)) (pk (deriv (aux.F_aux j i ∘ γ) s)) s :=
          pk.hasFDerivAt.comp_hasDerivAt s hdiff_v.hasDerivAt
        exact hhd.deriv.symm
      have hnorm_le : ‖deriv (aux.F_aux j i ∘ γ) s‖ ≤ 5 * (K_ji j i : ℝ) := by
        rw [EuclideanSpace.norm_eq]
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        calc (∑ k : Fin 5, ‖deriv (aux.F_aux j i ∘ γ) s k‖ ^ 2)
            ≤ ∑ _k : Fin 5, (K_ji j i : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [hcoord_d k]
              exact sq_le_sq' (by linarith [norm_nonneg (deriv (fun r => aux.F_aux j i (γ r) k) s),
                (hs k hs_ioo).2]) (hs k hs_ioo).2
          _ = 5 * (K_ji j i : ℝ) ^ 2 := by simp
          _ ≤ (5 * (K_ji j i : ℝ)) ^ 2 := by nlinarith [sq_nonneg (K_ji j i : ℝ)]
      exact ⟨hdiff_v, hnorm_le, hcoord_d⟩
    have hint_norm : IntervalIntegrable (fun s => ‖deriv (aux.F_aux j i ∘ γ) s‖) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      let g_ae : ℝ → ℝ := fun s =>
        Real.sqrt (∑ k : Fin 5, (deriv (fun r => aux.F_aux j i (γ r) k) s) ^ 2)
      have hg_int : IntegrableOn g_ae (Ioc a b) volume := by
        have hsum_meas : ∀ T : Finset (Fin 5),
            AEStronglyMeasurable
              (fun s => ∑ k ∈ T, (deriv (fun r => aux.F_aux j i (γ r) k) s) ^ 2)
              (volume.restrict (Ioc a b)) := by
          intro T
          induction T using Finset.induction_on with
          | empty => simpa using aestronglyMeasurable_const
          | @insert k₀ T hk₀ ih =>
              have h1 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
                (hftc_k k₀).2.1).aestronglyMeasurable
              have hsq : AEStronglyMeasurable
                  (fun s => (deriv (fun r => aux.F_aux j i (γ r) k₀) s) ^ 2)
                  (volume.restrict (Ioc a b)) := h1.pow 2
              have heq_ins : (fun s => ∑ k ∈ insert k₀ T,
                  (deriv (fun r => aux.F_aux j i (γ r) k) s) ^ 2) =
                ((fun s => (deriv (fun r => aux.F_aux j i (γ r) k₀) s) ^ 2) +
                 (fun s => ∑ k ∈ T, (deriv (fun r => aux.F_aux j i (γ r) k) s) ^ 2)) := by
                ext s; exact Finset.sum_insert hk₀
              rw [heq_ins]
              exact hsq.add ih
        have hg_meas : AEStronglyMeasurable g_ae (volume.restrict (Ioc a b)) :=
          Continuous.comp_aestronglyMeasurable Real.continuous_sqrt (hsum_meas Finset.univ)
        refine Integrable.mono' (integrableOn_const (C := 5 * (K_ji j i : ℝ))
          (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)) hg_meas ?_
        rw [ae_restrict_iff' measurableSet_Ioc]
        have hne_b : ∀ᵐ s : ℝ ∂volume, s ≠ b := by simp [ae_iff, measure_singleton]
        filter_upwards [hae_vec, hne_b] with s hs hsb hs_ioc
        obtain ⟨_, hnb, hcd⟩ := hs ⟨hs_ioc.1, lt_of_le_of_ne hs_ioc.2 hsb⟩
        have hgeq : g_ae s = ‖deriv (aux.F_aux j i ∘ γ) s‖ := by
          rw [EuclideanSpace.norm_eq]
          dsimp only [g_ae]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hcd k, Real.norm_eq_abs, sq_abs]
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        show g_ae s ≤ 5 * (K_ji j i : ℝ)
        rw [hgeq]
        exact hnb
      refine hg_int.congr_fun_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      have hne_b : ∀ᵐ s : ℝ ∂volume, s ≠ b := by simp [ae_iff, measure_singleton]
      filter_upwards [hae_vec, hne_b] with s hs hsb hs_ioc
      obtain ⟨_, _, hcd⟩ := hs ⟨hs_ioc.1, lt_of_le_of_ne hs_ioc.2 hsb⟩
      rw [EuclideanSpace.norm_eq]
      dsimp only [g_ae]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hcd k, Real.norm_eq_abs, sq_abs]
    exact ⟨hae_vec, hint_norm, fun k => (hftc_k k).2⟩
  -- 3. Finite-shell representation of `aux.auxSpeed γ` on `Ioo a b`.
  obtain ⟨J, hJ_cov⟩ := aux.exists_K_exh_superset_of_isCompact
    (isCompact_Icc.image_of_continuousOn hγ.continuousOn)
  have hspd_eq_ioo : ∀ s ∈ Ioo a b,
      aux.auxSpeed γ s =
        ∑ j ∈ Finset.range (J + 2), ∑ i : Fin (aux.numBalls j),
          ‖deriv (aux.F_aux j i ∘ γ) s‖ := by
    intro s hs
    exact aux.auxSpeed_eq_finsetSum_of_continuousAt
      (hγ.continuousOn.continuousAt (Icc_mem_nhds hs.1 hs.2))
      (hJ_cov ⟨s, Ioo_subset_Icc_self hs, rfl⟩)
  let spd_fin : ℝ → ℝ := fun s =>
    ∑ j ∈ Finset.range (J + 2), ∑ i : Fin (aux.numBalls j),
      ‖deriv (aux.F_aux j i ∘ γ) s‖
  have hspd_int_fin : IntervalIntegrable spd_fin volume a b :=
    intervalIntegrable_finsetSum_fn (Finset.range (J + 2)) fun j _ =>
      intervalIntegrable_finsetSum_fn Finset.univ fun i _ => (hF_ftc j i).2.1
  have hae_spd_ioc : spd_fin =ᵐ[volume.restrict (uIoc a b)] aux.auxSpeed γ := by
    rw [uIoc_of_le hab, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    have hne_b : ∀ᵐ s : ℝ ∂volume, s ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [hne_b] with s hsb hs_ioc
    exact (hspd_eq_ioo s ⟨hs_ioc.1, lt_of_le_of_ne hs_ioc.2 hsb⟩).symm
  have hspd_int : IntervalIntegrable (aux.auxSpeed γ) volume a b :=
    hspd_int_fin.congr_ae hae_spd_ioc
  have hlen_eq : aux.auxLength a b γ = ∫ s in a..b, spd_fin s :=
    intervalIntegral.integral_congr_ae (by
      rw [uIoc_of_le hab] at hae_spd_ioc
      rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hab]
      exact hae_spd_ioc.symm)
  -- 4. Uniform `L^∞` bound on `aux.auxSpeed γ` over `Ioo a b`.
  let M_spd : ℝ := ∑ j ∈ Finset.range (J + 2), ∑ i : Fin (aux.numBalls j), 5 * (K_ji j i : ℝ)
  have hM_nn : 0 ≤ M_spd :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => by positivity
  have hae_M : ∀ᵐ s : ℝ ∂volume, s ∈ Ioo a b → aux.auxSpeed γ s ≤ M_spd := by
    have hae_fin : ∀ T : Finset ℕ, ∀ᵐ s : ℝ ∂volume, ∀ j ∈ T, ∀ i : Fin (aux.numBalls j),
        s ∈ Ioo a b → ‖deriv (aux.F_aux j i ∘ γ) s‖ ≤ 5 * (K_ji j i : ℝ) := by
      intro T
      induction T using Finset.induction_on with
      | empty => exact Eventually.of_forall fun _ _ h => (Finset.notMem_empty _ h).elim
      | @insert j₀ T hj₀ ih =>
          have hj₀_ae : ∀ᵐ s : ℝ ∂volume, ∀ i : Fin (aux.numBalls j₀),
              s ∈ Ioo a b → ‖deriv (aux.F_aux j₀ i ∘ γ) s‖ ≤ 5 * (K_ji j₀ i : ℝ) := by
            rw [ae_all_iff]
            intro i
            filter_upwards [(hF_ftc j₀ i).1] with s hs hs_ioo using (hs hs_ioo).2.1
          filter_upwards [hj₀_ae, ih] with s hs₀ hsT j hj
          rcases Finset.mem_insert.mp hj with rfl | hjT
          · exact hs₀
          · exact hsT j hjT
    filter_upwards [hae_fin (Finset.range (J + 2))] with s hs hs_ioo
    rw [hspd_eq_ioo s hs_ioo]
    exact Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i _ => hs j hj i hs_ioo
  -- 5. Nonnegativity of `auxLength`, `‖F_aux j i (γ b) - F_aux j i (γ a)‖ ≤ auxLength`,
  --    and `|Ψ_exh (γ b) - Ψ_exh (γ a)| ≤ auxLength`.
  have hlen_nn : 0 ≤ aux.auxLength a b γ :=
    intervalIntegral.integral_nonneg hab fun s _ => aux.auxSpeed_nonneg γ s
  have hF_diff_le : ∀ (j : ℕ) (i : Fin (aux.numBalls j)),
      ‖aux.F_aux j i (γ b) - aux.F_aux j i (γ a)‖ ≤ aux.auxLength a b γ := by
    intro j i
    by_cases hj_lt : j < J + 2
    · -- `j ∈ Finset.range (J + 2)`: bound via Bochner/coordinate FTC.
      have hvec_int : IntervalIntegrable (fun s => deriv (aux.F_aux j i ∘ γ) s) volume a b := by
        let v_sum : ℝ → EuclideanSpace ℝ (Fin 5) := fun s =>
          ∑ k : Fin 5, (deriv (fun r => aux.F_aux j i (γ r) k) s) •
            EuclideanSpace.single k (1 : ℝ)
        have hv_int : IntervalIntegrable v_sum volume a b :=
          intervalIntegrable_finsetSum_fn Finset.univ fun k _ =>
            ⟨(((hF_ftc j i).2.2 k).1).1.smul_const (EuclideanSpace.single k (1 : ℝ)),
             (((hF_ftc j i).2.2 k).1).2.smul_const (EuclideanSpace.single k (1 : ℝ))⟩
        refine hv_int.congr_ae ?_
        have h1 : ∀ᵐ s : ℝ ∂(volume.restrict (Ioc a b)),
            v_sum s = deriv (aux.F_aux j i ∘ γ) s := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          have hne_b : ∀ᵐ s : ℝ ∂volume, s ≠ b := by simp [ae_iff, measure_singleton]
          filter_upwards [(hF_ftc j i).1, hne_b] with s hs hsb hs_ioc
          obtain ⟨_, _, hcd⟩ := hs ⟨hs_ioc.1, lt_of_le_of_ne hs_ioc.2 hsb⟩
          ext k
          dsimp only [v_sum]
          rw [piLp_sum_apply, Finset.sum_eq_single k]
          · simp [hcd k]
          · intro k' _ hne; simp [hne.symm]
          · intro h; exact (h (Finset.mem_univ k)).elim
        rwa [uIoc_of_le hab]
      have hvec_ftc : (∫ s in a..b, deriv (aux.F_aux j i ∘ γ) s) =
          aux.F_aux j i (γ b) - aux.F_aux j i (γ a) := by
        ext k
        let pk : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ := EuclideanSpace.proj k
        have hpk_int : pk (∫ s in a..b, deriv (aux.F_aux j i ∘ γ) s) =
            ∫ s in a..b, pk (deriv (aux.F_aux j i ∘ γ) s) :=
          (pk.intervalIntegral_comp_comm hvec_int).symm
        change pk (∫ s in a..b, deriv (aux.F_aux j i ∘ γ) s) =
          aux.F_aux j i (γ b) k - aux.F_aux j i (γ a) k
        rw [hpk_int]
        have hcongr : (∫ s in a..b, pk (deriv (aux.F_aux j i ∘ γ) s)) =
            ∫ s in a..b, deriv (fun r => aux.F_aux j i (γ r) k) s := by
          refine intervalIntegral.integral_congr_ae ?_
          have hne_b : ∀ᵐ s : ℝ ∂volume, s ≠ b := by simp [ae_iff, measure_singleton]
          filter_upwards [(hF_ftc j i).1, hne_b] with s hs hsb hs_u
          rw [uIoc_of_le hab] at hs_u
          exact (hs ⟨hs_u.1, lt_of_le_of_ne hs_u.2 hsb⟩).2.2 k
        rw [hcongr, ((hF_ftc j i).2.2 k).2]
      calc ‖aux.F_aux j i (γ b) - aux.F_aux j i (γ a)‖
          = ‖∫ s in a..b, deriv (aux.F_aux j i ∘ γ) s‖ := by rw [← hvec_ftc]
        _ ≤ ∫ s in a..b, ‖deriv (aux.F_aux j i ∘ γ) s‖ :=
            intervalIntegral.norm_integral_le_integral_norm hab
        _ ≤ ∫ s in a..b, spd_fin s := by
            refine intervalIntegral.integral_mono_on hab (hF_ftc j i).2.1 hspd_int_fin fun s _ => ?_
            have h1 : ‖deriv (aux.F_aux j i ∘ γ) s‖ ≤
                ∑ i' : Fin (aux.numBalls j), ‖deriv (aux.F_aux j i' ∘ γ) s‖ :=
              Finset.single_le_sum (f := fun i' => ‖deriv (aux.F_aux j i' ∘ γ) s‖)
                (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
            have h2 : (∑ i' : Fin (aux.numBalls j), ‖deriv (aux.F_aux j i' ∘ γ) s‖) ≤ spd_fin s :=
              Finset.single_le_sum
                (f := fun j' => ∑ i' : Fin (aux.numBalls j'), ‖deriv (aux.F_aux j' i' ∘ γ) s‖)
                (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
                (Finset.mem_range.mpr hj_lt)
            exact le_trans h1 h2
        _ = aux.auxLength a b γ := hlen_eq.symm
    · -- `j ≥ J + 2`: both `F_aux j i (γ b)` and `F_aux j i (γ a)` vanish!
      have hge : J + 2 ≤ j := not_lt.mp hj_lt
      have hza : aux.F_aux j i (γ a) = 0 :=
        (aux.zero_on_K_exh_of_ge hge i
          (interior_subset (hJ_cov ⟨a, ⟨le_rfl, hab⟩, rfl⟩))).2
      have hzb : aux.F_aux j i (γ b) = 0 :=
        (aux.zero_on_K_exh_of_ge hge i
          (interior_subset (hJ_cov ⟨b, ⟨hab, le_rfl⟩, rfl⟩))).2
      rw [hza, hzb, sub_self, norm_zero]
      exact hlen_nn
  have hΨ_diff_le : |aux.Ψ_exh (γ b) - aux.Ψ_exh (γ a)| ≤ aux.auxLength a b γ := by
    have hΨa := aux.Ψ_exh_eq_finsetSum_of_mem
      (interior_subset (hJ_cov ⟨a, ⟨le_rfl, hab⟩, rfl⟩))
    have hΨb := aux.Ψ_exh_eq_finsetSum_of_mem
      (interior_subset (hJ_cov ⟨b, ⟨hab, le_rfl⟩, rfl⟩))
    rw [hΨa, hΨb, ← Finset.sum_sub_distrib]
    have hsub_in : (∑ j ∈ Finset.range (J + 2),
        ((∑ i : Fin (aux.numBalls j), aux.F_aux j i (γ b) 0) -
         (∑ i : Fin (aux.numBalls j), aux.F_aux j i (γ a) 0))) =
        ∑ j ∈ Finset.range (J + 2), ∑ i : Fin (aux.numBalls j),
          (aux.F_aux j i (γ b) 0 - aux.F_aux j i (γ a) 0) :=
      Finset.sum_congr rfl fun _ _ => (Finset.sum_sub_distrib _ _).symm
    rw [hsub_in]
    have hsum_int : (∑ j ∈ Finset.range (J + 2), ∑ i : Fin (aux.numBalls j),
        (aux.F_aux j i (γ b) 0 - aux.F_aux j i (γ a) 0)) =
        ∫ s in a..b, ∑ j ∈ Finset.range (J + 2), ∑ i : Fin (aux.numBalls j),
          deriv (fun r => aux.F_aux j i (γ r) 0) s := by
      have hi_outer : ∀ j ∈ Finset.range (J + 2),
          IntervalIntegrable (fun s => ∑ i : Fin (aux.numBalls j),
            deriv (fun r => aux.F_aux j i (γ r) 0) s) volume a b :=
        fun j _ => intervalIntegrable_finsetSum_fn Finset.univ fun i _ => ((hF_ftc j i).2.2 0).1
      rw [intervalIntegral.integral_finsetSum hi_outer]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_finsetSum fun i _ => ((hF_ftc j i).2.2 0).1]
      refine Finset.sum_congr rfl fun i _ => (((hF_ftc j i).2.2 0).2).symm
    rw [hsum_int, ← Real.norm_eq_abs]
    have hi_tot : IntervalIntegrable
        (fun s => ∑ j ∈ Finset.range (J + 2), ∑ i : Fin (aux.numBalls j),
          deriv (fun r => aux.F_aux j i (γ r) 0) s) volume a b :=
      intervalIntegrable_finsetSum_fn (Finset.range (J + 2)) fun j _ =>
        intervalIntegrable_finsetSum_fn Finset.univ fun i _ => ((hF_ftc j i).2.2 0).1
    calc ‖∫ s in a..b, ∑ j ∈ Finset.range (J + 2), ∑ i : Fin (aux.numBalls j),
          deriv (fun r => aux.F_aux j i (γ r) 0) s‖
        ≤ ∫ s in a..b, ‖∑ j ∈ Finset.range (J + 2), ∑ i : Fin (aux.numBalls j),
            deriv (fun r => aux.F_aux j i (γ r) 0) s‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ s in a..b, spd_fin s := by
          refine intervalIntegral.integral_mono_ae_restrict hab hi_tot.norm hspd_int_fin ?_
          change ∀ᵐ s : ℝ ∂(volume.restrict (Icc a b)), _ ≤ spd_fin s
          rw [ae_restrict_iff' measurableSet_Icc]
          have hne_a : ∀ᵐ s : ℝ ∂volume, s ≠ a := by simp [ae_iff, measure_singleton]
          have hne_b : ∀ᵐ s : ℝ ∂volume, s ≠ b := by simp [ae_iff, measure_singleton]
          have hae_c0 : ∀ T : Finset ℕ, ∀ᵐ s : ℝ ∂volume, ∀ j ∈ T,
              ∀ i : Fin (aux.numBalls j), s ∈ Ioo a b →
                deriv (aux.F_aux j i ∘ γ) s 0 =
                  deriv (fun r => aux.F_aux j i (γ r) 0) s := by
            intro T
            induction T using Finset.induction_on with
            | empty => exact Eventually.of_forall fun _ _ h => (Finset.notMem_empty _ h).elim
            | @insert j₀ T _ ih =>
                have hj₀_ae : ∀ᵐ s : ℝ ∂volume, ∀ i : Fin (aux.numBalls j₀),
                    s ∈ Ioo a b → deriv (aux.F_aux j₀ i ∘ γ) s 0 =
                      deriv (fun r => aux.F_aux j₀ i (γ r) 0) s := by
                  rw [ae_all_iff]; intro i
                  filter_upwards [(hF_ftc j₀ i).1] with s hs hs_ioo using (hs hs_ioo).2.2 0
                filter_upwards [hj₀_ae, ih] with s hs₀ hsT j hj
                rcases Finset.mem_insert.mp hj with rfl | hjT
                · exact hs₀
                · exact hsT j hjT
          filter_upwards [hae_c0 (Finset.range (J + 2)), hne_a, hne_b] with s hsc0 hsa hsb hs_icc
          have hs_ioo : s ∈ Ioo a b :=
            ⟨lt_of_le_of_ne hs_icc.1 (Ne.symm hsa), lt_of_le_of_ne hs_icc.2 hsb⟩
          calc ‖∑ j ∈ Finset.range (J + 2), ∑ i : Fin (aux.numBalls j),
                deriv (fun r => aux.F_aux j i (γ r) 0) s‖
              ≤ ∑ j ∈ Finset.range (J + 2),
                  ‖∑ i : Fin (aux.numBalls j), deriv (fun r => aux.F_aux j i (γ r) 0) s‖ :=
                norm_sum_le _ _
            _ ≤ ∑ j ∈ Finset.range (J + 2), ∑ i : Fin (aux.numBalls j),
                  ‖deriv (fun r => aux.F_aux j i (γ r) 0) s‖ :=
                Finset.sum_le_sum fun j _ => norm_sum_le _ _
            _ ≤ spd_fin s := by
                refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i _ => ?_
                rw [← hsc0 j hj i hs_ioo]
                exact PiLp.norm_apply_le (deriv (aux.F_aux j i ∘ γ) s) 0
      _ = aux.auxLength a b γ := hlen_eq.symm
  exact ⟨fun j i => ⟨K_ji j i, hK_ji j i⟩, hspd_int, ⟨M_spd, hM_nn, hae_M⟩,
    hlen_nn, hF_diff_le, hΨ_diff_le⟩

/-- Additivity of `aux.auxLength` across an intermediate point `b ∈ [a, c]` of a future causal
segment `γ`. -/
lemma AuxExhaustionData4.auxLength_add_adjacent {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} (aux : AuxExhaustionData4 dev)
    {a b c : ℝ} {γ : ℝ → M} (hab : a ≤ b) (hbc : b ≤ c)
    (hγ : IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec a c γ) :
    aux.auxLength a b γ + aux.auxLength b c γ = aux.auxLength a c γ :=
  intervalIntegral.integral_add_adjacent_intervals
    (aux.causalSegment_aux_props (hγ.restrict le_rfl hab hbc)).2.1
    (aux.causalSegment_aux_props (hγ.restrict hab hbc le_rfl)).2.1

/-- Any future causal segment `γ` on `[a, b]` (`a ≤ b`) starting at
`γ a ∈ inCausalFutureOfSet4 dev dev.cauchySlice` can be extended backwards to a future causal
segment `γ'` on `[a', b']` (`a' < b'`) starting directly on `dev.cauchySlice` with the same
future endpoint `γ' b' = γ b` and `aux.auxLength a b γ ≤ aux.auxLength a' b' γ'`
(unless `a = b` and `γ a ∈ dev.cauchySlice`, where `aux.auxLength a b γ = 0`). -/
lemma AuxExhaustionData4.exists_slice_start_ge_auxLength {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} (aux : AuxExhaustionData4 dev)
    {a b : ℝ} {γ : ℝ → M}
    (hγ : IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec a b γ)
    (ha_fut : inCausalFutureOfSet4 dev dev.cauchySlice (γ a)) :
    aux.auxLength a b γ = 0 ∨
      ∃ (a' b' : ℝ) (γ' : ℝ → M),
        a' < b' ∧
        IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec a' b' γ' ∧
        γ' a' ∈ dev.cauchySlice ∧
        γ' b' = γ b ∧
        aux.auxLength a b γ ≤ aux.auxLength a' b' γ' := by
  by_cases hab_eq : a = b
  · subst hab_eq
    left
    dsimp only [AuxExhaustionData4.auxLength]
    exact intervalIntegral.integral_same
  · have hab_lt : a < b := lt_of_le_of_ne hγ.le_ab hab_eq
    rcases ha_fut with ha_sl | ⟨p₀, hp₀_sl, a₀, b₀, γ₀, hab₀, hγ₀, hγ₀_start, hγ₀_end⟩
    · right
      exact ⟨a, b, γ, hab_lt, hγ, ha_sl, rfl, le_rfl⟩
    · right
      -- Shift `γ₀` by `d := a - b₀` so `γ₀_sh (a₀ + d) = p₀` and `γ₀_sh a = γ a`, then concatenate with `γ` on `[a, b]`.
      let d : ℝ := a - b₀
      let a' : ℝ := a₀ + d
      have ha'_lt_a : a' < a := by dsimp only [a', d]; linarith [hab₀]
      let γ₀_sh : ℝ → M := fun s => γ₀ (s - d)
      have hγ₀_sh : IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec a' a γ₀_sh := by
        refine {
          le_ab := ha'_lt_a.le
          continuousOn := hγ₀.continuousOn.comp (continuousOn_id.sub continuousOn_const)
            fun s hs => ⟨by dsimp only [a', d] at hs ⊢; linarith [hs.1],
                         by dsimp only [d] at hs ⊢; linarith [hs.2]⟩
          locally_lipschitz := fun e he s₁ s₂ has₁ hs₁₂ hs₂a hmaps => ?_
          ae_future_causal := fun e he => ?_
        }
        · obtain ⟨K₀, hK₀⟩ := hγ₀.locally_lipschitz e he (s₁ - d) (s₂ - d)
            (by dsimp only [a', d] at has₁ ⊢; linarith) (by linarith)
            (by dsimp only [d] at hs₂a ⊢; linarith)
            (fun u hu => by
              have h1 := hmaps (x := u + d) ⟨by linarith [hu.1], by linarith [hu.2]⟩
              simpa only [γ₀_sh, add_sub_cancel_right] using h1)
          refine ⟨K₀, LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ => ?_⟩
          have hd_eq : dist (u₁ - d) (u₂ - d) = dist u₁ u₂ := by simp [Real.dist_eq]
          rw [← hd_eq]
          exact hK₀.dist_le_mul (u₁ - d) ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩
            (u₂ - d) ⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩
        · have hae_tr : ∀ᵐ s : ℝ ∂volume,
              s + (-d) ∈ Ioo a₀ b₀ → γ₀ (s + (-d)) ∈ e.source →
              let v : Fin 4 → ℝ := fun μ => deriv (fun r => e (γ₀ r) μ) (s + (-d))
              dotProduct v ((dev.gChart e (e (γ₀ (s + (-d))))).mulVec v) ≤ 0 ∧
              dotProduct v ((dev.gChart e (e (γ₀ (s + (-d))))).mulVec
                (dev.timeVec e (e (γ₀ (s + (-d)))))) < 0 :=
            (measurePreserving_add_right volume (-d)).quasiMeasurePreserving.ae
              (hγ₀.ae_future_causal e he)
          filter_upwards [hae_tr] with s hs hs_ioo hs_src
          have hs_in : s + (-d) ∈ Ioo a₀ b₀ :=
            ⟨by dsimp only [a', d] at hs_ioo ⊢; linarith [hs_ioo.1],
             by dsimp only [d] at hs_ioo ⊢; linarith [hs_ioo.2]⟩
          have hdrv : ∀ μ : Fin 4,
              deriv (fun u => e (γ₀_sh u) μ) s = deriv (fun u => e (γ₀ u) μ) (s + (-d)) := by
            intro μ
            have hfn : (fun u => e (γ₀_sh u) μ) = fun u => e (γ₀ (u + (-d))) μ := by
              ext u; simp [γ₀_sh, sub_eq_add_neg]
            rw [hfn]
            exact deriv_comp_add_const (fun u => e (γ₀ u) μ) (-d) s
          have hpt : γ₀_sh s = γ₀ (s + (-d)) := by simp [γ₀_sh, sub_eq_add_neg]
          rw [hpt] at hs_src
          simpa only [hpt, hdrv] using hs hs_in hs_src
      let γ' : ℝ → M := fun s => if s ≤ a then γ₀_sh s else γ s
      have hjoin : γ₀_sh a = γ a := by
        dsimp only [γ₀_sh, d]
        rw [show a - (a - b₀) = b₀ by ring, hγ₀_end]
      have hγ' : IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec a' b γ' :=
        hγ₀_sh.concat hγ hjoin
      have hlen_ab_eq : aux.auxLength a b γ' = aux.auxLength a b γ := by
        dsimp only [AuxExhaustionData4.auxLength]
        refine intervalIntegral.integral_congr_ae ?_
        exact Eventually.of_forall fun s hs_u => by
          rw [uIoc_of_le hab_lt.le] at hs_u
          have hs_gt : a < s := hs_u.1
          have hev_γ : γ' =ᶠ[nhds s] γ := by
            filter_upwards [Ioi_mem_nhds hs_gt] with r hr
            dsimp only [γ']; simp only [not_le_of_gt hr, ↓reduceIte]
          have hgs : γ' s = γ s := hev_γ.self_of_nhds
          have hidx_eq : Classical.choose (aux.hK_cover (γ' s)) =
              Classical.choose (aux.hK_cover (γ s)) := by rw [hgs]
          dsimp only [AuxExhaustionData4.auxSpeed]
          rw [hidx_eq]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          have hev_F : (aux.F_aux j i ∘ γ') =ᶠ[nhds s] (aux.F_aux j i ∘ γ) :=
            hev_γ.fun_comp (aux.F_aux j i)
          rw [hev_F.deriv_eq]
      have hadd := aux.auxLength_add_adjacent ha'_lt_a.le hab_lt.le hγ'
      have hnn_left : 0 ≤ aux.auxLength a' a γ' :=
        (aux.causalSegment_aux_props (hγ'.restrict le_rfl ha'_lt_a.le hab_lt.le)).2.2.2.1
      refine ⟨a', b, γ', lt_trans ha'_lt_a hab_lt, hγ', ?_, ?_, ?_⟩
      · dsimp only [γ']
        simp only [ha'_lt_a.le, ↓reduceIte]
        dsimp only [γ₀_sh, a', d]
        rw [show a₀ + (a - b₀) - (a - b₀) = a₀ by ring, hγ₀_start]
        exact hp₀_sl
      · dsimp only [γ']
        simp only [not_le_of_gt hab_lt, ↓reduceIte]
      · linarith [hadd, hnn_left, hlen_ab_eq]

/-- Backward unit-`auxSpeed` (regularized by `ε > 0`) bi-Lipschitz reparameterization of any
non-degenerate future causal segment `γ : [a, b] → M` (`a < b`) onto `[-L, 0]` where
`L = aux.auxLength a b γ + ε * (b - a) > 0`. -/
lemma AuxExhaustionData4.reparam_backward_unit_auxSpeed {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} (aux : AuxExhaustionData4 dev)
    {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) {γ : ℝ → M}
    (hγ : IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec a b γ) :
    let L : ℝ := aux.auxLength a b γ + ε * (b - a)
    ∃ γ_rep : ℝ → M,
      0 < L ∧
      IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec (-L) 0 γ_rep ∧
      γ_rep (-L) = γ a ∧
      γ_rep 0 = γ b ∧
      (∀ u₁ u₂ : ℝ, -L ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ 0 →
        aux.auxLength u₁ u₂ γ_rep ≤ u₂ - u₁ ∧
        (u₂ - u₁) - ε * (b - a) ≤ aux.auxLength u₁ u₂ γ_rep) := by
  intro L
  obtain ⟨hlip_F, hspd_int, ⟨M_spd, hM_nn, hae_M⟩, hlen_nn, _, _⟩ :=
    aux.causalSegment_aux_props hγ
  have hL_pos : 0 < L := by
    dsimp only [L]
    linarith [hlen_nn, mul_pos hε (sub_pos.mpr hab)]
  let w : ℝ → ℝ := fun s => aux.auxSpeed γ s + ε
  have hw_int : IntervalIntegrable w volume a b :=
    hspd_int.add intervalIntegrable_const
  have hw_sub : ∀ {s₁ s₂ : ℝ}, s₁ ∈ Icc a b → s₂ ∈ Icc a b → IntervalIntegrable w volume s₁ s₂ := by
    intro s₁ s₂ hs₁ hs₂
    refine hw_int.mono_set ?_
    rw [uIcc_of_le hab.le]
    exact uIcc_subset_Icc hs₁ hs₂
  let ψ : ℝ → ℝ := fun s => ∫ r in b..s, w r
  have hψ_b : ψ b = 0 := intervalIntegral.integral_same
  have hψ_a : ψ a = -L := by
    dsimp only [ψ, w, L, AuxExhaustionData4.auxLength]
    rw [intervalIntegral.integral_symm,
      intervalIntegral.integral_add hspd_int intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hψ_diff : ∀ {s₁ s₂ : ℝ}, s₁ ∈ Icc a b → s₂ ∈ Icc a b →
      ψ s₂ - ψ s₁ = ∫ r in s₁..s₂, w r := by
    intro s₁ s₂ hs₁ hs₂
    dsimp only [ψ]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hw_sub ⟨hab.le, le_rfl⟩ hs₁) (hw_sub hs₁ hs₂)
    linarith
  have hψ_bounds : ∀ {s₁ s₂ : ℝ}, s₁ ∈ Icc a b → s₂ ∈ Icc a b → s₁ ≤ s₂ →
      ε * (s₂ - s₁) ≤ ψ s₂ - ψ s₁ ∧ ψ s₂ - ψ s₁ ≤ (M_spd + ε) * (s₂ - s₁) := by
    intro s₁ s₂ hs₁ hs₂ hs₁₂
    rw [hψ_diff hs₁ hs₂]
    constructor
    · have hlow : (∫ _r in s₁..s₂, ε) ≤ ∫ r in s₁..s₂, w r :=
        intervalIntegral.integral_mono_on hs₁₂ intervalIntegrable_const (hw_sub hs₁ hs₂)
          fun r _ => by dsimp only [w]; linarith [aux.auxSpeed_nonneg γ r]
      simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (s₂ - s₁)] using hlow
    · have hhigh : (∫ r in s₁..s₂, w r) ≤ ∫ _r in s₁..s₂, (M_spd + ε) := by
        refine intervalIntegral.integral_mono_ae_restrict hs₁₂ (hw_sub hs₁ hs₂)
          intervalIntegrable_const ?_
        change ∀ᵐ r : ℝ ∂(volume.restrict (Icc s₁ s₂)), w r ≤ M_spd + ε
        rw [ae_restrict_iff' measurableSet_Icc]
        have hne_a : ∀ᵐ r : ℝ ∂volume, r ≠ a := by simp [ae_iff, measure_singleton]
        have hne_b : ∀ᵐ r : ℝ ∂volume, r ≠ b := by simp [ae_iff, measure_singleton]
        filter_upwards [hae_M, hne_a, hne_b] with r hr hra hrb hr_icc
        have hr_ab : r ∈ Ioo a b :=
          ⟨lt_of_le_of_ne (le_trans hs₁.1 hr_icc.1) (Ne.symm hra),
           lt_of_le_of_ne (le_trans hr_icc.2 hs₂.2) hrb⟩
        dsimp only [w]; linarith [hr hr_ab]
      simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (s₂ - s₁)] using hhigh
  have hψ_strictMono : StrictMonoOn ψ (Icc a b) := fun s₁ hs₁ s₂ hs₂ hlt => by
    have h1 := (hψ_bounds hs₁ hs₂ hlt.le).1
    have h2 : 0 < ε * (s₂ - s₁) := mul_pos hε (sub_pos.mpr hlt)
    linarith
  let K_ψ : ℝ≥0 := ⟨M_spd + ε, by positivity⟩
  have hψ_lip : LipschitzOnWith K_ψ ψ (Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ => ?_
    rcases le_total s₁ s₂ with hle | hge
    · obtain ⟨h1, h2⟩ := hψ_bounds hs₁ hs₂ hle
      have hnn : 0 ≤ ψ s₂ - ψ s₁ := le_trans (mul_nonneg hε.le (sub_nonneg.mpr hle)) h1
      rw [Real.dist_eq, Real.dist_eq, show ψ s₁ - ψ s₂ = -(ψ s₂ - ψ s₁) by ring, abs_neg,
        abs_of_nonneg hnn, show s₁ - s₂ = -(s₂ - s₁) by ring, abs_neg,
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact h2
    · obtain ⟨h1, h2⟩ := hψ_bounds hs₂ hs₁ hge
      have hnn : 0 ≤ ψ s₁ - ψ s₂ := le_trans (mul_nonneg hε.le (sub_nonneg.mpr hge)) h1
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hge)]
      exact h2
  have hψ_bij : BijOn ψ (Icc a b) (Icc (-L) 0) := by
    refine ⟨fun s hs => ?_, hψ_strictMono.injOn, ?_⟩
    · refine ⟨?_, ?_⟩
      · rw [← hψ_a]
        exact hψ_strictMono.monotoneOn ⟨le_rfl, hab.le⟩ hs hs.1
      · rw [← hψ_b]
        exact hψ_strictMono.monotoneOn hs ⟨hab.le, le_rfl⟩ hs.2
    · intro u hu
      have hu' : u ∈ Icc (ψ a) (ψ b) := by rwa [hψ_a, hψ_b]
      exact intermediate_value_Icc hab.le hψ_lip.continuousOn hu'
  let τ : ℝ → ℝ := Function.invFunOn ψ (Icc a b)
  have hτ_inv : InvOn τ ψ (Icc a b) (Icc (-L) 0) := hψ_bij.invOn_invFunOn
  have hτ_maps : MapsTo τ (Icc (-L) 0) (Icc a b) := hψ_bij.surjOn.mapsTo_invFunOn
  have hτ_left : ∀ s ∈ Icc a b, τ (ψ s) = s := fun s hs => hτ_inv.1 hs
  have hτ_right : ∀ u ∈ Icc (-L) 0, ψ (τ u) = u := fun u hu => hτ_inv.2 hu
  have hτ_start : τ (-L) = a := by rw [← hψ_a]; exact hτ_left a ⟨le_rfl, hab.le⟩
  have hτ_end : τ 0 = b := by rw [← hψ_b]; exact hτ_left b ⟨hab.le, le_rfl⟩
  have hτ_strictMono : StrictMonoOn τ (Icc (-L) 0) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    by_contra hnot
    have hge : τ u₂ ≤ τ u₁ := not_lt.mp hnot
    have hψ_ge : ψ (τ u₂) ≤ ψ (τ u₁) :=
      hψ_strictMono.monotoneOn (hτ_maps hu₂) (hτ_maps hu₁) hge
    rw [hτ_right u₁ hu₁, hτ_right u₂ hu₂] at hψ_ge
    linarith
  have hτ_ioo : ∀ u ∈ Ioo (-L) 0, τ u ∈ Ioo a b := fun u hu => by
    have hu_icc : u ∈ Icc (-L) 0 := Ioo_subset_Icc_self hu
    refine ⟨?_, ?_⟩
    · rw [← hτ_start]; exact hτ_strictMono ⟨le_rfl, (neg_lt_zero.mpr hL_pos).le⟩ hu_icc hu.1
    · rw [← hτ_end]; exact hτ_strictMono hu_icc ⟨(neg_lt_zero.mpr hL_pos).le, le_rfl⟩ hu.2
  let K_τ : ℝ≥0 := ⟨ε⁻¹, by positivity⟩
  have hτ_lip : LipschitzOnWith K_τ τ (Icc (-L) 0) := by
    refine LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ => ?_
    rcases le_total u₁ u₂ with hle | hge
    · have hτ_le : τ u₁ ≤ τ u₂ := hτ_strictMono.monotoneOn hu₁ hu₂ hle
      have hlow := (hψ_bounds (hτ_maps hu₁) (hτ_maps hu₂) hτ_le).1
      rw [hτ_right u₁ hu₁, hτ_right u₂ hu₂] at hlow
      rw [Real.dist_eq, Real.dist_eq,
        show τ u₁ - τ u₂ = -(τ u₂ - τ u₁) by ring, abs_neg, abs_of_nonneg (sub_nonneg.mpr hτ_le),
        show u₁ - u₂ = -(u₂ - u₁) by ring, abs_neg, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact (le_inv_mul_iff₀ hε).mpr hlow
    · have hτ_ge : τ u₂ ≤ τ u₁ := hτ_strictMono.monotoneOn hu₂ hu₁ hge
      have hlow := (hψ_bounds (hτ_maps hu₂) (hτ_maps hu₁) hτ_ge).1
      rw [hτ_right u₁ hu₁, hτ_right u₂ hu₂] at hlow
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ_ge),
        abs_of_nonneg (sub_nonneg.mpr hge)]
      exact (le_inv_mul_iff₀ hε).mpr hlow
  -- Pullback of a.e. predicates on `Ioo a b` along `τ` to `Ioo (-L) 0`.
  have hae_pull : ∀ {P : ℝ → Prop},
      (∀ᵐ s : ℝ ∂volume, s ∈ Ioo a b → P s) →
      (∀ᵐ u : ℝ ∂volume, u ∈ Ioo (-L) 0 → P (τ u)) := by
    intro P hP
    let E : Set ℝ := {s : ℝ | s ∈ Ioo a b ∧ ¬ P s}
    have hE_sub_null : E ⊆ {s : ℝ | ¬ (s ∈ Ioo a b → P s)} := by
      intro s ⟨hs1, hs2⟩ h; exact hs2 (h hs1)
    have hE_zero : volume E = 0 := measure_mono_null hE_sub_null (ae_iff.mp hP)
    have hE_ab : E ⊆ Icc a b := fun s hs => Ioo_subset_Icc_self hs.1
    have hψE_zero : volume (ψ '' E) = 0 :=
      lipschitzOnWith_volume_image_zero hψ_lip hE_ab hE_zero
    have hbad_sub : {u : ℝ | ¬ (u ∈ Ioo (-L) 0 → P (τ u))} ⊆ ψ '' E := by
      intro u hu
      have hu_in : u ∈ Ioo (-L) 0 := by by_contra h; exact hu fun h' => (h h').elim
      have hnotP : ¬ P (τ u) := fun hp => hu fun _ => hp
      exact ⟨τ u, ⟨hτ_ioo u hu_in, hnotP⟩, hτ_right u (Ioo_subset_Icc_self hu_in)⟩
    exact ae_iff.mpr (measure_mono_null hbad_sub hψE_zero)
  -- Derivative identity `w (τ u) * deriv τ u = 1` and `0 < deriv τ u` a.e. on `Ioo (-L) 0`.
  have hae_ψ_deriv : ∀ᵐ s : ℝ ∂volume, s ∈ Ioo a b → HasDerivAt ψ (w s) s := by
    filter_upwards [hw_int.ae_hasDerivAt_integral] with s hs hs_ioo
    have hu_ab : uIcc a b = Icc a b := uIcc_of_le hab.le
    exact hs (hu_ab ▸ Ioo_subset_Icc_self hs_ioo) b (hu_ab ▸ ⟨hab.le, le_rfl⟩)
  have hτ_ac : AbsolutelyContinuousOnInterval τ (-L) 0 :=
    (show LipschitzOnWith K_τ τ (uIcc (-L) 0) by
      rw [uIcc_of_le (neg_lt_zero.mpr hL_pos).le]; exact hτ_lip).absolutelyContinuousOnInterval
  have hae_τ_deriv : ∀ᵐ u : ℝ ∂volume, u ∈ Ioo (-L) 0 →
      DifferentiableAt ℝ τ u ∧ w (τ u) * deriv τ u = 1 ∧ 0 < deriv τ u := by
    filter_upwards [hτ_ac.ae_differentiableAt, hae_pull hae_ψ_deriv] with u hτ_d hψ_d hu_ioo
    have hd_τ : DifferentiableAt ℝ τ u :=
      hτ_d ((uIcc_of_le (neg_lt_zero.mpr hL_pos).le) ▸ Ioo_subset_Icc_self hu_ioo)
    have hd_ψ : HasDerivAt ψ (w (τ u)) (τ u) := hψ_d hu_ioo
    have hd_comp : HasDerivAt (ψ ∘ τ) (w (τ u) * deriv τ u) u :=
      hd_ψ.comp u hd_τ.hasDerivAt
    have hev_id : (ψ ∘ τ) =ᶠ[nhds u] id := by
      filter_upwards [Ioo_mem_nhds hu_ioo.1 hu_ioo.2] with r hr
      exact hτ_right r (Ioo_subset_Icc_self hr)
    have hd_id : HasDerivAt (ψ ∘ τ) 1 u := (hasDerivAt_id u).congr_of_eventuallyEq hev_id
    have hmul1 : w (τ u) * deriv τ u = 1 := hd_comp.unique hd_id
    have hw_pos : 0 < w (τ u) := by
      dsimp only [w]; linarith [aux.auxSpeed_nonneg γ (τ u), hε]
    have hpos_d : 0 < deriv τ u := by
      by_contra hnot
      have hle : deriv τ u ≤ 0 := not_lt.mp hnot
      have hprod_le : w (τ u) * deriv τ u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw_pos.le hle
      linarith
    exact ⟨hd_τ, hmul1, hpos_d⟩
  let γ_rep : ℝ → M := γ ∘ τ
  -- 1. Prove `IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec (-L) 0 γ_rep`.
  have hγ_rep : IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec (-L) 0 γ_rep := by
    refine {
      le_ab := (neg_lt_zero.mpr hL_pos).le
      continuousOn := hγ.continuousOn.comp hτ_lip.continuousOn hτ_maps
      locally_lipschitz := fun e he u₁ u₂ hLu₁ hu₁₂ hu₂0 hmaps_u => ?_
      ae_future_causal := fun e he => ?_
    }
    · have hu₁_icc : u₁ ∈ Icc (-L) 0 := ⟨hLu₁, le_trans hu₁₂ hu₂0⟩
      have hu₂_icc : u₂ ∈ Icc (-L) 0 := ⟨le_trans hLu₁ hu₁₂, hu₂0⟩
      have hτ₁₂ : τ u₁ ≤ τ u₂ := hτ_strictMono.monotoneOn hu₁_icc hu₂_icc hu₁₂
      have hmaps_s : MapsTo γ (Icc (τ u₁) (τ u₂)) e.source := by
        intro s hs
        have hs_ab : s ∈ Icc a b :=
          ⟨le_trans (hτ_maps hu₁_icc).1 hs.1, le_trans hs.2 (hτ_maps hu₂_icc).2⟩
        have hψs_u : ψ s ∈ Icc u₁ u₂ := by
          refine ⟨?_, ?_⟩
          · rw [← hτ_right u₁ hu₁_icc]
            exact hψ_strictMono.monotoneOn (hτ_maps hu₁_icc) hs_ab hs.1
          · rw [← hτ_right u₂ hu₂_icc]
            exact hψ_strictMono.monotoneOn hs_ab (hτ_maps hu₂_icc) hs.2
        have h1 := hmaps_u hψs_u
        dsimp only [γ_rep, Function.comp_apply] at h1
        rwa [hτ_left s hs_ab] at h1
      obtain ⟨K_e, hK_e⟩ := hγ.locally_lipschitz e he (τ u₁) (τ u₂)
        (hτ_maps hu₁_icc).1 hτ₁₂ (hτ_maps hu₂_icc).2 hmaps_s
      refine ⟨K_e * K_τ, ?_⟩
      exact hK_e.comp (hτ_lip.mono (Icc_subset_Icc hLu₁ hu₂0)) fun u hu =>
        ⟨hτ_strictMono.monotoneOn hu₁_icc ⟨le_trans hLu₁ hu.1, le_trans hu.2 hu₂0⟩ hu.1,
         hτ_strictMono.monotoneOn ⟨le_trans hLu₁ hu.1, le_trans hu.2 hu₂0⟩ hu₂_icc hu.2⟩
    · -- Countable rational-interval union in `Ioo a b ∩ γ ⁻¹' e.source` gives a.e. differentiability
      -- of `e (γ ·) μ` on `{s ∈ Ioo a b | γ s ∈ e.source}`.
      have hae_rat : ∀ p : ℚ × ℚ, ∀ᵐ s : ℝ ∂volume,
          a ≤ (p.1 : ℝ) → (p.1 : ℝ) ≤ (p.2 : ℝ) → (p.2 : ℝ) ≤ b →
          MapsTo γ (Icc (p.1 : ℝ) (p.2 : ℝ)) e.source →
          s ∈ Ioo (p.1 : ℝ) (p.2 : ℝ) →
          ∀ μ : Fin 4, DifferentiableAt ℝ (fun r => e (γ r) μ) s := by
        intro p
        by_cases hcond : a ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ b ∧
            MapsTo γ (Icc (p.1 : ℝ) (p.2 : ℝ)) e.source
        · rcases hcond with ⟨ha1, h12, h2b, hm_p⟩
          obtain ⟨K_p, hK_p⟩ := hγ.locally_lipschitz e he p.1 p.2 ha1 h12 h2b hm_p
          obtain ⟨hae_p, _⟩ := lipschitzOnWith_spacetimePt4_ftc h12 hK_p
          filter_upwards [hae_p] with s hs _ _ _ _ hs_p μ using ((hs hs_p).2 μ).1
        · exact Eventually.of_forall fun _ ha1 h12 h2b hm_p =>
            (hcond ⟨ha1, h12, h2b, hm_p⟩).elim
      have hae_diff_e : ∀ᵐ s : ℝ ∂volume, s ∈ Ioo a b → γ s ∈ e.source →
          ∀ μ : Fin 4, DifferentiableAt ℝ (fun r => e (γ r) μ) s := by
        filter_upwards [ae_all_iff.mpr hae_rat] with s hs_all hs_ioo hs_src μ
        have hopen_sub : IsOpen (Ioo a b ∩ γ ⁻¹' e.source) := by
          rw [Metric.isOpen_iff]
          intro r ⟨hr_ioo, hr_src⟩
          have hnhds : Icc a b ∩ γ ⁻¹' e.source ∈ nhdsWithin r (Icc a b) :=
            inter_mem self_mem_nhdsWithin
              ((hγ.continuousOn r (Ioo_subset_Icc_self hr_ioo)).eventually
                (e.open_source.mem_nhds hr_src))
          rw [Metric.mem_nhdsWithin_iff] at hnhds
          obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := hnhds
          let δ₂ : ℝ := min δ₁ (min (r - a) (b - r))
          have hδ₂_pos : 0 < δ₂ :=
            lt_min hδ₁_pos (lt_min (sub_pos.mpr hr_ioo.1) (sub_pos.mpr hr_ioo.2))
          refine ⟨δ₂, hδ₂_pos, fun y hy => ?_⟩
          have hy_b : dist y r < δ₂ := Metric.mem_ball.mp hy
          have hd1 : δ₂ ≤ δ₁ := min_le_left _ _
          have hd2 : δ₂ ≤ r - a := le_trans (min_le_right _ _) (min_le_left _ _)
          have hd3 : δ₂ ≤ b - r := le_trans (min_le_right _ _) (min_le_right _ _)
          rw [Real.dist_eq, abs_lt] at hy_b
          have hy_ioo : y ∈ Ioo a b := ⟨by linarith, by linarith⟩
          have hy_src : y ∈ γ ⁻¹' e.source :=
            (hδ₁_sub ⟨Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith),
              Ioo_subset_Icc_self hy_ioo⟩).2
          exact ⟨hy_ioo, hy_src⟩
        obtain ⟨δ_s, hδs_pos, hδs_sub⟩ :=
          Metric.isOpen_iff.mp hopen_sub s ⟨hs_ioo, hs_src⟩
        obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn (sub_lt_self s (half_pos hδs_pos))
        obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn (lt_add_of_pos_right s (half_pos hδs_pos))
        have hsub_q : Icc (q₁ : ℝ) (q₂ : ℝ) ⊆ Ioo a b ∩ γ ⁻¹' e.source := by
          intro r hr
          apply hδs_sub
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hr.1, hq₁_gt, hδs_pos], by linarith [hr.2, hq₂_lt, hδs_pos]⟩
        have hq₁_in := (hsub_q ⟨le_rfl, (lt_trans hq₁_lt hq₂_gt).le⟩).1
        have hq₂_in := (hsub_q ⟨(lt_trans hq₁_lt hq₂_gt).le, le_rfl⟩).1
        exact hs_all (q₁, q₂) hq₁_in.1.le (lt_trans hq₁_lt hq₂_gt).le hq₂_in.2.le
          (fun r hr => (hsub_q hr).2) ⟨hq₁_lt, hq₂_gt⟩ μ
      filter_upwards [hae_τ_deriv, hae_pull (hγ.ae_future_causal e he),
        hae_pull hae_diff_e] with u hτ_u hcas_τ hdiff_τ hu_ioo hu_src
      obtain ⟨hd_τ, _, hpos_τ⟩ := hτ_u hu_ioo
      obtain ⟨hg_s, htp_s⟩ := hcas_τ hu_ioo hu_src
      have hdrv_u : ∀ μ : Fin 4,
          deriv (fun r => e (γ_rep r) μ) u =
            deriv τ u * deriv (fun r => e (γ r) μ) (τ u) := by
        intro μ
        have hhd : HasDerivAt ((fun r => e (γ r) μ) ∘ τ)
            (deriv (fun r => e (γ r) μ) (τ u) * deriv τ u) u :=
          (hdiff_τ hu_ioo hu_src μ).hasDerivAt.comp u hd_τ.hasDerivAt
        change deriv ((fun r => e (γ r) μ) ∘ τ) u = _
        rw [hhd.deriv, mul_comm]
      have hvec_eq : (fun μ : Fin 4 => deriv (fun r => e (γ_rep r) μ) u) =
          deriv τ u • (fun μ : Fin 4 => deriv (fun r => e (γ r) μ) (τ u)) := by
        ext μ; simp [hdrv_u μ]
      dsimp only
      rw [hvec_eq, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      exact ⟨mul_nonpos_of_nonneg_of_nonpos hpos_τ.le
        (mul_nonpos_of_nonneg_of_nonpos hpos_τ.le hg_s),
        mul_neg_of_pos_of_neg hpos_τ htp_s⟩
  -- 2. Establish `aux.auxSpeed γ_rep u = 1 - ε * deriv τ u` a.e. on `Ioo (-L) 0`, then integrate!
  have hae_F_diff_all : ∀ᵐ s : ℝ ∂volume, s ∈ Ioo a b →
      ∀ (j : ℕ) (i : Fin (aux.numBalls j)),
        DifferentiableAt ℝ (aux.F_aux j i ∘ γ) s := by
    have hae_ji : ∀ (j : ℕ) (i : Fin (aux.numBalls j)), ∀ᵐ s : ℝ ∂volume,
        s ∈ Ioo a b → DifferentiableAt ℝ (aux.F_aux j i ∘ γ) s := by
      intro j i
      obtain ⟨K_ji, hK_ji⟩ := hlip_F j i
      have hpt4 : ∀ k : Fin 5,
          LipschitzOnWith K_ji (fun r => (aux.F_aux j i (γ r) k) • basisE4 0) (Icc a b) :=
        fun k => by
          refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ => ?_
          rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
          have hb1 : ‖basisE4 0‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [basisE4]
          rw [hb1, mul_one]
          have h1 := PiLp.norm_apply_le (aux.F_aux j i (γ s₁) - aux.F_aux j i (γ s₂)) k
          rw [PiLp.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at h1
          exact le_trans h1 (hK_ji.dist_le_mul s₁ hs₁ s₂ hs₂)
      have hae_k : ∀ k : Fin 5, ∀ᵐ s : ℝ ∂volume, s ∈ Ioo a b →
          DifferentiableAt ℝ (fun r => aux.F_aux j i (γ r) k) s := by
        intro k
        obtain ⟨hae1, _⟩ := lipschitzOnWith_spacetimePt4_ftc hab.le (hpt4 k)
        have heq0 : (fun r => ((aux.F_aux j i (γ r) k) • basisE4 0) 0) =
            fun r => aux.F_aux j i (γ r) k := by ext r; simp [basisE4]
        filter_upwards [hae1] with s hs hs_ioo
        simpa only [heq0] using ((hs hs_ioo).2 0).1
      filter_upwards [ae_all_iff.mpr hae_k] with s hs hs_ioo
      let e5 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)
      exact e5.symm.differentiableAt.comp s (differentiableAt_pi.mpr fun k => hs k hs_ioo)
    have hae_j : ∀ j : ℕ, ∀ᵐ s : ℝ ∂volume, ∀ i : Fin (aux.numBalls j),
        s ∈ Ioo a b → DifferentiableAt ℝ (aux.F_aux j i ∘ γ) s :=
      fun j => ae_all_iff.mpr (hae_ji j)
    filter_upwards [ae_all_iff.mpr hae_j] with s hs hs_ioo j i using hs j i hs_ioo
  have hae_spd_rep : ∀ᵐ u : ℝ ∂volume, u ∈ Ioo (-L) 0 →
      aux.auxSpeed γ_rep u = 1 - ε * deriv τ u := by
    filter_upwards [hae_τ_deriv, hae_pull hae_F_diff_all] with
      u hτ_u hF_d hu_ioo
    obtain ⟨hd_τ, hmul1, hpos_τ⟩ := hτ_u hu_ioo
    change (∑ j ∈ Finset.range (Classical.choose (aux.hK_cover (γ (τ u))) + 2),
      ∑ i : Fin (aux.numBalls j),
        ‖deriv (fun r => aux.F_aux j i (γ (τ r))) u‖) = 1 - ε * deriv τ u
    have hsum_pull :
        (∑ j ∈ Finset.range (Classical.choose (aux.hK_cover (γ (τ u))) + 2),
          ∑ i : Fin (aux.numBalls j),
            ‖deriv (fun r => aux.F_aux j i (γ (τ r))) u‖) =
        deriv τ u * aux.auxSpeed γ (τ u) := by
      dsimp only [AuxExhaustionData4.auxSpeed]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hhd : HasDerivAt ((aux.F_aux j i ∘ γ) ∘ τ)
          (deriv τ u • deriv (aux.F_aux j i ∘ γ) (τ u)) u :=
        (hF_d hu_ioo j i).hasDerivAt.scomp u hd_τ.hasDerivAt
      change ‖deriv ((aux.F_aux j i ∘ γ) ∘ τ) u‖ = _
      rw [hhd.deriv, norm_smul, Real.norm_eq_abs, abs_of_pos hpos_τ]
    rw [hsum_pull]
    dsimp only [w] at hmul1
    linarith [hmul1]
  refine ⟨γ_rep, hL_pos, hγ_rep, by simp [γ_rep, hτ_start], by simp [γ_rep, hτ_end], ?_⟩
  intro u₁ u₂ hLu₁ hu₁₂ hu₂0
  have hτ_ac_sub : AbsolutelyContinuousOnInterval τ u₁ u₂ :=
    hτ_ac.mono (by
      rw [uIcc_of_le hu₁₂, uIcc_of_le (neg_lt_zero.mpr hL_pos).le]
      exact Icc_subset_Icc hLu₁ hu₂0)
  have hlen_val : aux.auxLength u₁ u₂ γ_rep = (u₂ - u₁) - ε * (τ u₂ - τ u₁) := by
    dsimp only [AuxExhaustionData4.auxLength]
    have hcongr : (∫ u in u₁..u₂, aux.auxSpeed γ_rep u) =
        ∫ u in u₁..u₂, (1 - ε * deriv τ u) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne1 : ∀ᵐ u : ℝ ∂volume, u ≠ -L := by simp [ae_iff, measure_singleton]
      have hne2 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by simp [ae_iff, measure_singleton]
      filter_upwards [hae_spd_rep, hne1, hne2] with u hu h1 h2 hu_u
      rw [uIoc_of_le hu₁₂] at hu_u
      have hu_ioo : u ∈ Ioo (-L) 0 :=
        ⟨lt_of_le_of_ne (le_trans hLu₁ hu_u.1.le) (Ne.symm h1),
         lt_of_le_of_ne (le_trans hu_u.2 hu₂0) h2⟩
      exact hu hu_ioo
    rw [hcongr,
      intervalIntegral.integral_sub intervalIntegrable_const
        (hτ_ac_sub.intervalIntegrable_deriv.const_mul ε),
      intervalIntegral.integral_const, smul_eq_mul, mul_one,
      intervalIntegral.integral_const_mul, hτ_ac_sub.integral_deriv_eq_sub]
  have hu₁_icc : u₁ ∈ Icc (-L) 0 := ⟨hLu₁, le_trans hu₁₂ hu₂0⟩
  have hu₂_icc : u₂ ∈ Icc (-L) 0 := ⟨le_trans hLu₁ hu₁₂, hu₂0⟩
  have hτ_le : τ u₁ ≤ τ u₂ := hτ_strictMono.monotoneOn hu₁_icc hu₂_icc hu₁₂
  have hτ_diff_le : τ u₂ - τ u₁ ≤ b - a := by
    linarith [(hτ_maps hu₁_icc).1, (hτ_maps hu₂_icc).2]
  rw [hlen_val]
  exact ⟨by nlinarith [hε, sub_nonneg.mpr hτ_le], by nlinarith [hε, hτ_diff_le]⟩

/-- Any map `f : ι → M` along a non-trivial filter `l` that eventually takes values in a compact
set `K ⊆ M` and has convergent auxiliary features `aux.F_aux j i ∘ f` for all `(j, i)` converges in
`M` to a unique point `p_lim ∈ K`. -/
lemma AuxExhaustionData4.tendsto_of_compact_and_tendsto_F_aux {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} (aux : AuxExhaustionData4 dev)
    {ι : Type*} {l : Filter ι} [NeBot l] {K : Set M} (hK : IsCompact K)
    {f : ι → M} (hmem : ∀ᶠ x in l, f x ∈ K)
    (hF : ∀ (j : ℕ) (i : Fin (aux.numBalls j)),
      ∃ v : EuclideanSpace ℝ (Fin 5), Tendsto (aux.F_aux j i ∘ f) l (nhds v)) :
    ∃ p_lim ∈ K, Tendsto f l (nhds p_lim) := by
  choose v_lim hv_lim using hF
  obtain ⟨p_lim, hp_K, hcl_lim⟩ :=
    hK.exists_mapClusterPt (Filter.le_principal_iff.mpr hmem)
  have hval_of_cl : ∀ {p : M}, MapClusterPt p l f →
      ∀ (j : ℕ) (i : Fin (aux.numBalls j)), aux.F_aux j i p = v_lim j i := by
    intro p hcl j i
    have : NeBot (nhds p ⊓ Filter.map f l) := hcl
    have ht1 : Tendsto (aux.F_aux j i) (nhds p ⊓ Filter.map f l) (nhds (aux.F_aux j i p)) :=
      ((aux.hF_cont j i).continuousAt.tendsto).mono_left inf_le_left
    have ht2 : Tendsto (aux.F_aux j i) (nhds p ⊓ Filter.map f l) (nhds (v_lim j i)) :=
      (Filter.tendsto_map'_iff.mpr (hv_lim j i)).mono_left inf_le_right
    exact tendsto_nhds_unique ht1 ht2
  refine ⟨p_lim, hp_K, hK.tendsto_nhds_of_unique_mapClusterPt hmem fun p _ hcl => ?_⟩
  exact aux.F_aux_separates_points fun j i =>
    (hval_of_cl hcl j i).trans (hval_of_cl hcl_lim j i).symm

/-- **Uniform Auxiliary Arc-Length Bound and Compact Causal Hull From `J⁺(Σ)` to `q'`**:
For every point `q' ∈ M` of a second-countable Hausdorff globally hyperbolic vacuum development
`(M, dev)`, there exist a finite bound `B_len > 0` and a compact set `K_amb ⊆ M` containing `q'`
such that every future causal segment `γ : [a, b] → M` starting in
`inCausalFutureOfSet4 dev dev.cauchySlice` and ending at `γ b = q'` satisfies
`aux.auxLength a b γ ≤ B_len` and `γ '' Icc a b ⊆ K_amb`. -/
theorem AuxExhaustionData4.exists_uniform_auxLength_and_compact_hull_from_slice
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    {dev : VacuumDevelopment4 M} (aux : AuxExhaustionData4 dev) (q' : M) :
    ∃ (B_len : ℝ) (K_amb : Set M),
      0 < B_len ∧
      IsCompact K_amb ∧
      q' ∈ K_amb ∧
      ∀ {a b : ℝ} {γ : ℝ → M},
        IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec a b γ →
        inCausalFutureOfSet4 dev dev.cauchySlice (γ a) →
        γ b = q' →
        aux.auxLength a b γ ≤ B_len ∧ ∀ s ∈ Icc a b, γ s ∈ K_amb := by
  -- Step 1: Prove uniform `auxLength` boundedness for segments starting directly on `dev.cauchySlice`.
  have hbdd_slice : ∃ B₀ : ℝ, 0 < B₀ ∧
      ∀ {a b : ℝ} {γ : ℝ → M},
        a < b →
        IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec a b γ →
        γ a ∈ dev.cauchySlice →
        γ b = q' →
        aux.auxLength a b γ ≤ B₀ := by
    by_contra hnot
    have hex_seq : ∀ n : ℕ, ∃ (a_n b_n : ℝ) (γ_n : ℝ → M),
        a_n < b_n ∧
        IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec a_n b_n γ_n ∧
        γ_n a_n ∈ dev.cauchySlice ∧
        γ_n b_n = q' ∧
        (n : ℝ) + 1 < aux.auxLength a_n b_n γ_n := by
      intro n
      by_contra hno
      apply hnot
      refine ⟨(n : ℝ) + 1, by positivity, fun {a b γ} hab hγ ha hb => ?_⟩
      by_contra hgt
      exact hno ⟨a, b, γ, hab, hγ, ha, hb, not_le.mp hgt⟩
    choose a_seq b_seq γ_seq hab_seq hγ_seq hsl_seq hend_seq hlen_gt using hex_seq
    -- Reparameterize each `γ_seq n` backwards onto `[-L_n, 0]` with `ε_n = 1 / ((n + 1) * (b_n - a_n))`.
    let ε_seq : ℕ → ℝ := fun n => 1 / (((n : ℝ) + 1) * (b_seq n - a_seq n))
    have hε_pos : ∀ n, 0 < ε_seq n := fun n =>
      div_pos zero_lt_one (mul_pos (by positivity) (sub_pos.mpr (hab_seq n)))
    have hε_mul : ∀ n, ε_seq n * (b_seq n - a_seq n) = 1 / ((n : ℝ) + 1) := fun n => by
      dsimp only [ε_seq]
      have hne1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hne2 : b_seq n - a_seq n ≠ 0 := (sub_pos.mpr (hab_seq n)).ne'
      field_simp [hne1, hne2]
    let L_seq : ℕ → ℝ := fun n =>
      aux.auxLength (a_seq n) (b_seq n) (γ_seq n) + ε_seq n * (b_seq n - a_seq n)
    have hL_gt : ∀ n : ℕ, (n : ℝ) + 1 < L_seq n := fun n => by
      dsimp only [L_seq]
      have h1 : 0 < ε_seq n * (b_seq n - a_seq n) :=
        mul_pos (hε_pos n) (sub_pos.mpr (hab_seq n))
      linarith [hlen_gt n, h1]
    have hrep_all := fun n : ℕ =>
      aux.reparam_backward_unit_auxSpeed (hab_seq n) (hε_pos n) (hγ_seq n)
    choose γ_rep hL_pos hγ_rep hrep_start hrep_end hrep_len using hrep_all
    -- Extend `γ_rep n` outside `[-L_seq n, 0]` by clamping to `[-L_seq n, 0]`.
    let γ_hat : ℕ → ℝ → M := fun n u =>
      γ_rep n (max (-L_seq n) (min u 0))
    have hhat_eq : ∀ {n : ℕ} {u : ℝ}, -L_seq n ≤ u → u ≤ 0 → γ_hat n u = γ_rep n u := by
      intro n u h1 h2
      dsimp only [γ_hat]
      rw [min_eq_left h2, max_eq_right h1]
    have hhat_zero : ∀ n : ℕ, γ_hat n 0 = q' := fun n => by
      rw [hhat_eq (neg_lt_zero.mpr (hL_pos n)).le le_rfl, hrep_end n, hend_seq n]
    -- Sublevel containment on `[-M, 0]` for `n ≥ M`.
    let K_sub : ℕ → Set M := fun m =>
      {p : M | aux.Ψ_exh p ≤ aux.Ψ_exh q' + ((m : ℝ) + 1)}
    have hK_sub_cpt : ∀ m : ℕ, IsCompact (K_sub m) :=
      fun m => aux.isCompact_sublevel_Ψ_exh _
    have hhat_in_K : ∀ {m n : ℕ} {u : ℝ}, m ≤ n → -((m : ℝ) + 1) ≤ u → u ≤ 0 →
        γ_hat n u ∈ K_sub m := by
      intro m n u hmn hu_low hu0
      have hLu : -L_seq n ≤ u := by
        have hm_le : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
        linarith [hL_gt n, hm_le, hu_low]
      rw [hhat_eq hLu hu0]
      have hseg_sub := (hγ_rep n).restrict hLu hu0 le_rfl
      have hΨ_le := (aux.causalSegment_aux_props hseg_sub).2.2.2.2.2
      have hlen_le := (hrep_len n u 0 hLu hu0 le_rfl).1
      rw [hrep_end n, hend_seq n] at hΨ_le
      have habs := neg_le_of_abs_le hΨ_le
      dsimp only [K_sub, mem_ofPred_eq]
      linarith [habs, hlen_le, hu_low]
    -- Step 2: Cantor diagonal extraction over an enumeration `r_enum : ℕ → ℝ` of `ℚ ∩ (-∞, 0]`.
    obtain ⟨q_enum, hq_enum_range⟩ :=
      (Set.countable_univ : (univ : Set ℚ).Countable).exists_eq_range ⟨(0 : ℚ), mem_univ _⟩
    let r_enum : ℕ → ℝ := fun k => - |(q_enum k : ℝ)|
    have hr_enum_nonpos : ∀ k : ℕ, r_enum k ≤ 0 :=
      fun k => neg_nonpos.mpr (abs_nonneg _)
    let m_rat : ℕ → ℕ := fun k => Classical.choose (exists_nat_gt (- r_enum k))
    have hm_rat_gt : ∀ k : ℕ, - r_enum k < (m_rat k : ℝ) :=
      fun k => Classical.choose_spec (exists_nat_gt (- r_enum k))
    -- Given any `φ : ℕ → ℕ` with `StrictMono φ`, extract `step : ℕ → ℕ` (`StrictMono step`) so
    -- `γ_hat (φ (step l)) (r_enum k)` converges in `M`.
    have hex_subseq : ∀ (k : ℕ) (φ : ℕ → ℕ), StrictMono φ →
        ∃ (step : ℕ → ℕ) (y : M),
          StrictMono step ∧
          Tendsto (fun l => γ_hat (φ (step l)) (r_enum k)) atTop (nhds y) := by
      intro k φ hφ
      let m := m_rat k
      let seq_clamped : ℕ → M := fun l =>
        if m ≤ φ l then γ_hat (φ l) (r_enum k) else q'
      have hseq_in : ∀ l : ℕ, seq_clamped l ∈ K_sub m := by
        intro l
        dsimp only [seq_clamped]
        split_ifs with hle
        · refine hhat_in_K hle ?_ (hr_enum_nonpos k)
          linarith [hm_rat_gt k]
        · dsimp only [K_sub, mem_ofPred_eq]
          have hpos : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
          linarith
      obtain ⟨y, _, step, hstep_mono, hstep_tend⟩ :=
        (hK_sub_cpt m).tendsto_subseq hseq_in
      refine ⟨step, y, hstep_mono, hstep_tend.congr' ?_⟩
      filter_upwards [Filter.eventually_ge_atTop m] with l hl
      have hle : m ≤ φ (step l) := le_trans hl (le_trans (hstep_mono.id_le l) (hφ.id_le (step l)))
      dsimp only [Function.comp_apply, seq_clamped]
      simp only [hle, ↓reduceIte]
    -- Build tower `φ_tower : ℕ → {f : ℕ → ℕ // StrictMono f}` by `Nat.rec`.
    let next_tower : ℕ → {f : ℕ → ℕ // StrictMono f} → {f : ℕ → ℕ // StrictMono f} :=
      fun k ⟨f, hf⟩ =>
        let step := Classical.choose (hex_subseq k f hf)
        have hstep : StrictMono step := (Classical.choose_spec (hex_subseq k f hf)).choose_spec.1
        ⟨f ∘ step, hf.comp hstep⟩
    let φ_tower : ℕ → {f : ℕ → ℕ // StrictMono f} :=
      Nat.rec ⟨id, strictMono_id⟩ next_tower
    have hφ_comp_tail : ∀ (k d : ℕ), ∃ tail : ℕ → ℕ,
        StrictMono tail ∧ (φ_tower (k + d)).1 = (φ_tower k).1 ∘ tail := by
      intro k d
      induction d with
      | zero => exact ⟨id, strictMono_id, rfl⟩
      | succ d ih =>
          rcases ih with ⟨tail, htail_mono, htail_eq⟩
          let step := Classical.choose
            (hex_subseq (k + d) (φ_tower (k + d)).1 (φ_tower (k + d)).2)
          have hstep : StrictMono step :=
            (Classical.choose_spec
              (hex_subseq (k + d) (φ_tower (k + d)).1 (φ_tower (k + d)).2)).choose_spec.1
          refine ⟨tail ∘ step, htail_mono.comp hstep, ?_⟩
          change (φ_tower (k + d)).1 ∘ step = ((φ_tower k).1 ∘ tail) ∘ step
          rw [htail_eq]
    let Δ : ℕ → ℕ := fun r => (φ_tower r).1 r
    have hΔ_mono : StrictMono Δ := by
      intro r₁ r₂ hr
      obtain ⟨tail, htail_mono, htail_eq⟩ := hφ_comp_tail r₁ (r₂ - r₁)
      have hr_eq : r₁ + (r₂ - r₁) = r₂ := Nat.add_sub_of_le hr.le
      dsimp only [Δ]
      rw [← hr_eq, htail_eq, Function.comp_apply, hr_eq]
      exact (φ_tower r₁).2 (lt_of_lt_of_le hr (htail_mono.id_le r₂))
    have hΔ_rat_tend : ∀ k : ℕ, ∃ y : M,
        Tendsto (fun r => γ_hat (Δ r) (r_enum k)) atTop (nhds y) := by
      intro k
      let f := (φ_tower k).1
      let hf := (φ_tower k).2
      let y := Classical.choose (Classical.choose_spec (hex_subseq k f hf))
      have hspec := (Classical.choose_spec (hex_subseq k f hf)).choose_spec
      have hφ_k1_tend : Tendsto (fun l => γ_hat ((φ_tower (k + 1)).1 l) (r_enum k))
          atTop (nhds y) := hspec.2
      -- For `r = l + (k + 1)`, `Δ (l + (k + 1)) = (φ_tower (k + 1)).1 (sub l)` with `StrictMono sub`!
      let sub : ℕ → ℕ := fun l =>
        (Classical.choose (hφ_comp_tail (k + 1) l)) (l + (k + 1))
      have hΔ_shift_eq : ∀ l : ℕ,
          Δ (l + (k + 1)) = (φ_tower (k + 1)).1 (sub l) := by
        intro l
        have hspec_t := (Classical.choose_spec (hφ_comp_tail (k + 1) l)).2
        have hcomm : l + (k + 1) = (k + 1) + l := Nat.add_comm l (k + 1)
        calc Δ (l + (k + 1))
            = (φ_tower ((k + 1) + l)).1 (l + (k + 1)) := by
                dsimp only [Δ]; exact congrArg (fun n => (φ_tower n).1 (l + (k + 1))) hcomm
          _ = (φ_tower (k + 1)).1 (sub l) := by
                rw [hspec_t, Function.comp_apply]
      have hsub_mono : StrictMono sub := by
        intro l₁ l₂ hlt
        have hΔ_lt : Δ (l₁ + (k + 1)) < Δ (l₂ + (k + 1)) :=
          hΔ_mono (Nat.add_lt_add_right hlt (k + 1))
        rw [hΔ_shift_eq l₁, hΔ_shift_eq l₂] at hΔ_lt
        by_contra hnot_lt
        have hge : sub l₂ ≤ sub l₁ := not_lt.mp hnot_lt
        have hφ_ge : (φ_tower (k + 1)).1 (sub l₂) ≤ (φ_tower (k + 1)).1 (sub l₁) :=
          (φ_tower (k + 1)).2.monotone hge
        omega
      have hshift_tend : Tendsto (fun l => γ_hat (Δ (l + (k + 1))) (r_enum k))
          atTop (nhds y) := by
        simp_rw [hΔ_shift_eq]
        exact hφ_k1_tend.comp hsub_mono.tendsto_atTop
      exact ⟨y, (Filter.tendsto_add_atTop_iff_nat (k + 1)).mp hshift_tend⟩
    -- Step 3: Pointwise convergence `γ_hat (Δ r) u → γ_lim u` for ALL `u ≤ 0` and `1`-Lipschitzness of `F_aux ∘ γ_lim`.
    have hF_hat_diff : ∀ {m n : ℕ} {u₁ u₂ : ℝ}, m ≤ n →
        -((m : ℝ) + 1) ≤ u₁ → u₁ ≤ 0 → -((m : ℝ) + 1) ≤ u₂ → u₂ ≤ 0 →
        ∀ (j : ℕ) (i : Fin (aux.numBalls j)),
          ‖aux.F_aux j i (γ_hat n u₂) - aux.F_aux j i (γ_hat n u₁)‖ ≤ |u₂ - u₁| := by
      intro m n u₁ u₂ hmn hu₁ hu₁0 hu₂ hu₂0 j i
      have hm_le : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
      have hLu₁ : -L_seq n ≤ u₁ := by linarith [hL_gt n, hm_le, hu₁]
      have hLu₂ : -L_seq n ≤ u₂ := by linarith [hL_gt n, hm_le, hu₂]
      rw [hhat_eq hLu₁ hu₁0, hhat_eq hLu₂ hu₂0]
      rcases le_total u₁ u₂ with hle | hge
      · have hseg := (hγ_rep n).restrict hLu₁ hle hu₂0
        have h1 := (aux.causalSegment_aux_props hseg).2.2.2.2.1 j i
        have h2 := (hrep_len n u₁ u₂ hLu₁ hle hu₂0).1
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact le_trans h1 h2
      · have hseg := (hγ_rep n).restrict hLu₂ hge hu₁0
        have h1 := (aux.causalSegment_aux_props hseg).2.2.2.2.1 j i
        have h2 := (hrep_len n u₂ u₁ hLu₂ hge hu₁0).1
        rw [norm_sub_rev, show u₂ - u₁ = -(u₁ - u₂) by ring, abs_neg,
          abs_of_nonneg (sub_nonneg.mpr hge)]
        exact le_trans h1 h2
    have hΔ_all_tend : ∀ u : ℝ, u ≤ 0 → ∃ p_u : M,
        Tendsto (fun r => γ_hat (Δ r) u) atTop (nhds p_u) := by
      intro u hu0
      obtain ⟨m, hm_gt⟩ := exists_nat_gt (-u)
      have hu_m : -((m : ℝ) + 1) ≤ u := by linarith
      have hev_K : ∀ᶠ r in atTop, γ_hat (Δ r) u ∈ K_sub m := by
        filter_upwards [Filter.eventually_ge_atTop m] with r hr
        exact hhat_in_K (le_trans hr (hΔ_mono.id_le r)) hu_m hu0
      have hF_tend : ∀ (j : ℕ) (i : Fin (aux.numBalls j)),
          ∃ v : EuclideanSpace ℝ (Fin 5),
            Tendsto (fun r => aux.F_aux j i (γ_hat (Δ r) u)) atTop (nhds v) := by
        intro j i
        have hcauchy : CauchySeq (fun r => aux.F_aux j i (γ_hat (Δ r) u)) := by
          rw [Metric.cauchySeq_iff]
          intro ε hε
          -- Find `k : ℕ` with `-((m : ℝ) + 1) ≤ r_enum k ≤ 0` and `|u - r_enum k| < ε / 3`.
          have hex_k : ∃ k : ℕ,
              -((m : ℝ) + 1) ≤ r_enum k ∧ |u - r_enum k| < ε / 3 := by
            by_cases hu_eq0 : u = 0
            · subst hu_eq0
              have hmem0 : (0 : ℚ) ∈ range q_enum := by rw [← hq_enum_range]; exact mem_univ _
              rcases hmem0 with ⟨k, hk⟩
              refine ⟨k, ?_, ?_⟩
              · dsimp only [r_enum]; rw [hk]; simp; linarith [Nat.cast_nonneg (α := ℝ) m]
              · dsimp only [r_enum]; rw [hk]; simp; linarith
            · have hu_neg : u < 0 := lt_of_le_of_ne hu0 hu_eq0
              let lo : ℝ := max (-((m : ℝ) + 1)) (u - ε / 4)
              have hlo_lt_u : lo < u := max_lt (by linarith [hm_gt]) (by linarith)
              obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn hlo_lt_u
              have hq_neg : (q : ℝ) < 0 := lt_trans hq_lt hu_neg
              have hmem_q : q ∈ range q_enum := by rw [← hq_enum_range]; exact mem_univ _
              rcases hmem_q with ⟨k, hk⟩
              have hrk_eq : r_enum k = (q : ℝ) := by
                dsimp only [r_enum]
                rw [hk, abs_of_neg hq_neg, neg_neg]
              refine ⟨k, ?_, ?_⟩
              · rw [hrk_eq]
                exact le_trans (le_max_left _ _) hq_gt.le
              · rw [hrk_eq, abs_lt]
                have h2 : u - ε / 4 ≤ lo := le_max_right _ _
                exact ⟨by linarith, by linarith⟩
          obtain ⟨k, hrk_low, hrk_dist⟩ := hex_k
          obtain ⟨y_k, hy_k⟩ := hΔ_rat_tend k
          have hFk_cauchy : CauchySeq (fun r => aux.F_aux j i (γ_hat (Δ r) (r_enum k))) :=
            (((aux.hF_cont j i).tendsto y_k).comp hy_k).cauchySeq
          obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hFk_cauchy (ε / 3) (by positivity)
          refine ⟨max m N₁, fun r₁ hr₁ r₂ hr₂ => ?_⟩
          have hm₁ : m ≤ Δ r₁ := le_trans (le_trans (le_max_left _ _) hr₁) (hΔ_mono.id_le r₁)
          have hm₂ : m ≤ Δ r₂ := le_trans (le_trans (le_max_left _ _) hr₂) (hΔ_mono.id_le r₂)
          have hd₁ : dist (aux.F_aux j i (γ_hat (Δ r₁) u))
              (aux.F_aux j i (γ_hat (Δ r₁) (r_enum k))) < ε / 3 := by
            rw [dist_eq_norm]
            exact lt_of_le_of_lt
              (hF_hat_diff hm₁ hrk_low (hr_enum_nonpos k) hu_m hu0 j i) hrk_dist
          have hd₂ : dist (aux.F_aux j i (γ_hat (Δ r₂) (r_enum k)))
              (aux.F_aux j i (γ_hat (Δ r₂) u)) < ε / 3 := by
            rw [dist_comm, dist_eq_norm]
            exact lt_of_le_of_lt
              (hF_hat_diff hm₂ hrk_low (hr_enum_nonpos k) hu_m hu0 j i) hrk_dist
          have hd_mid : dist (aux.F_aux j i (γ_hat (Δ r₁) (r_enum k)))
              (aux.F_aux j i (γ_hat (Δ r₂) (r_enum k))) < ε / 3 :=
            hN₁ r₁ (le_trans (le_max_right _ _) hr₁) r₂ (le_trans (le_max_right _ _) hr₂)
          calc dist (aux.F_aux j i (γ_hat (Δ r₁) u)) (aux.F_aux j i (γ_hat (Δ r₂) u))
              ≤ dist (aux.F_aux j i (γ_hat (Δ r₁) u))
                  (aux.F_aux j i (γ_hat (Δ r₁) (r_enum k))) +
                (dist (aux.F_aux j i (γ_hat (Δ r₁) (r_enum k)))
                  (aux.F_aux j i (γ_hat (Δ r₂) (r_enum k))) +
                 dist (aux.F_aux j i (γ_hat (Δ r₂) (r_enum k)))
                  (aux.F_aux j i (γ_hat (Δ r₂) u))) :=
                le_trans (dist_triangle _ _ _) (add_le_add le_rfl (dist_triangle _ _ _))
            _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add hd₁ (add_lt_add hd_mid hd₂)
            _ = ε := by ring
        exact cauchySeq_tendsto_of_complete hcauchy
      obtain ⟨p_u, _, hp_u⟩ :=
        aux.tendsto_of_compact_and_tendsto_F_aux (hK_sub_cpt m) hev_K hF_tend
      exact ⟨p_u, hp_u⟩
    let γ_lim : ℝ → M := fun u =>
      if hu : u ≤ 0 then Classical.choose (hΔ_all_tend u hu) else q'
    have hγ_lim_tend : ∀ {u : ℝ}, u ≤ 0 →
        Tendsto (fun r => γ_hat (Δ r) u) atTop (nhds (γ_lim u)) := by
      intro u hu
      dsimp only [γ_lim]; simp only [hu, ↓reduceDIte]
      exact Classical.choose_spec (hΔ_all_tend u hu)
    have hγ_lim_zero : γ_lim 0 = q' := by
      have ht1 := hγ_lim_tend (le_refl (0 : ℝ))
      simp_rw [hhat_zero] at ht1
      exact tendsto_nhds_unique ht1 tendsto_const_nhds
    have hF_lim_lip : ∀ {u₁ u₂ : ℝ}, u₁ ≤ 0 → u₂ ≤ 0 →
        ∀ (j : ℕ) (i : Fin (aux.numBalls j)),
          ‖aux.F_aux j i (γ_lim u₂) - aux.F_aux j i (γ_lim u₁)‖ ≤ |u₂ - u₁| := by
      intro u₁ u₂ hu₁0 hu₂0 j i
      obtain ⟨m, hm_gt⟩ := exists_nat_gt (max (-u₁) (-u₂))
      have hu₁m : -((m : ℝ) + 1) ≤ u₁ := by linarith [lt_of_le_of_lt (le_max_left _ _) hm_gt]
      have hu₂m : -((m : ℝ) + 1) ≤ u₂ := by linarith [lt_of_le_of_lt (le_max_right _ _) hm_gt]
      have htn : Tendsto
          (fun r => ‖aux.F_aux j i (γ_hat (Δ r) u₂) - aux.F_aux j i (γ_hat (Δ r) u₁)‖)
          atTop (nhds ‖aux.F_aux j i (γ_lim u₂) - aux.F_aux j i (γ_lim u₁)‖) :=
        ((((aux.hF_cont j i).tendsto _).comp (hγ_lim_tend hu₂0)).sub
          (((aux.hF_cont j i).tendsto _).comp (hγ_lim_tend hu₁0))).norm
      refine le_of_tendsto htn ?_
      filter_upwards [Filter.eventually_ge_atTop m] with r hr
      exact hF_hat_diff (le_trans hr (hΔ_mono.id_le r)) hu₁m hu₁0 hu₂m hu₂0 j i
    have hγ_lim_in_K : ∀ {m : ℕ} {u : ℝ}, -((m : ℝ) + 1) ≤ u → u ≤ 0 →
        γ_lim u ∈ K_sub m := by
      intro m u hum hu0
      refine (hK_sub_cpt m).isClosed.mem_of_tendsto (hγ_lim_tend hu0) ?_
      filter_upwards [Filter.eventually_ge_atTop m] with r hr
      exact hhat_in_K (le_trans hr (hΔ_mono.id_le r)) hum hu0
    have hγ_lim_cont : ContinuousOn γ_lim (Iic 0) := by
      intro u₀ hu₀
      have h0 : (0 : ℝ) ≤ 0 := le_rfl
      obtain ⟨m, hm_gt⟩ := exists_nat_gt (-u₀ + 1)
      have hev_K : ∀ᶠ u in nhdsWithin u₀ (Iic 0), γ_lim u ∈ K_sub m := by
        rw [eventually_nhdsWithin_iff]
        filter_upwards [Metric.ball_mem_nhds u₀ zero_lt_one] with u hu_b hu_le
        have hd : |u - u₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hu_b
        rw [abs_lt] at hd
        exact hγ_lim_in_K (by linarith [hm_gt, hd.1]) hu_le
      have hF_t : ∀ (j : ℕ) (i : Fin (aux.numBalls j)),
          Tendsto (aux.F_aux j i ∘ γ_lim) (nhdsWithin u₀ (Iic 0))
            (nhds (aux.F_aux j i (γ_lim u₀))) := by
        intro j i
        rw [Metric.tendsto_nhds]
        intro ε hε
        rw [eventually_nhdsWithin_iff]
        filter_upwards [Metric.ball_mem_nhds u₀ hε] with u hu_b hu_le
        rw [Function.comp_apply, dist_eq_norm]
        exact lt_of_le_of_lt (hF_lim_lip hu₀ hu_le j i)
          (by simpa [Real.dist_eq] using Metric.mem_ball.mp hu_b)
      by_cases hnb : (nhdsWithin u₀ (Iic 0)).NeBot
      · have : NeBot (nhdsWithin u₀ (Iic 0)) := hnb
        obtain ⟨p_lim, _, hp_t⟩ :=
          aux.tendsto_of_compact_and_tendsto_F_aux (hK_sub_cpt m) hev_K
            (fun j i => ⟨aux.F_aux j i (γ_lim u₀), hF_t j i⟩)
        have hself : p_lim = γ_lim u₀ := by
          refine aux.F_aux_separates_points fun j i => ?_
          exact tendsto_nhds_unique (((aux.hF_cont j i).tendsto p_lim).comp hp_t) (hF_t j i)
        rwa [hself] at hp_t
      · rw [not_neBot] at hnb
        change Tendsto γ_lim (nhdsWithin u₀ (Iic 0)) (nhds (γ_lim u₀))
        rw [hnb]; exact tendsto_bot
    -- Uniform open-neighborhood capture of `γ_rep (Δ r)` on any compact interval `[c, d] ⊆ (-∞, 0]`.
    have hcapture_open : ∀ {c d : ℝ} {Ω : Set M}, c ≤ d → d ≤ 0 →
        IsOpen Ω → γ_lim '' Icc c d ⊆ Ω →
        ∀ᶠ r in atTop, (-L_seq (Δ r) ≤ c) ∧ ∀ u ∈ Icc c d, γ_rep (Δ r) u ∈ Ω := by
      intro c d Ω hcd hd0 hΩ hsub_Ω
      obtain ⟨m, hm_gt⟩ := exists_nat_gt (-c)
      have hc_m : -((m : ℝ) + 1) ≤ c := by linarith
      have hev_L : ∀ᶠ r in atTop, -L_seq (Δ r) ≤ c := by
        filter_upwards [Filter.eventually_ge_atTop m] with r hr
        have hm_le : (m : ℝ) + 1 ≤ (Δ r : ℝ) + 1 := by
          exact_mod_cast Nat.add_le_add_right (le_trans hr (hΔ_mono.id_le r)) 1
        linarith [hL_gt (Δ r), hm_le, hc_m]
      have hev_Ω : ∀ᶠ r in atTop, ∀ u ∈ Icc c d, γ_hat (Δ r) u ∈ Ω := by
        by_contra hnot_ev
        rw [Filter.not_eventually] at hnot_ev
        -- Build a strictly increasing sequence `ρ : ℕ → ℕ` (`m ≤ ρ l`) and `u_bad l ∈ Icc c d`
        -- with `γ_hat (Δ (ρ l)) (u_bad l) ∉ Ω`.
        have hex_after : ∀ N : ℕ, ∃ r ≥ N, ∃ u ∈ Icc c d, γ_hat (Δ r) u ∉ Ω := by
          intro N
          obtain ⟨r, hbad, hrN⟩ := (hnot_ev.and_eventually (Filter.eventually_ge_atTop N)).exists
          push Not at hbad
          rcases hbad with ⟨u, hu, hnotΩ⟩
          exact ⟨r, hrN, u, hu, hnotΩ⟩
        let ρ : ℕ → ℕ := Nat.rec
          (Classical.choose (hex_after m))
          (fun _ prev => Classical.choose (hex_after (prev + 1)))
        have hρ_mono : StrictMono ρ := strictMono_nat_of_lt_succ fun l => by
          have h1 := (Classical.choose_spec (hex_after (ρ l + 1))).1
          change ρ l < Classical.choose (hex_after (ρ l + 1))
          omega
        have hρ_ge_m : ∀ l : ℕ, m ≤ ρ l := fun l => by
          have h0 : m ≤ ρ 0 := (Classical.choose_spec (hex_after m)).1
          exact le_trans h0 (hρ_mono.monotone (Nat.zero_le l))
        have hρ_bad : ∀ l : ℕ, ∃ u ∈ Icc c d, γ_hat (Δ (ρ l)) u ∉ Ω := fun l => by
          cases l with
          | zero => exact (Classical.choose_spec (hex_after m)).2
          | succ l' => exact (Classical.choose_spec (hex_after (ρ l' + 1))).2
        choose u_bad hu_bad_icc hu_bad_notΩ using hρ_bad
        obtain ⟨u_star, hu_star_icc, ψ₁, hψ₁_mono, hu_tend⟩ :=
          isCompact_Icc.tendsto_subseq hu_bad_icc
        let K_bad : Set M := K_sub m \ Ω
        have hK_bad_cpt : IsCompact K_bad := (hK_sub_cpt m).diff hΩ
        have hbad_mem : ∀ l : ℕ,
            γ_hat (Δ (ρ (ψ₁ l))) (u_bad (ψ₁ l)) ∈ K_bad := fun l => by
          refine ⟨hhat_in_K
            (le_trans (hρ_ge_m (ψ₁ l)) (hΔ_mono.id_le (ρ (ψ₁ l))))
            (le_trans hc_m (hu_bad_icc (ψ₁ l)).1)
            (le_trans (hu_bad_icc (ψ₁ l)).2 hd0),
            hu_bad_notΩ (ψ₁ l)⟩
        obtain ⟨p_bad, hp_bad_mem, ψ₂, hψ₂_mono, hp_bad_tend⟩ :=
          hK_bad_cpt.tendsto_subseq hbad_mem
        -- Compare `F_aux j i p_bad` with `F_aux j i (γ_lim u_star)`!
        have heq_p : p_bad = γ_lim u_star := by
          refine aux.F_aux_separates_points fun j i => ?_
          have ht1 : Tendsto
              (fun l => aux.F_aux j i (γ_hat (Δ (ρ (ψ₁ (ψ₂ l)))) (u_bad (ψ₁ (ψ₂ l)))))
              atTop (nhds (aux.F_aux j i p_bad)) :=
            ((aux.hF_cont j i).tendsto p_bad).comp hp_bad_tend
          have hsub_idx : StrictMono (fun l => ρ (ψ₁ (ψ₂ l))) :=
            hρ_mono.comp (hψ₁_mono.comp hψ₂_mono)
          have ht_ustar : Tendsto
              (fun l => aux.F_aux j i (γ_hat (Δ (ρ (ψ₁ (ψ₂ l)))) u_star))
              atTop (nhds (aux.F_aux j i (γ_lim u_star))) :=
            (((aux.hF_cont j i).tendsto _).comp
              (hγ_lim_tend (le_trans hu_star_icc.2 hd0))).comp hsub_idx.tendsto_atTop
          have hdiff_zero : Tendsto
              (fun l => aux.F_aux j i (γ_hat (Δ (ρ (ψ₁ (ψ₂ l)))) (u_bad (ψ₁ (ψ₂ l)))) -
                aux.F_aux j i (γ_hat (Δ (ρ (ψ₁ (ψ₂ l)))) u_star))
              atTop (nhds 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            refine squeeze_zero (g := fun l => |u_bad (ψ₁ (ψ₂ l)) - u_star|)
              (fun _ => norm_nonneg _) (fun l => ?_) ?_
            · exact hF_hat_diff
                (le_trans (hρ_ge_m _) (hΔ_mono.id_le _))
                (le_trans hc_m hu_star_icc.1) (le_trans hu_star_icc.2 hd0)
                (le_trans hc_m (hu_bad_icc _).1) (le_trans (hu_bad_icc _).2 hd0) j i
            · have hut :=
                (((hu_tend.comp hψ₂_mono.tendsto_atTop).sub
                  (tendsto_const_nhds (x := u_star))).abs)
              rwa [sub_self, abs_zero] at hut
          have ht2 : Tendsto
              (fun l => aux.F_aux j i (γ_hat (Δ (ρ (ψ₁ (ψ₂ l)))) (u_bad (ψ₁ (ψ₂ l)))))
              atTop (nhds (aux.F_aux j i (γ_lim u_star))) := by
            have ht_sum := ht_ustar.add hdiff_zero
            rw [add_zero] at ht_sum
            exact ht_sum.congr fun l => add_sub_cancel _ _
          exact tendsto_nhds_unique ht1 ht2
        exact hp_bad_mem.2 (heq_p ▸ hsub_Ω ⟨u_star, hu_star_icc, rfl⟩)
      filter_upwards [hev_L, hev_Ω] with r hrL hrΩ
      refine ⟨hrL, fun u hu => ?_⟩
      have heq_u := hhat_eq (le_trans hrL hu.1) (le_trans hu.2 hd0)
      rw [← heq_u]
      exact hrΩ u hu
    -- Step 4: Local good-ball `IsFutureCausalSegmentAtlas4` and `timeCovec` lower bound for `γ_lim`.
    have hlocal_good : ∀ (j₀ : ℕ) (i₀ : Fin (aux.numBalls j₀)),
        let B := aux.ball j₀ i₀
        ∃ M_B : ℝ, 1 ≤ M_B ∧
          ∀ {c d : ℝ}, c ≤ d → d ≤ 0 →
            (∀ u ∈ Icc c d, γ_lim u ∈ B.e.source ∧ dist (B.e (γ_lim u)) B.x₀ < B.r / 4) →
            IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec c d γ_lim ∧
            d - c ≤ (M_B / B.c₀) * (B.timeCovec (B.e (γ_lim d)) - B.timeCovec (B.e (γ_lim c))) := by
      intro j₀ i₀ B
      have hcb_sub_tgt : Metric.closedBall B.x₀ (B.r / 2) ⊆ B.e.target :=
        (Metric.closedBall_subset_closedBall (by linarith [B.hr_pos])).trans B.hball_sub
      let K_half : Set M := B.e.symm '' Metric.closedBall B.x₀ (B.r / 2)
      have hK_half_cpt : IsCompact K_half :=
        (isCompact_closedBall _ _).image_of_continuousOn (B.e.continuousOn_symm.mono hcb_sub_tgt)
      obtain ⟨J_B, hJB_cov⟩ := aux.exists_K_exh_superset_of_isCompact hK_half_cpt
      -- Bound `‖fderiv ℝ (aux.F_aux j i ∘ B.e.symm) x‖` on `closedBall B.x₀ (B.r / 2)` for `j < J_B + 2`.
      have hex_C_ji : ∀ (j : ℕ) (i : Fin (aux.numBalls j)), ∃ C : ℝ, 0 ≤ C ∧
          ∀ x ∈ Metric.closedBall B.x₀ (B.r / 2),
            ‖fderiv ℝ (aux.F_aux j i ∘ B.e.symm) x‖ ≤ C := by
        intro j i
        have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (aux.F_aux j i ∘ B.e.symm) B.e.target :=
          aux.hF_smooth_chart j i B.e (isCompatibleOrientedChart4_of_mem_atlas dev.atlas B.he)
        have hcont_fd : ContinuousOn
            (fun x => ‖fderiv ℝ (aux.F_aux j i ∘ B.e.symm) x‖)
            (Metric.closedBall B.x₀ (B.r / 2)) := by
          have hcd1 : ContDiffOn ℝ (1 : ℕ) (aux.F_aux j i ∘ B.e.symm) B.e.target :=
            hcd.of_le (by simp)
          have hcont_on_tgt : ContinuousOn
              (fderivWithin ℝ (aux.F_aux j i ∘ B.e.symm) B.e.target) B.e.target :=
            hcd1.continuousOn_fderivWithin B.e.open_target.uniqueDiffOn le_rfl
          have heq_fd : EqOn (fderiv ℝ (aux.F_aux j i ∘ B.e.symm))
              (fderivWithin ℝ (aux.F_aux j i ∘ B.e.symm) B.e.target) B.e.target :=
            fun x hx => (fderivWithin_of_isOpen B.e.open_target hx).symm
          exact ((hcont_on_tgt.congr heq_fd).norm).mono hcb_sub_tgt
        obtain ⟨x_max, _, hmax⟩ := (isCompact_closedBall B.x₀ (B.r / 2)).exists_isMaxOn
          ⟨B.x₀, Metric.mem_closedBall_self (by linarith [B.hr_pos])⟩ hcont_fd
        exact ⟨‖fderiv ℝ (aux.F_aux j i ∘ B.e.symm) x_max‖, norm_nonneg _,
          fun x hx => isMaxOn_iff.mp hmax x hx⟩
      choose C_B hCB_nn hCB_le using hex_C_ji
      let M_B : ℝ := 1 + ∑ j ∈ Finset.range (J_B + 2), ∑ i : Fin (aux.numBalls j), C_B j i
      have hMB_ge1 : 1 ≤ M_B := by
        dsimp only [M_B]
        have hnn : 0 ≤ ∑ j ∈ Finset.range (J_B + 2), ∑ i : Fin (aux.numBalls j), C_B j i :=
          Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => hCB_nn j i
        linarith
      refine ⟨M_B, hMB_ge1, fun {c d} hcd hd0 hγ_in_B => ?_⟩
      -- Open half-ball `Ω_half = B.e.source ∩ B.e ⁻¹' Metric.ball B.x₀ (B.r / 2)` contains `γ_lim '' Icc c d`.
      let Ω_half : Set M := B.e.source ∩ B.e ⁻¹' Metric.ball B.x₀ (B.r / 2)
      have hΩ_open : IsOpen Ω_half :=
        B.e.continuousOn.isOpen_inter_preimage B.e.open_source Metric.isOpen_ball
      have hsub_Ω : γ_lim '' Icc c d ⊆ Ω_half := by
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨h1, h2⟩ := hγ_in_B u hu
        exact ⟨h1, Metric.mem_ball.mpr (lt_trans h2 (by linarith [B.hr_pos]))⟩
      have hev_cap := hcapture_open hcd hd0 hΩ_open hsub_Ω
      -- First prove the `timeCovec` lower bound on any subinterval `[u₁, u₂] ⊆ [c, d]`.
      have htc_sub : ∀ {u₁ u₂ : ℝ}, c ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ d →
          u₂ - u₁ ≤ (M_B / B.c₀) * (B.timeCovec (B.e (γ_lim u₂)) - B.timeCovec (B.e (γ_lim u₁))) := by
        intro u₁ u₂ hcu₁ hu₁₂ hu₂d
        have hlim_tc : Tendsto
            (fun r => (M_B / B.c₀) *
              (B.timeCovec (B.e (γ_hat (Δ r) u₂)) - B.timeCovec (B.e (γ_hat (Δ r) u₁))) +
              (M_B / B.c₀) * 0 + 1 / ((Δ r : ℝ) + 1))
            atTop
            (nhds ((M_B / B.c₀) *
              (B.timeCovec (B.e (γ_lim u₂)) - B.timeCovec (B.e (γ_lim u₁))) +
              (M_B / B.c₀) * 0 + 0)) := by
          have ht_e1 : Tendsto (fun r => B.e (γ_hat (Δ r) u₁)) atTop (nhds (B.e (γ_lim u₁))) :=
            (B.e.continuousOn.continuousAt
              (B.e.open_source.mem_nhds (hγ_in_B u₁ ⟨hcu₁, le_trans hu₁₂ hu₂d⟩).1)).tendsto.comp
              (hγ_lim_tend (le_trans (le_trans hu₁₂ hu₂d) hd0))
          have ht_e2 : Tendsto (fun r => B.e (γ_hat (Δ r) u₂)) atTop (nhds (B.e (γ_lim u₂))) :=
            (B.e.continuousOn.continuousAt
              (B.e.open_source.mem_nhds (hγ_in_B u₂ ⟨le_trans hcu₁ hu₁₂, hu₂d⟩).1)).tendsto.comp
              (hγ_lim_tend (le_trans hu₂d hd0))
          have ht_inv : Tendsto (fun r : ℕ => 1 / ((Δ r : ℝ) + 1)) atTop (nhds 0) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hΔ_mono.tendsto_atTop
          exact ((tendsto_const_nhds.mul
            ((B.timeCovec.continuous.tendsto _).comp ht_e2 |>.sub
              ((B.timeCovec.continuous.tendsto _).comp ht_e1))).add tendsto_const_nhds).add ht_inv
        have hval_le : u₂ - u₁ ≤ (M_B / B.c₀) *
            (B.timeCovec (B.e (γ_lim u₂)) - B.timeCovec (B.e (γ_lim u₁))) +
            (M_B / B.c₀) * 0 + 0 := by
          refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim_tc ?_
          filter_upwards [hev_cap] with r ⟨hrL, hrΩ⟩
          have hLu₁ : -L_seq (Δ r) ≤ u₁ := le_trans hrL hcu₁
          have hu₂0 : u₂ ≤ 0 := le_trans hu₂d hd0
          have heq1 := hhat_eq hLu₁ (le_trans hu₁₂ hu₂0)
          have heq2 := hhat_eq (le_trans hLu₁ hu₁₂) hu₂0
          rw [heq1, heq2]
          -- On `[u₁, u₂]`, `γ_rep (Δ r)` maps into `Ω_half ⊆ B.e.source`.
          have hmaps_r : MapsTo (γ_rep (Δ r)) (Icc u₁ u₂) B.e.source :=
            fun u hu => (hrΩ u ⟨le_trans hcu₁ hu.1, le_trans hu.2 hu₂d⟩).1
          have hseg_r := (hγ_rep (Δ r)).restrict hLu₁ hu₁₂ hu₂0
          obtain ⟨K_xr, hK_xr⟩ :=
            hseg_r.locally_lipschitz B.e B.he u₁ u₂ le_rfl hu₁₂ le_rfl hmaps_r
          obtain ⟨hae_xr, hftc_xr⟩ := lipschitzOnWith_spacetimePt4_ftc hu₁₂ hK_xr
          -- `aux.auxSpeed (γ_rep (Δ r)) u ≤ (M_B / B.c₀) * deriv (B.timeCovec ∘ B.e ∘ γ_rep (Δ r)) u` a.e. on `Ioo u₁ u₂`.
          have hae_tc_dom : ∀ᵐ u : ℝ ∂volume, u ∈ Ioo u₁ u₂ →
              aux.auxSpeed (γ_rep (Δ r)) u ≤
                (M_B / B.c₀) *
                  (∑ μ : Fin 4, B.timeCovec (basisE4 μ) *
                    deriv (fun s => B.e (γ_rep (Δ r) s) μ) u) := by
            filter_upwards [hae_xr, hseg_r.ae_future_causal B.e B.he] with u hdiff hcas hu_ioo
            have hu_icc : u ∈ Icc u₁ u₂ := Ioo_subset_Icc_self hu_ioo
            have hu_Ω := hrΩ u ⟨le_trans hcu₁ hu_icc.1, le_trans hu_icc.2 hu₂d⟩
            have hx_cb : B.e (γ_rep (Δ r) u) ∈ Metric.closedBall B.x₀ (B.r / 2) :=
              Metric.ball_subset_closedBall hu_Ω.2
            have hcas_u := hcas hu_ioo hu_Ω.1
            obtain ⟨hdiff_x, _⟩ := hdiff hu_ioo
            -- `γ_rep (Δ r) u = B.e.symm (B.e (γ_rep (Δ r) u)) ∈ K_half ⊆ interior (K_exh (J_B + 1))`.
            have hpt_K : γ_rep (Δ r) u ∈ K_half :=
              ⟨B.e (γ_rep (Δ r) u), hx_cb, B.e.left_inv hu_Ω.1⟩
            have hspd_eq := aux.auxSpeed_eq_finsetSum_of_continuousAt
              (hseg_r.continuousOn.continuousAt (Icc_mem_nhds hu_ioo.1 hu_ioo.2))
              (hJB_cov hpt_K)
            have hterm_le : ∀ j ∈ Finset.range (J_B + 2), ∀ i : Fin (aux.numBalls j),
                ‖deriv (aux.F_aux j i ∘ γ_rep (Δ r)) u‖ ≤
                  C_B j i * ‖deriv (B.e ∘ γ_rep (Δ r)) u‖ := by
              intro j _ i
              have hev_comp : (aux.F_aux j i ∘ γ_rep (Δ r)) =ᶠ[nhds u]
                  ((aux.F_aux j i ∘ B.e.symm) ∘ (B.e ∘ γ_rep (Δ r))) := by
                filter_upwards [Ioo_mem_nhds hu_ioo.1 hu_ioo.2] with s hs
                dsimp only [Function.comp_apply]
                rw [B.e.left_inv (hmaps_r (Ioo_subset_Icc_self hs))]
              rw [hev_comp.deriv_eq]
              have hcd1 : ContDiffOn ℝ (1 : ℕ) (aux.F_aux j i ∘ B.e.symm) B.e.target :=
                (aux.hF_smooth_chart j i B.e
                  (isCompatibleOrientedChart4_of_mem_atlas dev.atlas B.he)).of_le (by simp)
              have hdiff_F : DifferentiableAt ℝ (aux.F_aux j i ∘ B.e.symm)
                  (B.e (γ_rep (Δ r) u)) :=
                (hcd1.differentiableOn (by norm_num)).differentiableAt
                  (B.e.open_target.mem_nhds (hcb_sub_tgt hx_cb))
              have hhd : HasDerivAt ((aux.F_aux j i ∘ B.e.symm) ∘ (B.e ∘ γ_rep (Δ r)))
                  (fderiv ℝ (aux.F_aux j i ∘ B.e.symm) (B.e (γ_rep (Δ r) u))
                    (deriv (B.e ∘ γ_rep (Δ r)) u)) u :=
                hdiff_F.hasFDerivAt.comp_hasDerivAt u hdiff_x.hasDerivAt
              rw [hhd.deriv]
              exact le_trans (ContinuousLinearMap.le_opNorm _ _)
                (mul_le_mul_of_nonneg_right (hCB_le j i _ hx_cb) (norm_nonneg _))
            have hspd_le_norm : aux.auxSpeed (γ_rep (Δ r)) u ≤
                M_B * ‖deriv (B.e ∘ γ_rep (Δ r)) u‖ := by
              rw [hspd_eq]
              calc (∑ j ∈ Finset.range (J_B + 2), ∑ i : Fin (aux.numBalls j),
                    ‖deriv (aux.F_aux j i ∘ γ_rep (Δ r)) u‖)
                  ≤ ∑ j ∈ Finset.range (J_B + 2), ∑ i : Fin (aux.numBalls j),
                      C_B j i * ‖deriv (B.e ∘ γ_rep (Δ r)) u‖ :=
                    Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i _ => hterm_le j hj i
                _ = (∑ j ∈ Finset.range (J_B + 2), ∑ i : Fin (aux.numBalls j), C_B j i) *
                      ‖deriv (B.e ∘ γ_rep (Δ r)) u‖ := by
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
                _ ≤ M_B * ‖deriv (B.e ∘ γ_rep (Δ r)) u‖ := by
                    dsimp only [M_B]
                    nlinarith [norm_nonneg (deriv (B.e ∘ γ_rep (Δ r)) u)]
            -- Relate `deriv (B.e ∘ γ_rep (Δ r)) u` to coordinates!
            have hcoord_xr : ∀ μ : Fin 4,
                (deriv (B.e ∘ γ_rep (Δ r)) u) μ =
                  deriv (fun s => B.e (γ_rep (Δ r) s) μ) u := by
              intro μ
              let pμ : SpacetimePt4 →L[ℝ] ℝ := EuclideanSpace.proj μ
              exact (pμ.hasFDerivAt.comp_hasDerivAt u hdiff_x.hasDerivAt).deriv.symm
            have hx_cb4 : B.e (γ_rep (Δ r) u) ∈ Metric.closedBall B.x₀ (4 * B.r) :=
              Metric.closedBall_subset_closedBall (by linarith [B.hr_pos]) hx_cb
            have hcone_u := B.hcone_lower (B.e (γ_rep (Δ r) u)) hx_cb4
              (deriv (B.e ∘ γ_rep (Δ r)) u)
              (by simpa only [hcoord_xr] using hcas_u.1)
              (by simpa only [hcoord_xr] using hcas_u.2.le)
            have hnorm_le_tc : ‖deriv (B.e ∘ γ_rep (Δ r)) u‖ ≤
                B.c₀⁻¹ * B.timeCovec (deriv (B.e ∘ γ_rep (Δ r)) u) :=
              (le_inv_mul_iff₀ B.hc₀_pos).mpr hcone_u
            have htc_expand : B.timeCovec (deriv (B.e ∘ γ_rep (Δ r)) u) =
                ∑ μ : Fin 4, B.timeCovec (basisE4 μ) *
                  deriv (fun s => B.e (γ_rep (Δ r) s) μ) u := by
              conv_lhs => rw [spacetimePt4_eq_sum_basisE4 (deriv (B.e ∘ γ_rep (Δ r)) u)]
              rw [map_sum]
              refine Finset.sum_congr rfl fun μ _ => ?_
              rw [map_smul, smul_eq_mul, hcoord_xr μ, mul_comm]
            calc aux.auxSpeed (γ_rep (Δ r)) u
                ≤ M_B * (B.c₀⁻¹ * B.timeCovec (deriv (B.e ∘ γ_rep (Δ r)) u)) :=
                  le_trans hspd_le_norm
                    (mul_le_mul_of_nonneg_left hnorm_le_tc (by linarith [hMB_ge1]))
              _ = (M_B / B.c₀) *
                    (∑ μ : Fin 4, B.timeCovec (basisE4 μ) *
                      deriv (fun s => B.e (γ_rep (Δ r) s) μ) u) := by
                  rw [htc_expand, div_eq_mul_inv, mul_assoc]
          -- Integrate `hae_tc_dom` over `u₁..u₂`.
          have hspd_r_int := (aux.causalSegment_aux_props hseg_r).2.1
          have htc_r_int : IntervalIntegrable
              (fun u => (M_B / B.c₀) *
                (∑ μ : Fin 4, B.timeCovec (basisE4 μ) *
                  deriv (fun s => B.e (γ_rep (Δ r) s) μ) u)) volume u₁ u₂ :=
            (intervalIntegrable_finsetSum_fn Finset.univ fun μ _ =>
              (hftc_xr μ).1.const_mul (B.timeCovec (basisE4 μ))).const_mul (M_B / B.c₀)
          have hint_le : aux.auxLength u₁ u₂ (γ_rep (Δ r)) ≤
              (M_B / B.c₀) *
                (B.timeCovec (B.e (γ_rep (Δ r) u₂)) - B.timeCovec (B.e (γ_rep (Δ r) u₁))) := by
            have h1 : aux.auxLength u₁ u₂ (γ_rep (Δ r)) ≤
                ∫ u in u₁..u₂, (M_B / B.c₀) *
                  (∑ μ : Fin 4, B.timeCovec (basisE4 μ) *
                    deriv (fun s => B.e (γ_rep (Δ r) s) μ) u) := by
              refine intervalIntegral.integral_mono_ae_restrict hu₁₂ hspd_r_int htc_r_int ?_
              change ∀ᵐ u : ℝ ∂(volume.restrict (Icc u₁ u₂)), _ ≤ _
              rw [ae_restrict_iff' measurableSet_Icc]
              have hne1 : ∀ᵐ u : ℝ ∂volume, u ≠ u₁ := by simp [ae_iff, measure_singleton]
              have hne2 : ∀ᵐ u : ℝ ∂volume, u ≠ u₂ := by simp [ae_iff, measure_singleton]
              filter_upwards [hae_tc_dom, hne1, hne2] with u hu h1 h2 hu_icc
              exact hu ⟨lt_of_le_of_ne hu_icc.1 (Ne.symm h1), lt_of_le_of_ne hu_icc.2 h2⟩
            have h2 : (∫ u in u₁..u₂, (M_B / B.c₀) *
                  (∑ μ : Fin 4, B.timeCovec (basisE4 μ) *
                    deriv (fun s => B.e (γ_rep (Δ r) s) μ) u)) =
                (M_B / B.c₀) *
                  (B.timeCovec (B.e (γ_rep (Δ r) u₂)) - B.timeCovec (B.e (γ_rep (Δ r) u₁))) := by
              dsimp only [Function.comp_apply] at hftc_xr
              rw [intervalIntegral.integral_const_mul,
                intervalIntegral.integral_finsetSum fun μ _ =>
                  (hftc_xr μ).1.const_mul (B.timeCovec (basisE4 μ))]
              congr 1
              have htc_diff : ∀ x y : SpacetimePt4,
                  B.timeCovec y - B.timeCovec x =
                    ∑ μ : Fin 4, B.timeCovec (basisE4 μ) * (y μ - x μ) := by
                intro x y
                rw [← map_sub, spacetimePt4_eq_sum_basisE4 (y - x), map_sum]
                refine Finset.sum_congr rfl fun μ _ => ?_
                rw [map_smul, smul_eq_mul, PiLp.sub_apply, mul_comm]
              rw [htc_diff]
              refine Finset.sum_congr rfl fun μ _ => ?_
              rw [intervalIntegral.integral_const_mul, (hftc_xr μ).2]
            exact h2 ▸ h1
          have hlow_r := (hrep_len (Δ r) u₁ u₂ hLu₁ hu₁₂ hu₂0).2
          rw [hε_mul (Δ r)] at hlow_r
          linarith [hint_le, hlow_r]
        linarith [hval_le]
      -- Next prove `B.e ∘ γ_lim` is `1`-Lipschitz on `Icc c d` and future-causal a.e. on `Ioo c d`!
      have hx_lim_lip : LipschitzOnWith 1 (B.e ∘ γ_lim) (Icc c d) := by
        refine LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ => ?_
        have h1 := hγ_in_B u₁ hu₁
        have h2 := hγ_in_B u₂ hu₂
        have hχ1 : aux.χ_aux j₀ i₀ (γ_lim u₁) = 1 :=
          aux.hχ_one_half j₀ i₀ _ h1.1 (le_of_lt (lt_trans h1.2 (by linarith [B.hr_pos])))
        have hχ2 : aux.χ_aux j₀ i₀ (γ_lim u₂) = 1 :=
          aux.hχ_one_half j₀ i₀ _ h2.1 (le_of_lt (lt_trans h2.2 (by linarith [B.hr_pos])))
        have hnorm_eq : ‖B.e (γ_lim u₁) - B.e (γ_lim u₂)‖ ≤
            ‖aux.F_aux j₀ i₀ (γ_lim u₁) - aux.F_aux j₀ i₀ (γ_lim u₂)‖ := by
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
          refine Real.sqrt_le_sqrt ?_
          have hcoord_eq : ∀ α : Fin 4,
              ‖(B.e (γ_lim u₁) - B.e (γ_lim u₂)) α‖ ^ 2 =
                ‖(aux.F_aux j₀ i₀ (γ_lim u₁) - aux.F_aux j₀ i₀ (γ_lim u₂))
                  ⟨α.val + 1, by omega⟩‖ ^ 2 := by
            intro α
            rw [PiLp.sub_apply, PiLp.sub_apply,
              aux.hF_chart_coord j₀ i₀ _ α h1.1, aux.hF_chart_coord j₀ i₀ _ α h2.1,
              hχ1, hχ2, one_mul, one_mul]
            congr 2; ring
          simp_rw [hcoord_eq]
          rw [Fin.sum_univ_four, Fin.sum_univ_five]
          let w5 := aux.F_aux j₀ i₀ (γ_lim u₁) - aux.F_aux j₀ i₀ (γ_lim u₂)
          change ‖w5 1‖ ^ 2 + ‖w5 2‖ ^ 2 + ‖w5 3‖ ^ 2 + ‖w5 4‖ ^ 2 ≤
            ‖w5 0‖ ^ 2 + ‖w5 1‖ ^ 2 + ‖w5 2‖ ^ 2 + ‖w5 3‖ ^ 2 + ‖w5 4‖ ^ 2
          linarith [sq_nonneg ‖w5 0‖]
        simp only [NNReal.coe_one, one_mul]
        rw [dist_eq_norm, Real.dist_eq]
        exact le_trans hnorm_eq
          (hF_lim_lip (le_trans hu₂.2 hd0) (le_trans hu₁.2 hd0) j₀ i₀)
      -- Use `isFutureCausalSegment_of_compatible_chart` in chart `B.e`!
      have hseg_lim : IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec c d γ_lim := by
        refine isFutureCausalSegment_of_compatible_chart dev
          (isCompatibleOrientedChart4_of_mem_atlas dev.atlas B.he) hcd
          (fun u hu => (hγ_in_B u hu).1) hx_lim_lip ?_
        obtain ⟨hae_xlim, _⟩ := lipschitzOnWith_spacetimePt4_ftc hcd hx_lim_lip
        filter_upwards [hae_xlim] with u₀ hu₀_d hu₀_ioo
        obtain ⟨hdiff_u₀, _⟩ := hu₀_d hu₀_ioo
        let x_lim : ℝ → SpacetimePt4 := B.e ∘ γ_lim
        let p₀ : SpacetimePt4 := x_lim u₀
        let v₀ : SpacetimePt4 := deriv x_lim u₀
        have hu₀_icc : u₀ ∈ Icc c d := Ioo_subset_Icc_self hu₀_ioo
        have hp₀_src : γ_lim u₀ ∈ B.e.source := (hγ_in_B u₀ hu₀_icc).1
        have hp₀_tgt : p₀ ∈ B.e.target := B.e.map_source hp₀_src
        have hcoord_v₀ : ∀ μ : Fin 4, v₀ μ = deriv (fun s => B.e (γ_lim s) μ) u₀ := by
          intro μ
          let pμ : SpacetimePt4 →L[ℝ] ℝ := EuclideanSpace.proj μ
          exact (pμ.hasFDerivAt.comp_hasDerivAt u₀ hdiff_u₀.hasDerivAt).deriv.symm
        -- 1. Strict positivity `B.timeCovec v₀ ≥ B.c₀ / M_B > 0`, hence `v₀ ≠ 0`!
        have hv₀_tc_pos : B.c₀ / M_B ≤ B.timeCovec v₀ := by
          have hd_tc : HasDerivAt (B.timeCovec ∘ x_lim) (B.timeCovec v₀) u₀ :=
            B.timeCovec.hasFDerivAt.comp_hasDerivAt u₀ hdiff_u₀.hasDerivAt
          have hsl := hd_tc.tendsto_slope_zero_right
          refine le_of_tendsto_of_tendsto tendsto_const_nhds hsl ?_
          change ∀ᶠ h in nhdsWithin (0 : ℝ) (Ioi 0), B.c₀ / M_B ≤ _
          rw [eventually_nhdsWithin_iff]
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (sub_pos.mpr hu₀_ioo.2)] with h hh_b hh_pos
          have hh_lt : h < d - u₀ := by
            have h1 : |h| < d - u₀ := by simpa [Real.dist_eq] using Metric.mem_ball.mp hh_b
            exact (abs_lt.mp h1).2
          have hstep := htc_sub (u₁ := u₀) (u₂ := u₀ + h)
            hu₀_ioo.1.le (by linarith [mem_Ioi.mp hh_pos]) (by linarith [hh_lt])
          rw [show (u₀ + h) - u₀ = h by ring] at hstep
          have hMB_pos : 0 < M_B := lt_of_lt_of_le zero_lt_one hMB_ge1
          have h1 : (B.c₀ / M_B) * h ≤ B.timeCovec (x_lim (u₀ + h)) - B.timeCovec (x_lim u₀) := by
            have hm := mul_le_mul_of_nonneg_left hstep (div_nonneg B.hc₀_pos.le hMB_pos.le)
            have hcancel : (B.c₀ / M_B) * (M_B / B.c₀) = 1 := by
              field_simp [B.hc₀_pos.ne', hMB_pos.ne']
            rwa [← mul_assoc, hcancel, one_mul] at hm
          dsimp only [slope, Function.comp_apply, vsub_eq_sub, smul_eq_mul]
          exact (le_inv_mul_iff₀ (mem_Ioi.mp hh_pos)).mpr (by rw [mul_comm]; exact h1)
        have hv₀_ne : v₀ ≠ 0 := by
          intro h0
          rw [h0, map_zero] at hv₀_tc_pos
          have hpos : 0 < B.c₀ / M_B := div_pos B.hc₀_pos (lt_of_lt_of_le zero_lt_one hMB_ge1)
          linarith
        -- 2. Frozen-point orthogonal projection at `p₀` proves `g(p₀)(v₀, v₀) ≤ 0` and `timePairing < 0`!
        let g4 := dev.gChart B.e
        let T₀ := devUnitTimeVec4 dev B.e p₀
        have hT₀_unit : dotProduct T₀ ((g4 p₀).mulVec T₀) = -1 :=
          (devUnitTimeVec4_props dev).2.1 B.e B.he p₀ hp₀_tgt
        let c_T₀ : ℝ :=
          (Real.sqrt (- dotProduct (dev.timeVec B.e p₀) ((g4 p₀).mulVec (dev.timeVec B.e p₀))))⁻¹
        have hc_T₀_pos : 0 < c_T₀ :=
          inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr (dev.timelike_timeVec B.e B.he p₀ hp₀_tgt)))
        have hT₀_eq : T₀ = c_T₀ • dev.timeVec B.e p₀ := rfl
        obtain ⟨c_p₀, L_orth, hc_p₀_pos, _, hcone_p₀, hquad_p₀⟩ :=
          lorentzian_observer_cone_and_orthProj
            (dev.vacuum_g B.e B.he).lorentzian hp₀_tgt hT₀_unit
        -- Define linear covector `ℓ₀ w := - dotProduct w ((g4 p₀).mulVec T₀)`.
        let ℓ₀_lin : SpacetimePt4 →ₗ[ℝ] ℝ :=
          { toFun := fun w => - dotProduct (fun μ => w μ) ((g4 p₀).mulVec T₀)
            map_add' := fun w₁ w₂ => by
              change - dotProduct ((fun μ => w₁ μ) + (fun μ => w₂ μ)) _ = _
              rw [add_dotProduct]; ring
            map_smul' := fun c w => by
              change - dotProduct (c • (fun μ => w μ)) _ = _
              rw [smul_dotProduct, smul_eq_mul, RingHom.id_apply]; ring }
        let ℓ₀ : SpacetimePt4 →L[ℝ] ℝ := ℓ₀_lin.toContinuousLinearMap
        -- Show `∀ ε > 0, ‖L_orth v₀‖ ≤ ℓ₀ v₀ + ε`, hence `‖L_orth v₀‖ ≤ ℓ₀ v₀`!
        have hL_le_ℓ : ‖L_orth v₀‖ ≤ ℓ₀ v₀ := by
          by_contra hnot_le
          have hgt : ℓ₀ v₀ < ‖L_orth v₀‖ := not_le.mp hnot_le
          let ε : ℝ := (‖L_orth v₀‖ - ℓ₀ v₀) / 2
          have hε_pos : 0 < ε := half_pos (sub_pos.mpr hgt)
          -- By continuity of `g4` and `dev.timeVec B.e` at `p₀`, find `δ_p > 0` inside `B.e.target`
          -- where `|g4(x)(w, w) - g4(p₀)(w, w)| ≤ ε² ‖w‖²` and `g4(x)(w, timeVec x) ≤ 0 ∧ g4(x)(w, w) ≤ 0 ⟹ ℓ₀ w ≥ - (ε / 2) ‖w‖`...
          -- Wait: even cleaner! `T₀` itself is strictly future-timelike at `p₀` (`g4(p₀)(T₀, T₀) = -1 < 0` and
          -- `g4(p₀)(T₀, timeVec p₀) < 0`), so for `x` near `p₀`, the CONSTANT vector `T₀` is future-timelike in `g4 x`,
          -- hence EVERY future-causal `w` at `x` has `- dotProduct w ((g4 x).mulVec T₀) ≥ 0`, and by continuity of `g4 x - g4 p₀`,
          -- `‖L_orth w‖ ≤ ℓ₀ w + ε ‖w‖`!
          have hev_cone_x : ∀ᶠ x in nhds p₀, ∀ w : SpacetimePt4,
              dotProduct (fun μ => w μ) ((g4 x).mulVec (fun μ => w μ)) ≤ 0 →
              dotProduct (fun μ => w μ) ((g4 x).mulVec (dev.timeVec B.e x)) ≤ 0 →
              ‖L_orth w‖ ≤ ℓ₀ w + (ε / 2) * ‖w‖ := by
            by_contra hnot_x
            rw [Filter.not_eventually] at hnot_x
            obtain ⟨r_t, hrt_pos, hrt_sub⟩ := Metric.isOpen_iff.mp B.e.open_target p₀ hp₀_tgt
            have hex_k : ∀ k : ℕ, ∃ x ∈ Metric.ball p₀ (r_t / ((k : ℝ) + 2)),
                ∃ w ∈ Metric.sphere (0 : SpacetimePt4) 1,
                  dotProduct (fun μ => w μ) ((g4 x).mulVec (fun μ => w μ)) ≤ 0 ∧
                  dotProduct (fun μ => w μ) ((g4 x).mulVec (dev.timeVec B.e x)) ≤ 0 ∧
                  ℓ₀ w + (ε / 2) < ‖L_orth w‖ := by
              intro k
              have hb : Metric.ball p₀ (r_t / ((k : ℝ) + 2)) ∈ nhds p₀ :=
                Metric.ball_mem_nhds p₀ (div_pos hrt_pos (by positivity))
              obtain ⟨x, hfx, hxb⟩ := (hnot_x.and_eventually hb).exists
              push Not at hfx
              rcases hfx with ⟨w, hgw, htw, hbad⟩
              have hw_ne : ‖w‖ ≠ 0 := by
                intro h0
                have hw0 : w = 0 := norm_eq_zero.mp h0
                rw [hw0, map_zero, map_zero, norm_zero] at hbad
                linarith
              have hn_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw_ne)
              let w1 : SpacetimePt4 := ‖w‖⁻¹ • w
              have hw1_s : w1 ∈ Metric.sphere (0 : SpacetimePt4) 1 := by
                simp [w1, norm_smul, inv_mul_cancel₀ hw_ne]
              have hfn : (fun μ => w1 μ) = ‖w‖⁻¹ • (fun μ => w μ) := rfl
              refine ⟨x, hxb, w1, hw1_s, ?_, ?_, ?_⟩
              · rw [hfn, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
                  smul_eq_mul, smul_eq_mul]
                exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hn_pos.le)
                  (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hn_pos.le) hgw)
              · rw [hfn, smul_dotProduct, smul_eq_mul]
                exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hn_pos.le) htw
              · dsimp only [w1]
                rw [map_smul, map_smul, norm_smul, smul_eq_mul, Real.norm_eq_abs,
                  abs_of_pos (inv_pos.mpr hn_pos)]
                have hm := mul_lt_mul_of_pos_left hbad (inv_pos.mpr hn_pos)
                rwa [mul_add, ← mul_assoc, mul_comm ‖w‖⁻¹ (ε / 2), mul_assoc,
                  inv_mul_cancel₀ hw_ne, mul_one] at hm
            choose xk hxk_b wk hwk_s hgw_k htw_k hbad_k using hex_k
            have hxk_tend : Tendsto xk atTop (nhds p₀) := by
              rw [Metric.tendsto_atTop]
              intro η hη
              obtain ⟨N, hN⟩ := exists_nat_gt (r_t / η)
              refine ⟨N, fun k hk => lt_trans (Metric.mem_ball.mp (hxk_b k)) ?_⟩
              have h1 : r_t / η < (k : ℝ) + 2 :=
                lt_trans hN (by exact_mod_cast (by omega : N < k + 2))
              exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)).mpr
                (by rw [mul_comm]; exact (div_lt_iff₀ hη).mp h1)
            obtain ⟨w_lim, _, φ_w, hφ_w, hwk_tend⟩ :=
              (isCompact_sphere (0 : SpacetimePt4) 1).tendsto_subseq hwk_s
            have hxk_sub : Tendsto (xk ∘ φ_w) atTop (nhds p₀) :=
              hxk_tend.comp hφ_w.tendsto_atTop
            have hg_lim : dotProduct (fun μ => w_lim μ)
                ((g4 p₀).mulVec (fun μ => w_lim μ)) ≤ 0 := by
              have htq : Tendsto
                  (fun l => dotProduct (fun μ => (wk (φ_w l)) μ)
                    ((g4 (xk (φ_w l))).mulVec (fun μ => (wk (φ_w l)) μ)))
                  atTop (nhds (dotProduct (fun μ => w_lim μ)
                    ((g4 p₀).mulVec (fun μ => w_lim μ)))) := by
                dsimp only [dotProduct, Matrix.mulVec]
                refine tendsto_finsetSum _ fun α _ =>
                  (((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).continuous.tendsto w_lim).comp
                    hwk_tend).mul
                    (tendsto_finsetSum _ fun ν _ =>
                      (((dev.smooth_g B.e B.he α ν).continuousOn.continuousAt
                        (B.e.open_target.mem_nhds hp₀_tgt)).tendsto.comp hxk_sub).mul
                      (((EuclideanSpace.proj ν : SpacetimePt4 →L[ℝ] ℝ).continuous.tendsto w_lim).comp
                        hwk_tend))
              exact le_of_tendsto htq (Eventually.of_forall fun l => hgw_k (φ_w l))
            have htw_lim : dotProduct (fun μ => w_lim μ)
                ((g4 p₀).mulVec (dev.timeVec B.e p₀)) ≤ 0 := by
              have htt : Tendsto
                  (fun l => dotProduct (fun μ => (wk (φ_w l)) μ)
                    ((g4 (xk (φ_w l))).mulVec (dev.timeVec B.e (xk (φ_w l)))))
                  atTop (nhds (dotProduct (fun μ => w_lim μ)
                    ((g4 p₀).mulVec (dev.timeVec B.e p₀)))) := by
                dsimp only [dotProduct, Matrix.mulVec]
                refine tendsto_finsetSum _ fun α _ =>
                  (((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).continuous.tendsto w_lim).comp
                    hwk_tend).mul
                    (tendsto_finsetSum _ fun ν _ =>
                      (((dev.smooth_g B.e B.he α ν).continuousOn.continuousAt
                        (B.e.open_target.mem_nhds hp₀_tgt)).tendsto.comp hxk_sub).mul
                      (((dev.smooth_timeVec B.e B.he ν).continuousOn.continuousAt
                        (B.e.open_target.mem_nhds hp₀_tgt)).tendsto.comp hxk_sub))
              exact le_of_tendsto htt (Eventually.of_forall fun l => htw_k (φ_w l))
            have hT₀_w : dotProduct (fun μ => w_lim μ) ((g4 p₀).mulVec T₀) ≤ 0 := by
              rw [hT₀_eq, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
              exact mul_nonpos_of_nonneg_of_nonpos hc_T₀_pos.le htw_lim
            have hℓ_nn : 0 ≤ ℓ₀ w_lim := neg_nonneg.mpr hT₀_w
            have hL_sq := hquad_p₀ w_lim
            -- `hquad_p₀ w_lim : ‖L_orth w_lim‖ ^ 2 ≤ (- dotProduct w_lim (g4 p₀ *ᵥ T₀)) ^ 2` when `hg_lim`!
            -- Wait: let's check `hquad_p₀` from `lorentzian_observer_cone_and_orthProj`:
            -- `‖L_orth w_lim‖ ^ 2 = g4 p₀(w_lim, w_lim) + (dotProduct w_lim (g4 p₀ *ᵥ T₀)) ^ 2` (or `≤ (ℓ₀ w_lim)^2`!)
            have hL_le_lim : ‖L_orth w_lim‖ ≤ ℓ₀ w_lim := by
              have hsq : ‖L_orth w_lim‖ ^ 2 ≤ (ℓ₀ w_lim) ^ 2 := by
                change ‖L_orth w_lim‖ ^ 2 ≤ (- dotProduct (fun μ => w_lim μ) ((g4 p₀).mulVec T₀)) ^ 2
                nlinarith [hL_sq, hg_lim]
              nlinarith [hsq, norm_nonneg (L_orth w_lim), hℓ_nn]
            have hbad_lim : ℓ₀ w_lim + ε / 2 ≤ ‖L_orth w_lim‖ :=
              le_of_tendsto_of_tendsto
                (((ℓ₀.continuous.tendsto w_lim).comp hwk_tend).add tendsto_const_nhds)
                (((L_orth.continuous.tendsto w_lim).comp hwk_tend).norm)
                (Eventually.of_forall fun l => (hbad_k (φ_w l)).le)
            linarith
          obtain ⟨δ_cone, hδcone_pos, hδcone_prop⟩ := Metric.eventually_nhds_iff.mp hev_cone_x
          -- Pick small `h > 0` with `u₀ + h ≤ d` and `x_lim '' Icc u₀ (u₀ + h) ⊆ Metric.ball p₀ (δ_cone / 2)`
          -- andslope of `x_lim` at `u₀ + h` within `ε / (4 * (‖L_orth‖ + ‖ℓ₀‖ + 1))` of `v₀`!
          have hsl_x := hdiff_u₀.hasDerivAt.tendsto_slope_zero_right
          let η_sl : ℝ := (ε / 4) / (‖L_orth‖ + ‖ℓ₀‖ + 1)
          have hηsl_pos : 0 < η_sl := div_pos (by positivity) (by positivity)
          have hev_h : ∀ᶠ h in nhdsWithin (0 : ℝ) (Ioi 0),
              u₀ + h < d ∧
              h < δ_cone / 2 ∧
              ‖h⁻¹ • (x_lim (u₀ + h) - x_lim u₀) - v₀‖ < η_sl := by
            have h1 : ∀ᶠ h in nhdsWithin (0 : ℝ) (Ioi 0), u₀ + h < d := by
              rw [eventually_nhdsWithin_iff]
              filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (sub_pos.mpr hu₀_ioo.2)] with h hb _
              have ha : |h| < d - u₀ := by simpa [Real.dist_eq] using Metric.mem_ball.mp hb
              linarith [(abs_lt.mp ha).2]
            have h2 : ∀ᶠ h in nhdsWithin (0 : ℝ) (Ioi 0), h < δ_cone / 2 := by
              rw [eventually_nhdsWithin_iff]
              filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hδcone_pos)] with h hb _
              have ha : |h| < δ_cone / 2 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hb
              exact (abs_lt.mp ha).2
            have h3 : ∀ᶠ h in nhdsWithin (0 : ℝ) (Ioi 0),
                ‖h⁻¹ • (x_lim (u₀ + h) - x_lim u₀) - v₀‖ < η_sl := by
              have ht := Metric.tendsto_nhds.mp hsl_x η_sl hηsl_pos
              filter_upwards [ht] with h hh
              simpa only [dist_eq_norm, slope_def_module] using hh
            filter_upwards [h1, h2, h3] with h ha1 ha2 ha3
            exact ⟨ha1, ha2, ha3⟩
          obtain ⟨h, ⟨hh_lt_d, hh_lt_δ, hh_sl⟩, hh_pos⟩ :=
            (hev_h.and self_mem_nhdsWithin).exists
          have hh0 : 0 < h := mem_Ioi.mp hh_pos
          have hu₀_le_h : u₀ ≤ u₀ + h := le_add_of_nonneg_right hh0.le
          let Ω_p0' : Set M :=
            B.e.source ∩ B.e ⁻¹' (Metric.ball B.x₀ (B.r / 2) ∩ Metric.ball p₀ δ_cone)
          have hΩp0'_open : IsOpen Ω_p0' :=
            B.e.continuousOn.isOpen_inter_preimage B.e.open_source
              (Metric.isOpen_ball.inter Metric.isOpen_ball)
          have hsub_p0' : γ_lim '' Icc u₀ (u₀ + h) ⊆ Ω_p0' := by
            rintro _ ⟨u, hu, rfl⟩
            have hu_cd : u ∈ Icc c d := ⟨le_trans hu₀_ioo.1.le hu.1, le_trans hu.2 hh_lt_d.le⟩
            have h_half := hsub_Ω ⟨u, hu_cd, rfl⟩
            refine ⟨h_half.1, h_half.2, Metric.mem_ball.mpr ?_⟩
            have hlip1 := hx_lim_lip.dist_le_mul u hu_cd u₀ hu₀_icc
            simp only [NNReal.coe_one, one_mul] at hlip1
            have hud : dist u u₀ ≤ h := by
              rw [Real.dist_eq, abs_le]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
            exact lt_of_le_of_lt (le_trans hlip1 hud)
              (lt_trans hh_lt_δ (half_lt_self hδcone_pos))
          have hev_p0 := hcapture_open (c := u₀) (d := u₀ + h)
            (by linarith [hh0]) (le_trans hh_lt_d.le hd0) hΩp0'_open hsub_p0'
          -- Integrate `‖L_orth (x_r' u)‖ ≤ ℓ₀ (x_r' u) + (ε / 2) * aux.auxSpeed (γ_rep (Δ r)) u` over `u₀..(u₀ + h)`!
          have hbound_h : ‖L_orth (x_lim (u₀ + h) - x_lim u₀)‖ ≤
              ℓ₀ (x_lim (u₀ + h) - x_lim u₀) + (ε / 2) * h := by
            have ht_lhs : Tendsto
                (fun r => ‖L_orth (B.e (γ_hat (Δ r) (u₀ + h)) - B.e (γ_hat (Δ r) u₀))‖)
                atTop (nhds ‖L_orth (x_lim (u₀ + h) - x_lim u₀)‖) := by
              have he1 : Tendsto (fun r => B.e (γ_hat (Δ r) u₀)) atTop (nhds (x_lim u₀)) :=
                (B.e.continuousOn.continuousAt (B.e.open_source.mem_nhds hp₀_src)).tendsto.comp
                  (hγ_lim_tend (le_trans hu₀_ioo.2.le hd0))
              have he2 : Tendsto (fun r => B.e (γ_hat (Δ r) (u₀ + h))) atTop
                  (nhds (x_lim (u₀ + h))) :=
                (B.e.continuousOn.continuousAt
                  (B.e.open_source.mem_nhds
                    (hγ_in_B (u₀ + h) ⟨le_trans hu₀_ioo.1.le hu₀_le_h, hh_lt_d.le⟩).1)).tendsto.comp
                  (hγ_lim_tend (le_trans hh_lt_d.le hd0))
              exact ((L_orth.continuous.tendsto _).comp (he2.sub he1)).norm
            have ht_rhs : Tendsto
                (fun r => ℓ₀ (B.e (γ_hat (Δ r) (u₀ + h)) - B.e (γ_hat (Δ r) u₀)) + (ε / 2) * h)
                atTop (nhds (ℓ₀ (x_lim (u₀ + h) - x_lim u₀) + (ε / 2) * h)) := by
              have he1 : Tendsto (fun r => B.e (γ_hat (Δ r) u₀)) atTop (nhds (x_lim u₀)) :=
                (B.e.continuousOn.continuousAt (B.e.open_source.mem_nhds hp₀_src)).tendsto.comp
                  (hγ_lim_tend (le_trans hu₀_ioo.2.le hd0))
              have he2 : Tendsto (fun r => B.e (γ_hat (Δ r) (u₀ + h))) atTop
                  (nhds (x_lim (u₀ + h))) :=
                (B.e.continuousOn.continuousAt
                  (B.e.open_source.mem_nhds
                    (hγ_in_B (u₀ + h) ⟨le_trans hu₀_ioo.1.le hu₀_le_h, hh_lt_d.le⟩).1)).tendsto.comp
                  (hγ_lim_tend (le_trans hh_lt_d.le hd0))
              exact ((ℓ₀.continuous.tendsto _).comp (he2.sub he1)).add tendsto_const_nhds
            refine le_of_tendsto_of_tendsto ht_lhs ht_rhs ?_
            filter_upwards [hev_p0] with r ⟨hrL, hr_p0⟩
            have hLu₀ : -L_seq (Δ r) ≤ u₀ := hrL
            have hu₀h_0 : u₀ + h ≤ 0 := le_trans hh_lt_d.le hd0
            rw [hhat_eq hLu₀ (le_trans hu₀_le_h hu₀h_0),
              hhat_eq (le_trans hLu₀ hu₀_le_h) hu₀h_0]
            have hmaps_r : MapsTo (γ_rep (Δ r)) (Icc u₀ (u₀ + h)) B.e.source :=
              fun u hu => (hr_p0 u hu).1
            have hseg_r := (hγ_rep (Δ r)).restrict hLu₀ hu₀_le_h hu₀h_0
            obtain ⟨K_xr, hK_xr⟩ :=
              hseg_r.locally_lipschitz B.e B.he u₀ (u₀ + h) le_rfl hu₀_le_h le_rfl hmaps_r
            obtain ⟨hae_xr, hftc_xr⟩ := lipschitzOnWith_spacetimePt4_ftc hu₀_le_h hK_xr
            -- Notice on `Ω_half`, `χ_aux j₀ i₀ = 1`, so `‖deriv (B.e ∘ γ_rep (Δ r)) u‖ ≤ ‖deriv (F_aux j₀ i₀ ∘ γ_rep (Δ r)) u‖ ≤ auxSpeed`!
            have hae_Lr : ∀ᵐ u : ℝ ∂volume, u ∈ Ioo u₀ (u₀ + h) →
                ‖L_orth (∑ μ : Fin 4, deriv (fun s => B.e (γ_rep (Δ r) s) μ) u • basisE4 μ)‖ ≤
                  (∑ μ : Fin 4, ℓ₀ (basisE4 μ) *
                    deriv (fun s => B.e (γ_rep (Δ r) s) μ) u) +
                  (ε / 2) * aux.auxSpeed (γ_rep (Δ r)) u := by
              filter_upwards [hae_xr, hseg_r.ae_future_causal B.e B.he] with u hdiff hcas hu_ioo
              have hu_icc : u ∈ Icc u₀ (u₀ + h) := Ioo_subset_Icc_self hu_ioo
              obtain ⟨hu_src, hu_b_half, hu_b_δ⟩ := hr_p0 u hu_icc
              obtain ⟨hdiff_x, _⟩ := hdiff hu_ioo
              have hcas_u := hcas hu_ioo hu_src
              have hcoord_x : ∀ μ : Fin 4,
                  (deriv (B.e ∘ γ_rep (Δ r)) u) μ =
                    deriv (fun s => B.e (γ_rep (Δ r) s) μ) u := by
                intro μ
                let pμ : SpacetimePt4 →L[ℝ] ℝ := EuclideanSpace.proj μ
                exact (pμ.hasFDerivAt.comp_hasDerivAt u hdiff_x.hasDerivAt).deriv.symm
              have hvec_sum : deriv (B.e ∘ γ_rep (Δ r)) u =
                  ∑ μ : Fin 4, deriv (fun s => B.e (γ_rep (Δ r) s) μ) u • basisE4 μ := by
                conv_lhs => rw [spacetimePt4_eq_sum_basisE4 (deriv (B.e ∘ γ_rep (Δ r)) u)]
                exact Finset.sum_congr rfl fun μ _ => by rw [hcoord_x μ]
              have hcone_x := hδcone_prop (Metric.mem_ball.mp hu_b_δ)
                (deriv (B.e ∘ γ_rep (Δ r)) u)
                (by simpa only [hcoord_x] using hcas_u.1)
                (by simpa only [hcoord_x] using hcas_u.2.le)
              -- Show `‖deriv (B.e ∘ γ_rep (Δ r)) u‖ ≤ aux.auxSpeed (γ_rep (Δ r)) u`!
              have hnorm_le_spd : ‖deriv (B.e ∘ γ_rep (Δ r)) u‖ ≤
                  aux.auxSpeed (γ_rep (Δ r)) u := by
                -- On `Ioo u₀ (u₀ + h)`, `γ_rep (Δ r) s ∈ Ω_half`, where `χ_aux j₀ i₀ = 1`!
                have hdiff_F0 : DifferentiableAt ℝ (aux.F_aux j₀ i₀ ∘ γ_rep (Δ r)) u := by
                  have hev_comp : (aux.F_aux j₀ i₀ ∘ γ_rep (Δ r)) =ᶠ[nhds u]
                      ((aux.F_aux j₀ i₀ ∘ B.e.symm) ∘ (B.e ∘ γ_rep (Δ r))) := by
                    filter_upwards [Ioo_mem_nhds hu_ioo.1 hu_ioo.2] with s hs
                    dsimp only [Function.comp_apply]
                    rw [B.e.left_inv (hmaps_r (Ioo_subset_Icc_self hs))]
                  have hcd1 : ContDiffOn ℝ (1 : ℕ) (aux.F_aux j₀ i₀ ∘ B.e.symm) B.e.target :=
                    (aux.hF_smooth_chart j₀ i₀ B.e
                      (isCompatibleOrientedChart4_of_mem_atlas dev.atlas B.he)).of_le (by simp)
                  have hdF : DifferentiableAt ℝ (aux.F_aux j₀ i₀ ∘ B.e.symm)
                      (B.e (γ_rep (Δ r) u)) :=
                    (hcd1.differentiableOn (by norm_num)).differentiableAt
                      (B.e.open_target.mem_nhds
                        (hcb_sub_tgt (Metric.ball_subset_closedBall hu_b_half)))
                  exact (hdF.comp u hdiff_x).congr_of_eventuallyEq hev_comp
                have hcoord_F0 : ∀ α : Fin 4,
                    (deriv (aux.F_aux j₀ i₀ ∘ γ_rep (Δ r)) u) ⟨α.val + 1, by omega⟩ =
                      deriv (fun s => B.e (γ_rep (Δ r) s) α) u := by
                  intro α
                  let pα : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ :=
                    EuclideanSpace.proj ⟨α.val + 1, by omega⟩
                  have h1 : deriv (pα ∘ (aux.F_aux j₀ i₀ ∘ γ_rep (Δ r))) u =
                      pα (deriv (aux.F_aux j₀ i₀ ∘ γ_rep (Δ r)) u) :=
                    (pα.hasFDerivAt.comp_hasDerivAt u hdiff_F0.hasDerivAt).deriv
                  have hev_α : (pα ∘ (aux.F_aux j₀ i₀ ∘ γ_rep (Δ r))) =ᶠ[nhds u]
                      fun s => B.e (γ_rep (Δ r) s) α - B.x₀ α := by
                    filter_upwards [Ioo_mem_nhds hu_ioo.1 hu_ioo.2] with s hs
                    obtain ⟨hs_src, hs_bh, _⟩ := hr_p0 s (Ioo_subset_Icc_self hs)
                    have hχs : aux.χ_aux j₀ i₀ (γ_rep (Δ r) s) = 1 :=
                      aux.hχ_one_half j₀ i₀ _ hs_src (le_of_lt (Metric.mem_ball.mp hs_bh))
                    change aux.F_aux j₀ i₀ (γ_rep (Δ r) s) ⟨α.val + 1, by omega⟩ = _
                    rw [aux.hF_chart_coord j₀ i₀ _ α hs_src, hχs, one_mul]
                  change pα (deriv (aux.F_aux j₀ i₀ ∘ γ_rep (Δ r)) u) = _
                  rw [← h1, hev_α.deriv_eq, deriv_sub_const]
                have hnorm_le_F0 : ‖deriv (B.e ∘ γ_rep (Δ r)) u‖ ≤
                    ‖deriv (aux.F_aux j₀ i₀ ∘ γ_rep (Δ r)) u‖ := by
                  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
                  refine Real.sqrt_le_sqrt ?_
                  have hsq_eq : ∀ α : Fin 4,
                      ‖(deriv (B.e ∘ γ_rep (Δ r)) u) α‖ ^ 2 =
                        ‖(deriv (aux.F_aux j₀ i₀ ∘ γ_rep (Δ r)) u)
                          ⟨α.val + 1, by omega⟩‖ ^ 2 := by
                    intro α; rw [hcoord_x α, hcoord_F0 α]
                  simp_rw [hsq_eq]
                  rw [Fin.sum_univ_four, Fin.sum_univ_five]
                  let w5 := deriv (aux.F_aux j₀ i₀ ∘ γ_rep (Δ r)) u
                  change ‖w5 1‖ ^ 2 + ‖w5 2‖ ^ 2 + ‖w5 3‖ ^ 2 + ‖w5 4‖ ^ 2 ≤
                    ‖w5 0‖ ^ 2 + ‖w5 1‖ ^ 2 + ‖w5 2‖ ^ 2 + ‖w5 3‖ ^ 2 + ‖w5 4‖ ^ 2
                  linarith [sq_nonneg ‖w5 0‖]
                -- And `j₀ < J_p + 2` (or `j₀ < max (J_p + 2) (j₀ + 2)` via `auxSpeed_eq_finsetSum`!):
                -- Notice `γ_rep (Δ r) u ∈ K_exh (J_p + 1)`, and also if we take `J_m := max J_B j₀`,
                -- wait: does `γ_rep (Δ r) u ∈ interior (K_exh (max J_B j₀ + 1))`? YES, because `J_B ≤ max J_B j₀`!
                have hmem_max : γ_rep (Δ r) u ∈ interior (aux.K_exh (max J_B j₀ + 1)) := by
                  have hpt_K : γ_rep (Δ r) u ∈ K_half :=
                    ⟨B.e (γ_rep (Δ r) u), Metric.ball_subset_closedBall hu_b_half,
                      B.e.left_inv hu_src⟩
                  exact interior_mono
                    (aux.K_exh_mono (Nat.add_le_add_right (le_max_left J_B j₀) 1))
                    (hJB_cov hpt_K)
                have hspd_m := aux.auxSpeed_eq_finsetSum_of_continuousAt
                  (hseg_r.continuousOn.continuousAt (Icc_mem_nhds hu_ioo.1 hu_ioo.2))
                  hmem_max
                rw [hspd_m]
                have h1 : ‖deriv (aux.F_aux j₀ i₀ ∘ γ_rep (Δ r)) u‖ ≤
                    ∑ i' : Fin (aux.numBalls j₀),
                      ‖deriv (aux.F_aux j₀ i' ∘ γ_rep (Δ r)) u‖ :=
                  Finset.single_le_sum
                    (f := fun i' => ‖deriv (aux.F_aux j₀ i' ∘ γ_rep (Δ r)) u‖)
                    (fun _ _ => norm_nonneg _) (Finset.mem_univ i₀)
                have hj₀_mem : j₀ ∈ Finset.range (max J_B j₀ + 2) :=
                  Finset.mem_range.mpr (lt_of_le_of_lt (le_max_right J_B j₀) (by omega))
                have h2 : (∑ i' : Fin (aux.numBalls j₀),
                    ‖deriv (aux.F_aux j₀ i' ∘ γ_rep (Δ r)) u‖) ≤
                    ∑ j' ∈ Finset.range (max J_B j₀ + 2),
                      ∑ i' : Fin (aux.numBalls j'),
                        ‖deriv (aux.F_aux j' i' ∘ γ_rep (Δ r)) u‖ :=
                  Finset.single_le_sum
                    (f := fun j' => ∑ i' : Fin (aux.numBalls j'),
                      ‖deriv (aux.F_aux j' i' ∘ γ_rep (Δ r)) u‖)
                    (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hj₀_mem
                exact le_trans hnorm_le_F0 (le_trans h1 h2)
              rw [← hvec_sum]
              have hℓ_sum : ℓ₀ (deriv (B.e ∘ γ_rep (Δ r)) u) =
                  ∑ μ : Fin 4, ℓ₀ (basisE4 μ) *
                    deriv (fun s => B.e (γ_rep (Δ r) s) μ) u := by
                rw [hvec_sum, map_sum]
                refine Finset.sum_congr rfl fun μ _ => ?_
                rw [map_smul, smul_eq_mul, mul_comm]
              rw [← hℓ_sum]
              linarith [hcone_x, mul_le_mul_of_nonneg_left hnorm_le_spd (by positivity : 0 ≤ ε / 2)]
            -- Integrate `L_orth(...)` vs `ℓ₀(...) + (ε/2) * auxSpeed` over `u₀..(u₀ + h)`.
            dsimp only [Function.comp_apply] at hftc_xr
            let vec_drv : ℝ → SpacetimePt4 := fun u =>
              L_orth (∑ μ : Fin 4, deriv (fun s => B.e (γ_rep (Δ r) s) μ) u • basisE4 μ)
            have hvec_int : IntervalIntegrable vec_drv volume u₀ (u₀ + h) := by
              have hsum_eq : vec_drv = fun u =>
                  ∑ μ : Fin 4, deriv (fun s => B.e (γ_rep (Δ r) s) μ) u • L_orth (basisE4 μ) := by
                ext u k; dsimp only [vec_drv]; rw [map_sum]
                simp only [map_smul]
              rw [hsum_eq]
              exact intervalIntegrable_finsetSum_fn Finset.univ fun μ _ =>
                ⟨((hftc_xr μ).1).1.smul_const (L_orth (basisE4 μ)),
                 ((hftc_xr μ).1).2.smul_const (L_orth (basisE4 μ))⟩
            have hvec_ftc : (∫ u in u₀..(u₀ + h), vec_drv u) =
                L_orth (B.e (γ_rep (Δ r) (u₀ + h)) - B.e (γ_rep (Δ r) u₀)) := by
              have hsum_eq : (∫ u in u₀..(u₀ + h), vec_drv u) =
                  ∫ u in u₀..(u₀ + h),
                    ∑ μ : Fin 4, deriv (fun s => B.e (γ_rep (Δ r) s) μ) u • L_orth (basisE4 μ) := by
                refine intervalIntegral.integral_congr fun u _ => ?_
                ext k; dsimp only [vec_drv]; rw [map_sum]; simp only [map_smul]
              rw [hsum_eq, intervalIntegral.integral_finsetSum fun μ _ =>
                ⟨((hftc_xr μ).1).1.smul_const (L_orth (basisE4 μ)),
                 ((hftc_xr μ).1).2.smul_const (L_orth (basisE4 μ))⟩]
              have hrhs : L_orth (B.e (γ_rep (Δ r) (u₀ + h)) - B.e (γ_rep (Δ r) u₀)) =
                  ∑ μ : Fin 4,
                    (B.e (γ_rep (Δ r) (u₀ + h)) μ - B.e (γ_rep (Δ r) u₀) μ) •
                      L_orth (basisE4 μ) := by
                conv_lhs =>
                  rw [spacetimePt4_eq_sum_basisE4
                    (B.e (γ_rep (Δ r) (u₀ + h)) - B.e (γ_rep (Δ r) u₀))]
                rw [map_sum]
                refine Finset.sum_congr rfl fun μ _ => by rw [map_smul, PiLp.sub_apply]
              rw [hrhs]
              refine Finset.sum_congr rfl fun μ _ => ?_
              let Lμ : ℝ →L[ℝ] SpacetimePt4 :=
                ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (L_orth (basisE4 μ))
              have hLμ : (∫ u in u₀..(u₀ + h),
                  deriv (fun s => B.e (γ_rep (Δ r) s) μ) u • L_orth (basisE4 μ)) =
                Lμ (∫ u in u₀..(u₀ + h), deriv (fun s => B.e (γ_rep (Δ r) s) μ) u) :=
                Lμ.intervalIntegral_comp_comm (hftc_xr μ).1
              rw [hLμ, (hftc_xr μ).2]
              simp [Lμ]
            have hℓ_int : IntervalIntegrable
                (fun u => ∑ μ : Fin 4, ℓ₀ (basisE4 μ) *
                  deriv (fun s => B.e (γ_rep (Δ r) s) μ) u) volume u₀ (u₀ + h) :=
              intervalIntegrable_finsetSum_fn Finset.univ fun μ _ =>
                (hftc_xr μ).1.const_mul (ℓ₀ (basisE4 μ))
            have hℓ_ftc : (∫ u in u₀..(u₀ + h), ∑ μ : Fin 4, ℓ₀ (basisE4 μ) *
                  deriv (fun s => B.e (γ_rep (Δ r) s) μ) u) =
                ℓ₀ (B.e (γ_rep (Δ r) (u₀ + h)) - B.e (γ_rep (Δ r) u₀)) := by
              rw [intervalIntegral.integral_finsetSum fun μ _ =>
                (hftc_xr μ).1.const_mul (ℓ₀ (basisE4 μ))]
              conv_rhs =>
                rw [spacetimePt4_eq_sum_basisE4
                  (B.e (γ_rep (Δ r) (u₀ + h)) - B.e (γ_rep (Δ r) u₀)), map_sum]
              refine Finset.sum_congr rfl fun μ _ => ?_
              rw [intervalIntegral.integral_const_mul, (hftc_xr μ).2,
                map_smul, smul_eq_mul, PiLp.sub_apply, mul_comm]
            have hspd_r_int := (aux.causalSegment_aux_props hseg_r).2.1
            calc ‖L_orth (B.e (γ_rep (Δ r) (u₀ + h)) - B.e (γ_rep (Δ r) u₀))‖
                = ‖∫ u in u₀..(u₀ + h), vec_drv u‖ := by rw [← hvec_ftc]
              _ ≤ ∫ u in u₀..(u₀ + h), ‖vec_drv u‖ :=
                  intervalIntegral.norm_integral_le_integral_norm hu₀_le_h
              _ ≤ ∫ u in u₀..(u₀ + h),
                    ((∑ μ : Fin 4, ℓ₀ (basisE4 μ) *
                      deriv (fun s => B.e (γ_rep (Δ r) s) μ) u) +
                    (ε / 2) * aux.auxSpeed (γ_rep (Δ r)) u) := by
                  refine intervalIntegral.integral_mono_ae_restrict hu₀_le_h
                    hvec_int.norm (hℓ_int.add (hspd_r_int.const_mul (ε / 2))) ?_
                  change ∀ᵐ u : ℝ ∂(volume.restrict (Icc u₀ (u₀ + h))), _ ≤ _
                  rw [ae_restrict_iff' measurableSet_Icc]
                  have hne1 : ∀ᵐ u : ℝ ∂volume, u ≠ u₀ := by simp [ae_iff, measure_singleton]
                  have hne2 : ∀ᵐ u : ℝ ∂volume, u ≠ u₀ + h := by simp [ae_iff, measure_singleton]
                  filter_upwards [hae_Lr, hne1, hne2] with u hu h1 h2 hu_icc
                  exact hu ⟨lt_of_le_of_ne hu_icc.1 (Ne.symm h1), lt_of_le_of_ne hu_icc.2 h2⟩
              _ = ℓ₀ (B.e (γ_rep (Δ r) (u₀ + h)) - B.e (γ_rep (Δ r) u₀)) +
                    (ε / 2) * aux.auxLength u₀ (u₀ + h) (γ_rep (Δ r)) := by
                  rw [intervalIntegral.integral_add hℓ_int (hspd_r_int.const_mul (ε / 2)),
                    hℓ_ftc, intervalIntegral.integral_const_mul]
                  rfl
              _ ≤ ℓ₀ (B.e (γ_rep (Δ r) (u₀ + h)) - B.e (γ_rep (Δ r) u₀)) + (ε / 2) * h := by
                  have hlen_h := (hrep_len (Δ r) u₀ (u₀ + h) hLu₀ hu₀_le_h hu₀h_0).1
                  rw [show (u₀ + h) - u₀ = h by ring] at hlen_h
                  linarith [mul_le_mul_of_nonneg_left hlen_h (by positivity : 0 ≤ ε / 2)]
          -- Divide `hbound_h` by `h > 0` and compare with `v₀` via `hh_sl`!
          let sl : SpacetimePt4 := h⁻¹ • (x_lim (u₀ + h) - x_lim u₀)
          have hsl_bound : ‖L_orth sl‖ ≤ ℓ₀ sl + ε / 2 := by
            dsimp only [sl]
            rw [map_smul, map_smul, norm_smul, smul_eq_mul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hh0)]
            have hm := mul_le_mul_of_nonneg_left hbound_h (inv_pos.mpr hh0).le
            rwa [mul_add, ← mul_assoc, mul_comm h⁻¹ (ε / 2), mul_assoc,
              inv_mul_cancel₀ hh0.ne', mul_one] at hm
          have hL_diff : ‖L_orth v₀‖ - ‖L_orth sl‖ ≤ ‖L_orth‖ * η_sl := by
            calc ‖L_orth v₀‖ - ‖L_orth sl‖
                ≤ ‖L_orth (v₀ - sl)‖ := by
                  rw [map_sub]; exact norm_sub_norm_le (L_orth v₀) (L_orth sl)
              _ ≤ ‖L_orth‖ * ‖v₀ - sl‖ := L_orth.le_opNorm _
              _ ≤ ‖L_orth‖ * η_sl :=
                  mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hh_sl.le) (norm_nonneg _)
          have hℓ_diff : ℓ₀ sl - ℓ₀ v₀ ≤ ‖ℓ₀‖ * η_sl := by
            calc ℓ₀ sl - ℓ₀ v₀
                ≤ |ℓ₀ (sl - v₀)| := by rw [map_sub]; exact le_abs_self _
              _ ≤ ‖ℓ₀‖ * ‖sl - v₀‖ := ℓ₀.le_opNorm _
              _ ≤ ‖ℓ₀‖ * η_sl := mul_le_mul_of_nonneg_left hh_sl.le (norm_nonneg _)
          have hsum_err : (‖L_orth‖ + ‖ℓ₀‖) * η_sl < ε / 4 := by
            dsimp only [η_sl]
            have hden_pos : 0 < ‖L_orth‖ + ‖ℓ₀‖ + 1 := by positivity
            calc (‖L_orth‖ + ‖ℓ₀‖) * ((ε / 4) / (‖L_orth‖ + ‖ℓ₀‖ + 1))
                = (ε / 4) * ((‖L_orth‖ + ‖ℓ₀‖) / (‖L_orth‖ + ‖ℓ₀‖ + 1)) := by ring
              _ < (ε / 4) * 1 := mul_lt_mul_of_pos_left
                  ((div_lt_one hden_pos).mpr (by linarith)) (by positivity)
              _ = ε / 4 := mul_one _
          have hfinal : ‖L_orth v₀‖ < ℓ₀ v₀ + 3 * ε / 4 := by
            linarith [hsl_bound, hL_diff, hℓ_diff, hsum_err]
          dsimp only [ε] at hfinal
          linarith
        -- From `‖L_orth v₀‖ ≤ ℓ₀ v₀`, deduce `g4(p₀)(v₀, v₀) ≤ 0` and `timePairing < 0`!
        have hℓ_v₀_nn : 0 ≤ ℓ₀ v₀ := le_trans (norm_nonneg _) hL_le_ℓ
        have hgv₀_le : dotProduct (fun μ => v₀ μ) ((g4 p₀).mulVec (fun μ => v₀ μ)) ≤ 0 := by
          have hsq : ‖L_orth v₀‖ ^ 2 ≤ (ℓ₀ v₀) ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (L_orth v₀)]) hL_le_ℓ
          have hq := hquad_p₀ v₀
          change ‖L_orth v₀‖ ^ 2 ≤ (- dotProduct (fun μ => v₀ μ) ((g4 p₀).mulVec T₀)) ^ 2 at hsq
          dsimp only [g4] at hsq ⊢
          nlinarith [hq, hsq]
        have hT₀_v₀_le : dotProduct (fun μ => v₀ μ) ((g4 p₀).mulVec T₀) ≤ 0 := by
          change 0 ≤ - dotProduct (fun μ => v₀ μ) ((g4 p₀).mulVec T₀) at hℓ_v₀_nn
          linarith
        have hℓ_pos : 0 < - dotProduct (fun μ => v₀ μ) ((g4 p₀).mulVec T₀) :=
          lt_of_lt_of_le (mul_pos hc_p₀_pos (norm_pos_iff.mpr hv₀_ne))
            (hcone_p₀ v₀ hgv₀_le hT₀_v₀_le)
        have htp_v₀_neg : dotProduct (fun μ => v₀ μ)
            ((g4 p₀).mulVec (dev.timeVec B.e p₀)) < 0 := by
          rw [hT₀_eq, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] at hℓ_pos
          by_contra hnot_neg
          have hnn : 0 ≤ dotProduct (fun μ => v₀ μ) ((g4 p₀).mulVec (dev.timeVec B.e p₀)) :=
            not_lt.mp hnot_neg
          have hprod_nn : 0 ≤ c_T₀ * dotProduct (fun μ => v₀ μ)
              ((g4 p₀).mulVec (dev.timeVec B.e p₀)) :=
            mul_nonneg hc_T₀_pos.le hnn
          linarith
        -- Convert `g4 p₀` and `dev.timeVec B.e p₀` to `dev.pullbackMetric B.e.symm` and `dev.pullbackTimePairing B.e.symm`!
        have hpm_eq := pullbackMetric_eq_chart_pullback dev
          (isCompatibleOrientedChart4_of_mem_atlas dev.atlas B.he) B.e.open_target Subset.rfl
          (fun _ _ => rfl) hp₀_tgt B.he
          (by dsimp only [p₀, x_lim, Function.comp_apply]; rw [B.e.left_inv hp₀_src]; exact hp₀_src)
        have hpt_eq := pullbackTimePairing_eq_chart_pullback dev
          (isCompatibleOrientedChart4_of_mem_atlas dev.atlas B.he) B.e.open_target Subset.rfl
          (fun _ _ => rfl) hp₀_tgt B.he
          (by dsimp only [p₀, x_lim, Function.comp_apply]; rw [B.e.left_inv hp₀_src]; exact hp₀_src)
          (fun μ => v₀ μ)
        have hid_ev : (B.e ∘ B.e.symm) =ᶠ[nhds p₀] id := by
          filter_upwards [B.e.open_target.mem_nhds hp₀_tgt] with y hy using B.e.right_inv hy
        have hjac_one : jacMatrix4 (B.e ∘ B.e.symm) p₀ = 1 := by
          ext μ α
          dsimp only [jacMatrix4, Matrix.of_apply, pderivE4]
          have hid_μ : (fun y : SpacetimePt4 => (B.e ∘ B.e.symm) y μ) =ᶠ[nhds p₀]
              fun y : SpacetimePt4 => y μ := hid_ev.fun_comp fun q => q μ
          rw [hid_μ.fderiv_eq]
          let pμ : SpacetimePt4 →L[ℝ] ℝ := EuclideanSpace.proj μ
          change fderiv ℝ pμ p₀ (basisE4 α) = (1 : Matrix (Fin 4) (Fin 4) ℝ) μ α
          rw [pμ.fderiv]
          simp [pμ, basisE4, Matrix.one_apply]
        have hp₀_self : B.e (B.e.symm p₀) = p₀ := B.e.right_inv hp₀_tgt
        have hpm_g4 : dev.pullbackMetric B.e.symm p₀ = g4 p₀ := by
          rw [hpm_eq, pullbackSym2Field4_eq_matrix_mul, hjac_one, Matrix.transpose_one,
            Matrix.one_mul, Matrix.mul_one]
          simp only [Function.comp_apply, hp₀_self]; rfl
        have hpt_g4 : dev.pullbackTimePairing B.e.symm p₀ (fun μ => v₀ μ) =
            dotProduct (fun μ => v₀ μ) ((g4 p₀).mulVec (dev.timeVec B.e p₀)) := by
          rw [hpt_eq, hjac_one, Matrix.one_mulVec, hp₀_self]
        dsimp only
        have hv_eq : (fun α : Fin 4 => deriv (fun r => B.e (γ_lim r) α) u₀) =
            fun μ : Fin 4 => v₀ μ := by ext α; exact (hcoord_v₀ α).symm
        rw [hv_eq]
        change dotProduct (fun μ => v₀ μ) ((dev.pullbackMetric B.e.symm p₀).mulVec (fun μ => v₀ μ)) ≤ 0 ∧
          dev.pullbackTimePairing B.e.symm p₀ (fun μ => v₀ μ) < 0
        rw [hpm_g4, hpt_g4]
        exact ⟨hgv₀_le, htp_v₀_neg⟩
      exact ⟨hseg_lim, htc_sub le_rfl hcd le_rfl⟩
    choose M_B hMB_ge1 hMB_prop using hlocal_good
    -- Step 5: Global `IsFutureCausalSegmentAtlas4` of `γ_lim` on every `[a₀, b₀] ⊆ (-∞, 0]` by finite subdivision,
    -- and past-inextendibility `∀ p, ¬ Tendsto γ_lim atBot (nhds p)`.
    have hγ_lim_seg : ∀ {a₀ b₀ : ℝ}, a₀ ≤ b₀ → b₀ ≤ 0 →
        IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec a₀ b₀ γ_lim := by
      intro a₀ b₀ ha₀b₀ hb₀0
      -- Cover `Icc a₀ b₀` by open intervals mapped into quarter-balls of `aux.ball j i`.
      have hloc_int : ∀ t : Icc a₀ b₀, ∃ δ > 0, ∃ (j₀ : ℕ) (i₀ : Fin (aux.numBalls j₀)),
          ∀ u ∈ Metric.ball t.1 δ ∩ Icc a₀ b₀,
            γ_lim u ∈ (aux.ball j₀ i₀).e.source ∧
            dist ((aux.ball j₀ i₀).e (γ_lim u)) (aux.ball j₀ i₀).x₀ < (aux.ball j₀ i₀).r / 4 := by
        intro t
        obtain ⟨j₀, i₀, _, hp_src, hdist⟩ := aux.exists_first_shell_ball (γ_lim t.1)
        let B := aux.ball j₀ i₀
        let W_B : Set M := B.e.source ∩ B.e ⁻¹' Metric.ball B.x₀ (B.r / 4)
        have hWB_open : IsOpen W_B :=
          B.e.continuousOn.isOpen_inter_preimage B.e.open_source Metric.isOpen_ball
        have ht_WB : γ_lim t.1 ∈ W_B := ⟨hp_src, Metric.mem_ball.mpr hdist⟩
        have hnhds : Icc a₀ b₀ ∩ γ_lim ⁻¹' W_B ∈ nhdsWithin t.1 (Icc a₀ b₀) :=
          inter_mem self_mem_nhdsWithin
            (((hγ_lim_cont.mono fun u hu => le_trans hu.2 hb₀0) t.1 t.2).eventually
              (hWB_open.mem_nhds ht_WB))
        rw [Metric.mem_nhdsWithin_iff] at hnhds
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := hnhds
        refine ⟨δ, hδ_pos, j₀, i₀, fun u hu => ?_⟩
        have hm := (hδ_sub hu).2
        exact ⟨hm.1, Metric.mem_ball.mp hm.2⟩
      choose δ_t hδt_pos j_t i_t hjt_prop using hloc_int
      have hcov : Icc a₀ b₀ ⊆ ⋃ t : Icc a₀ b₀, Metric.ball t.1 (δ_t t / 2) :=
        fun s hs => mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (half_pos (hδt_pos ⟨s, hs⟩))⟩
      obtain ⟨F_t, hF_t⟩ :=
        isCompact_Icc.elim_finite_subcover (fun t : Icc a₀ b₀ => Metric.ball t.1 (δ_t t / 2))
          (fun _ => Metric.isOpen_ball) hcov
      let δ_min : ℝ := F_t.inf' (by
        rcases nonempty_Icc.mpr ha₀b₀ with ⟨s₀, hs₀⟩
        obtain ⟨t₀, ht₀⟩ := mem_iUnion₂.mp (hF_t hs₀)
        exact ⟨t₀, ht₀.1⟩) (fun t => δ_t t / 2)
      have hδmin_pos : 0 < δ_min :=
        (Finset.lt_inf'_iff _).mpr fun t _ => half_pos (hδt_pos t)
      obtain ⟨N, hN⟩ := exists_nat_gt ((b₀ - a₀) / δ_min)
      let σ : ℕ → ℝ := fun k => a₀ + ((k : ℝ) / ((N + 1 : ℕ) : ℝ)) * (b₀ - a₀)
      have hσ_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → σ k₁ ≤ σ k₂ := fun {k₁ k₂} hk => by
        dsimp only [σ]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr ha₀b₀))
        exact div_le_div_of_nonneg_right (by exact_mod_cast hk) (by positivity)
      have hσ0 : σ 0 = a₀ := by simp [σ]
      have hσN : σ (N + 1) = b₀ := by
        dsimp only [σ]
        rw [div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)), one_mul, add_sub_cancel]
      have hσ_in : ∀ k ≤ N + 1, σ k ∈ Icc a₀ b₀ := fun k hk =>
        ⟨hσ0 ▸ hσ_mono (Nat.zero_le k), hσN ▸ hσ_mono hk⟩
      have hpiece : ∀ k < N + 1,
          IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec
            (σ k) (σ (k + 1)) γ_lim := by
        intro k hk
        have hkm := hσ_in k (le_of_lt hk)
        obtain ⟨t, htF, hσk_b⟩ := mem_iUnion₂.mp (hF_t hkm)
        have hlen_step : σ (k + 1) - σ k < δ_min := by
          have hdiff : σ (k + 1) - σ k = (b₀ - a₀) / (N + 1 : ℕ) := by
            dsimp only [σ]; push_cast; ring
          rw [hdiff, div_lt_iff₀ (by positivity : (0 : ℝ) < (N + 1 : ℕ))]
          have hlt1 : (b₀ - a₀) / δ_min < (N + 1 : ℕ) :=
            lt_trans hN (by exact_mod_cast Nat.lt_succ_self N)
          linarith [(div_lt_iff₀ hδmin_pos).mp hlt1]
        have hδ_le : δ_min ≤ δ_t t / 2 := Finset.inf'_le _ htF
        refine (hMB_prop (j_t t) (i_t t) (hσ_mono (Nat.le_succ k))
          (le_trans (hσ_in (k + 1) hk).2 hb₀0) fun u hu => ?_).1
        apply hjt_prop t u
        refine ⟨Metric.mem_ball.mpr ?_, ⟨le_trans hkm.1 hu.1, le_trans hu.2 (hσ_in (k + 1) hk).2⟩⟩
        calc dist u t.1
            ≤ dist u (σ k) + dist (σ k) t.1 := dist_triangle _ _ _
          _ < δ_min + δ_t t / 2 := by
              have hdu : dist u (σ k) ≤ σ (k + 1) - σ k := by
                rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
                linarith [hu.2]
              exact add_lt_add (lt_of_le_of_lt hdu hlen_step) (Metric.mem_ball.mp hσk_b)
          _ ≤ δ_t t := by linarith [hδ_le]
      -- Concatenate `hpiece 0, ..., hpiece N` inductively!
      have hcat_k : ∀ k ≤ N + 1,
          IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec (σ 0) (σ k) γ_lim := by
        intro k hk
        induction k with
        | zero =>
            refine {
              le_ab := le_rfl
              continuousOn := by rw [Icc_self]; exact continuousOn_singleton γ_lim (σ 0)
              locally_lipschitz := fun _ _ s₁ s₂ hs₁ hs₁₂ hs₂ _ => by
                have h1 : s₁ = σ 0 := le_antisymm (le_trans hs₁₂ hs₂) hs₁
                have h2 : s₂ = σ 0 := le_antisymm hs₂ (le_trans hs₁ hs₁₂)
                subst h1; subst h2
                refine ⟨0, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
                have hx0 : x = σ 0 := le_antisymm hx.2 hx.1
                have hy0 : y = σ 0 := le_antisymm hy.2 hy.1
                subst hx0; subst hy0; simp
              ae_future_causal := fun _ _ =>
                Eventually.of_forall fun s hs => (lt_irrefl (σ 0) (lt_trans hs.1 hs.2)).elim
            }
        | succ k ih =>
            have h1 := ih (le_of_lt hk)
            have h2 := hpiece k hk
            have hc := h1.concat h2 rfl
            have heq : (fun s => if s ≤ σ k then γ_lim s else γ_lim s) = γ_lim := by
              ext s; split_ifs <;> rfl
            rwa [heq] at hc
      have hfull := hcat_k (N + 1) le_rfl
      rwa [hσ0, hσN] at hfull
    have hγ_lim_past_inext : ∀ p : M, ¬ Tendsto γ_lim atBot (nhds p) := by
      intro p hp_tend
      obtain ⟨j₀, i₀, _, hp_src, hdist⟩ := aux.exists_first_shell_ball p
      let B := aux.ball j₀ i₀
      let W_B : Set M := B.e.source ∩ B.e ⁻¹' Metric.ball B.x₀ (B.r / 4)
      have hWB_open : IsOpen W_B :=
        B.e.continuousOn.isOpen_inter_preimage B.e.open_source Metric.isOpen_ball
      have hev_atBot : ∀ᶠ u in atBot, γ_lim u ∈ W_B :=
        hp_tend.eventually (hWB_open.mem_nhds ⟨hp_src, Metric.mem_ball.mpr hdist⟩)
      obtain ⟨U₀, hU₀⟩ := Filter.eventually_atBot.mp hev_atBot
      let d : ℝ := min U₀ (-1)
      have hd_neg : d ≤ 0 := le_trans (min_le_right _ _) (by norm_num)
      let span : ℝ := (M_B j₀ i₀ / B.c₀) * (‖B.timeCovec‖ * B.r) + 2
      have hspan_pos : 0 < span := by
        dsimp only [span]
        have h1 : 0 ≤ (M_B j₀ i₀ / B.c₀) * (‖B.timeCovec‖ * B.r) :=
          mul_nonneg (div_nonneg (le_trans zero_le_one (hMB_ge1 j₀ i₀)) B.hc₀_pos.le)
            (mul_nonneg (norm_nonneg _) B.hr_pos.le)
        linarith
      let c : ℝ := d - span
      have hcd : c ≤ d := by dsimp only [c]; linarith
      have hin_B : ∀ u ∈ Icc c d, γ_lim u ∈ B.e.source ∧ dist (B.e (γ_lim u)) B.x₀ < B.r / 4 := by
        intro u hu
        have hm := hU₀ u (le_trans hu.2 (min_le_left _ _))
        exact ⟨hm.1, Metric.mem_ball.mp hm.2⟩
      have htc_cd := (hMB_prop j₀ i₀ hcd hd_neg hin_B).2
      have htc_upper : B.timeCovec (B.e (γ_lim d)) - B.timeCovec (B.e (γ_lim c)) ≤
          ‖B.timeCovec‖ * B.r := by
        calc B.timeCovec (B.e (γ_lim d)) - B.timeCovec (B.e (γ_lim c))
            ≤ |B.timeCovec (B.e (γ_lim d) - B.e (γ_lim c))| := by
              rw [map_sub]; exact le_abs_self _
          _ ≤ ‖B.timeCovec‖ * ‖B.e (γ_lim d) - B.e (γ_lim c)‖ := B.timeCovec.le_opNorm _
          _ ≤ ‖B.timeCovec‖ * B.r := by
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              rw [← dist_eq_norm]
              calc dist (B.e (γ_lim d)) (B.e (γ_lim c))
                  ≤ dist (B.e (γ_lim d)) B.x₀ + dist B.x₀ (B.e (γ_lim c)) := dist_triangle _ _ _
                _ = dist (B.e (γ_lim d)) B.x₀ + dist (B.e (γ_lim c)) B.x₀ := by
                    rw [dist_comm B.x₀]
                _ ≤ B.r / 4 + B.r / 4 := add_le_add
                    (hin_B d ⟨hcd, le_rfl⟩).2.le (hin_B c ⟨le_rfl, hcd⟩).2.le
                _ ≤ B.r := by linarith [B.hr_pos]
      have hMB_nn : 0 ≤ M_B j₀ i₀ / B.c₀ :=
        div_nonneg (le_trans zero_le_one (hMB_ge1 j₀ i₀)) B.hc₀_pos.le
      have hprod_le := mul_le_mul_of_nonneg_left htc_upper hMB_nn
      have hdc_eq : d - c = span := by dsimp only [c]; ring
      rw [hdc_eq] at htc_cd
      dsimp only [span] at htc_cd
      linarith [htc_cd, hprod_le]
    -- Step 6: Concatenate `γ_lim` (`u ≤ 0`) with `β_fwd` (`u ≥ 0`) from `exists_inextendible_timelike_curve_through dev q'`,
    -- apply `dev.cauchy_property`, and contradict `cauchySlice_isAcausal`!
    obtain ⟨β_fwd, _, _, hβ_fwd_inext, hβ_fwd_zero, _, _, _, _⟩ :=
      exists_inextendible_timelike_curve_through dev q'
    let Γ : ℝ → M := fun u => if u ≤ 0 then γ_lim u else β_fwd u
    have hΓ_seg : ∀ a₀ b₀ : ℝ, a₀ ≤ b₀ →
        IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec a₀ b₀ Γ := by
      intro a₀ b₀ ha₀b₀
      by_cases hb₀ : b₀ ≤ 0
      · have hseg := hγ_lim_seg ha₀b₀ hb₀
        have heq : EqOn Γ γ_lim (Icc a₀ b₀) := fun u hu => by
          dsimp only [Γ]; simp only [le_trans hu.2 hb₀, ↓reduceIte]
        refine {
          le_ab := ha₀b₀
          continuousOn := hseg.continuousOn.congr heq
          locally_lipschitz := fun e he s₁ s₂ has₁ hs₁₂ hs₂b hmaps => by
            have hsub : Icc s₁ s₂ ⊆ Icc a₀ b₀ := Icc_subset_Icc has₁ hs₂b
            obtain ⟨K, hK⟩ := hseg.locally_lipschitz e he s₁ s₂ has₁ hs₁₂ hs₂b
              (fun u hu => heq (hsub hu) ▸ hmaps hu)
            exact ⟨K, lipschitzOnWith_congr_eqOn hK fun u hu =>
              congrArg e (heq (hsub hu))⟩
          ae_future_causal := fun e he => by
            filter_upwards [hseg.ae_future_causal e he] with s hs hs_ioo hs_src
            have hs_icc : s ∈ Icc a₀ b₀ := Ioo_subset_Icc_self hs_ioo
            have hev : Γ =ᶠ[nhds s] γ_lim := by
              filter_upwards [Ioo_mem_nhds hs_ioo.1 hs_ioo.2] with r hr
              exact heq (Ioo_subset_Icc_self hr)
            have hdrv : ∀ μ : Fin 4,
                deriv (fun r => e (Γ r) μ) s = deriv (fun r => e (γ_lim r) μ) s :=
              fun μ => (hev.fun_comp fun q => e q μ).deriv_eq
            rw [heq hs_icc] at hs_src
            simpa only [heq hs_icc, hdrv] using hs hs_ioo hs_src
        }
      · have hb₀_pos : 0 < b₀ := not_le.mp hb₀
        by_cases ha₀ : a₀ ≤ 0
        · have h1 := hγ_lim_seg ha₀ le_rfl
          have h2 := hβ_fwd_inext.segment (a := 0) (b := b₀) hb₀_pos.le
          exact h1.concat h2 (hγ_lim_zero.trans hβ_fwd_zero.symm)
        · have ha₀_pos : 0 < a₀ := not_le.mp ha₀
          have hseg := hβ_fwd_inext.segment (a := a₀) (b := b₀) ha₀b₀
          have heq : EqOn Γ β_fwd (Icc a₀ b₀) := fun u hu => by
            dsimp only [Γ]; simp only [not_le_of_gt (lt_of_lt_of_le ha₀_pos hu.1), ↓reduceIte]
          refine {
            le_ab := ha₀b₀
            continuousOn := hseg.continuousOn.congr heq
            locally_lipschitz := fun e he s₁ s₂ has₁ hs₁₂ hs₂b hmaps => by
              have hsub : Icc s₁ s₂ ⊆ Icc a₀ b₀ := Icc_subset_Icc has₁ hs₂b
              obtain ⟨K, hK⟩ := hseg.locally_lipschitz e he s₁ s₂ has₁ hs₁₂ hs₂b
                (fun u hu => heq (hsub hu) ▸ hmaps hu)
              exact ⟨K, lipschitzOnWith_congr_eqOn hK fun u hu =>
                congrArg e (heq (hsub hu))⟩
            ae_future_causal := fun e he => by
              filter_upwards [hseg.ae_future_causal e he] with s hs hs_ioo hs_src
              have hs_icc : s ∈ Icc a₀ b₀ := Ioo_subset_Icc_self hs_ioo
              have hev : Γ =ᶠ[nhds s] β_fwd := by
                filter_upwards [Ioo_mem_nhds hs_ioo.1 hs_ioo.2] with r hr
                exact heq (Ioo_subset_Icc_self hr)
              have hdrv : ∀ μ : Fin 4,
                  deriv (fun r => e (Γ r) μ) s = deriv (fun r => e (β_fwd r) μ) s :=
                fun μ => (hev.fun_comp fun q => e q μ).deriv_eq
              rw [heq hs_icc] at hs_src
              simpa only [heq hs_icc, hdrv] using hs hs_ioo hs_src
          }
    have hΓ_inext : IsInextendibleCausalCurveAtlas4 dev.atlas dev.gChart dev.timeVec Γ := by
      refine {
        continuous_γ := ?_
        locally_lipschitz := fun e he s₁ s₂ hs₁₂ hmaps =>
          (hΓ_seg s₁ s₂ hs₁₂).locally_lipschitz e he s₁ s₂ le_rfl hs₁₂ le_rfl hmaps
        ae_future_causal := fun e he => ?_
        future_inextendible := fun ⟨p, hp⟩ => ?_
        past_inextendible := fun ⟨p, hp⟩ => ?_
      }
      · rw [continuous_iff_continuousAt]
        intro u
        exact (hΓ_seg (u - 1) (u + 1) (by linarith)).continuousOn.continuousAt
          (Icc_mem_nhds (by linarith) (by linarith))
      · have hae_n : ∀ n : ℕ, ∀ᵐ s : ℝ ∂volume,
            s ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1) → Γ s ∈ e.source →
            let v : Fin 4 → ℝ := fun μ => deriv (fun r => e (Γ r) μ) s
            dotProduct v ((dev.gChart e (e (Γ s))).mulVec v) ≤ 0 ∧
            dotProduct v ((dev.gChart e (e (Γ s))).mulVec (dev.timeVec e (e (Γ s)))) < 0 :=
          fun n => (hΓ_seg (-((n : ℝ) + 1)) ((n : ℝ) + 1)
            (by linarith [Nat.cast_nonneg (α := ℝ) n])).ae_future_causal e he
        filter_upwards [ae_all_iff.mpr hae_n] with s hs hs_src
        obtain ⟨n, hn⟩ := exists_nat_gt |s|
        have habs := abs_lt.mp hn
        exact hs n ⟨by linarith [habs.1], by linarith [habs.2]⟩ hs_src
      · refine hβ_fwd_inext.future_inextendible ⟨p, hp.congr' ?_⟩
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
        dsimp only [Γ]; simp only [not_le_of_gt hu, ↓reduceIte]
      · refine hγ_lim_past_inext p (hp.congr' ?_)
        filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with u hu
        dsimp only [Γ]; simp only [hu, ↓reduceIte]
    obtain ⟨u_hit, hu_hit_sl, _⟩ := dev.cauchy_property Γ hΓ_inext
    by_cases hu_hit_nn : 0 ≤ u_hit
    · -- Case 1: `0 ≤ u_hit`. Concatenate `γ_rep 0` on `[-L_seq 0, 0]` with `β_fwd` on `[0, u_hit]`!
      have hL0_pos : 0 < L_seq 0 := hL_pos 0
      have hseg_left := hγ_rep 0
      have hseg_right := hβ_fwd_inext.segment (a := 0) (b := u_hit) hu_hit_nn
      have hjoin0 : γ_rep 0 0 = β_fwd 0 :=
        ((hrep_end 0).trans (hend_seq 0)).trans hβ_fwd_zero.symm
      have hcat := hseg_left.concat hseg_right hjoin0
      have hlt_tot : -L_seq 0 < u_hit := lt_of_lt_of_le (neg_lt_zero.mpr hL0_pos) hu_hit_nn
      have hstart_sl : (if -L_seq 0 ≤ (0 : ℝ) then γ_rep 0 (-L_seq 0) else β_fwd (-L_seq 0)) ∈
          dev.cauchySlice := by
        simp only [(neg_lt_zero.mpr hL0_pos).le, ↓reduceIte]
        dsimp only [L_seq]
        rw [hrep_start 0]
        exact hsl_seq 0
      have hend_sl : (if u_hit ≤ (0 : ℝ) then γ_rep 0 u_hit else β_fwd u_hit) ∈
          dev.cauchySlice := by
        by_cases h0 : u_hit ≤ 0
        · have hz : u_hit = 0 := le_antisymm h0 hu_hit_nn
          subst hz
          dsimp only [Γ] at hu_hit_sl
          simp only [le_refl, ↓reduceIte, hγ_lim_zero] at hu_hit_sl
          simp only [le_refl, ↓reduceIte, hrep_end 0, hend_seq 0]
          exact hu_hit_sl
        · simp only [h0, ↓reduceIte]
          dsimp only [Γ] at hu_hit_sl
          simpa only [h0, ↓reduceIte] using hu_hit_sl
      exact cauchySlice_isAcausal dev _ hstart_sl _ hend_sl
        ⟨-L_seq 0, u_hit, _, hlt_tot, hcat, rfl, rfl⟩
    · -- Case 2: `u_hit < 0`. Use `exists_open_nbhd_reaching_cauchySlice_of_segment_end`!
      have hu_hit_neg : u_hit < 0 := not_le.mp hu_hit_nn
      have hu_hit_lim_sl : γ_lim u_hit ∈ dev.cauchySlice := by
        dsimp only [Γ] at hu_hit_sl
        simpa only [hu_hit_neg.le, ↓reduceIte] using hu_hit_sl
      have hseg_hit := hγ_lim_seg (by linarith : u_hit - 1 ≤ u_hit) hu_hit_neg.le
      obtain ⟨s₁, ⟨_, hs₁_lt⟩, V_open, hV_open, hs₁_V, hV_reach⟩ :=
        exists_open_nbhd_reaching_cauchySlice_of_segment_end dev
          (by linarith : u_hit - 1 < u_hit) hseg_hit hu_hit_lim_sl
      have hs₁_neg : s₁ < 0 := lt_trans hs₁_lt hu_hit_neg
      -- Pick large `r` such that `-L_seq (Δ r) < s₁` and `γ_hat (Δ r) s₁ ∈ V_open`!
      obtain ⟨m_s, hms_gt⟩ := exists_nat_gt (-s₁)
      have hev_V : ∀ᶠ r in atTop, -L_seq (Δ r) < s₁ ∧ γ_hat (Δ r) s₁ ∈ V_open := by
        have h1 : ∀ᶠ r in atTop, -L_seq (Δ r) < s₁ := by
          filter_upwards [Filter.eventually_ge_atTop m_s] with r hr
          have hm_le : (m_s : ℝ) + 1 ≤ (Δ r : ℝ) + 1 := by
            exact_mod_cast Nat.add_le_add_right (le_trans hr (hΔ_mono.id_le r)) 1
          linarith [hL_gt (Δ r), hm_le, hms_gt]
        have h2 : ∀ᶠ r in atTop, γ_hat (Δ r) s₁ ∈ V_open :=
          (hγ_lim_tend hs₁_neg.le).eventually (hV_open.mem_nhds hs₁_V)
        exact h1.and h2
      obtain ⟨r, hrL_lt, hr_in_V⟩ := hev_V.exists
      rw [hhat_eq hrL_lt.le hs₁_neg.le] at hr_in_V
      obtain ⟨q_sl, hq_sl, hcurv2⟩ := hV_reach _ hr_in_V
      have hseg_r_s1 := (hγ_rep (Δ r)).restrict le_rfl hrL_lt.le hs₁_neg.le
      have hcurv1 : HasFutureCausalCurve4 dev (γ_rep (Δ r) (-L_seq (Δ r))) (γ_rep (Δ r) s₁) :=
        ⟨-L_seq (Δ r), s₁, γ_rep (Δ r), hrL_lt, hseg_r_s1, rfl, rfl⟩
      have htot_curv := hcurv1.trans hcurv2
      have hstart_sl : γ_rep (Δ r) (-L_seq (Δ r)) ∈ dev.cauchySlice := by
        rw [hrep_start (Δ r)]; exact hsl_seq (Δ r)
      exact cauchySlice_isAcausal dev _ hstart_sl _ hq_sl htot_curv
  obtain ⟨B_len, hB_pos, hB_bound⟩ := hbdd_slice
  let K_amb : Set M := {p : M | aux.Ψ_exh p ≤ aux.Ψ_exh q' + B_len}
  refine ⟨B_len, K_amb, hB_pos, aux.isCompact_sublevel_Ψ_exh _,
    by dsimp only [K_amb, mem_ofPred_eq]; linarith,
    fun {a b γ} hγ ha_fut hb_eq => ?_⟩
  have hlen_le : aux.auxLength a b γ ≤ B_len := by
    rcases aux.exists_slice_start_ge_auxLength hγ ha_fut with hzero |
      ⟨a', b', γ', hab', hγ', ha'_sl, hb'_eq, hle'⟩
    · rw [hzero]; exact hB_pos.le
    · exact le_trans hle' (hB_bound hab' hγ' ha'_sl (hb'_eq.trans hb_eq))
  refine ⟨hlen_le, fun s hs => ?_⟩
  have hseg_sb := hγ.restrict hs.1 hs.2 le_rfl
  have hΨ_diff := (aux.causalSegment_aux_props hseg_sb).2.2.2.2.2
  have hadd := aux.auxLength_add_adjacent hs.1 hs.2 hγ
  have hnn_as := (aux.causalSegment_aux_props (hγ.restrict le_rfl hs.1 hs.2)).2.2.2.1
  rw [hb_eq] at hΨ_diff
  have habs := neg_le_of_abs_le hΨ_diff
  dsimp only [K_amb, mem_ofPred_eq]
  linarith [habs, hadd, hnn_as, hlen_le]

/-! ## Section 4. Geodesic Continuation Under Bounded Auxiliary Arc-Length -/

/-- **Unit Timelike Geodesic Endpoint and Velocity Convergence Under Bounded `auxLength`**:
Let `σ : ℝ → M` be a curve on `[u₀, u₁)` (`u₀ < u₁`) taking values in a compact set
`K_amb ⊆ M` such that for every `u ∈ [u₀, u₁)`, `σ` restricts to a future causal segment on
`[u₀, u]` with `aux.auxLength u₀ u σ ≤ B_len`, and in every atlas chart `(e, he)` around any
`u ∈ (u₀, u₁)` with `σ u ∈ e.source`, `e ∘ σ` is locally `C²` and satisfies the geodesic equation
`(e ∘ σ)''^ρ + ∑_{α, β} Γ^ρ_{α β}((e ∘ σ)) (e ∘ σ)'^α (e ∘ σ)'^β = 0` with unit future-timelike
tangent `g_e((e ∘ σ)', (e ∘ σ)') = -1` and `g_e((e ∘ σ)', timeVec e) < 0`.

Then `σ u` converges as `u ↑ u₁` to a unique point `m_lim ∈ K_amb`, and in every compatible
oriented chart `e` with `m_lim ∈ e.source`, `(e ∘ σ)(u) → e m_lim` and `(e ∘ σ)'(u)` converges as
`u ↑ u₁` to a future-timelike unit vector `v_lim` at `e m_lim`. -/
theorem AuxExhaustionData4.unit_timelike_geodesic_tendsto_of_bounded_auxLength
    {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} (aux : AuxExhaustionData4 dev)
    {K_amb : Set M} (hK_amb : IsCompact K_amb)
    {B_len u₀ u₁ : ℝ} (hu₀₁ : u₀ < u₁) {σ : ℝ → M}
    (hσ_K : ∀ u ∈ Ico u₀ u₁, σ u ∈ K_amb)
    (hσ_seg : ∀ u ∈ Ico u₀ u₁,
      IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec u₀ u σ)
    (hσ_len : ∀ u ∈ Ico u₀ u₁, aux.auxLength u₀ u σ ≤ B_len)
    (hσ_geo : ∀ u ∈ Ioo u₀ u₁, ∀ e ∈ dev.atlas.charts, σ u ∈ e.source →
      ∃ δ > 0, Ioo (u - δ) (u + δ) ⊆ Ioo u₀ u₁ ∧
        (∀ r ∈ Ioo (u - δ) (u + δ), σ r ∈ e.source) ∧
        ContDiffOn ℝ 2 (e ∘ σ) (Ioo (u - δ) (u + δ)) ∧
        ∀ r ∈ Ioo (u - δ) (u + δ),
          let q := fun τ => e (σ τ)
          let v : Fin 4 → ℝ := fun α => deriv (fun τ => q τ α) r
          dotProduct v ((dev.gChart e (q r)).mulVec v) = -1 ∧
          dotProduct v ((dev.gChart e (q r)).mulVec (dev.timeVec e (q r))) < 0 ∧
          ∀ ρ : Fin 4,
            deriv (deriv (fun τ => q τ ρ)) r +
              ∑ α : Fin 4, ∑ β : Fin 4,
                christoffel4 (dev.gChart e) (q r) ρ α β * v α * v β = 0) :
    ∃ m_lim ∈ K_amb,
      Tendsto σ (nhdsWithin u₁ (Iio u₁)) (nhds m_lim) ∧
      ∀ (e : OpenPartialHomeomorph M SpacetimePt4),
        IsCompatibleOrientedChart4 dev.atlas e → m_lim ∈ e.source →
        ∃ v_lim : Fin 4 → ℝ,
          Tendsto (e ∘ σ) (nhdsWithin u₁ (Iio u₁)) (nhds (e m_lim)) ∧
          Tendsto (fun u => fun μ : Fin 4 => deriv (fun τ => e (σ τ) μ) u)
            (nhdsWithin u₁ (Iio u₁)) (nhds v_lim) ∧
          dotProduct v_lim ((dev.pullbackMetric e.symm (e m_lim)).mulVec v_lim) = -1 ∧
          dev.pullbackTimePairing e.symm (e m_lim) v_lim < 0 := by
  have : NeBot (nhdsWithin u₁ (Iio u₁)) := nhdsWithin_Iio_neBot le_rfl
  -- Step 1: Monotone bounded `V(u) := aux.auxLength u₀ u σ` on `[u₀, u₁)` forces Cauchy convergence
  -- of `aux.F_aux j i ∘ σ` along `nhdsWithin u₁ (Iio u₁)`!
  let V : ℝ → ℝ := fun u => aux.auxLength u₀ u σ
  have hV_diff : ∀ {u u' : ℝ}, u₀ ≤ u → u ≤ u' → u' < u₁ →
      V u' - V u = aux.auxLength u u' σ := by
    intro u u' hu huu' hu'
    dsimp only [V]
    have hadd := aux.auxLength_add_adjacent hu huu' (hσ_seg u' ⟨le_trans hu huu', hu'⟩)
    linarith
  have hV_mono : ∀ {u u' : ℝ}, u₀ ≤ u → u ≤ u' → u' < u₁ → V u ≤ V u' := by
    intro u u' hu huu' hu'
    have hseg_sub := (hσ_seg u' ⟨le_trans hu huu', hu'⟩).restrict hu huu' le_rfl
    have hnn := (aux.causalSegment_aux_props hseg_sub).2.2.2.1
    linarith [hV_diff hu huu' hu', hnn]
  let S_V : Set ℝ := V '' Ico u₀ u₁
  have hS_ne : S_V.Nonempty := ⟨V u₀, u₀, ⟨le_rfl, hu₀₁⟩, rfl⟩
  have hS_bdd : BddAbove S_V := ⟨B_len, by rintro _ ⟨u, hu, rfl⟩; exact hσ_len u hu⟩
  let L_sup : ℝ := sSup S_V
  have hF_tend : ∀ (j : ℕ) (i : Fin (aux.numBalls j)),
      ∃ w : EuclideanSpace ℝ (Fin 5),
        Tendsto (aux.F_aux j i ∘ σ) (nhdsWithin u₁ (Iio u₁)) (nhds w) := by
    intro j i
    rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨_, ⟨u_ε, hu_ε_ico, rfl⟩, hu_ε_gt⟩ :=
      exists_lt_of_lt_csSup hS_ne (sub_lt_self L_sup (half_pos hε))
    let I_tail : Set ℝ := Ioo u_ε u₁
    have hI_mem : I_tail ∈ nhdsWithin u₁ (Iio u₁) :=
      Ioo_mem_nhdsLT hu_ε_ico.2
    refine ⟨(aux.F_aux j i ∘ σ) '' I_tail, Filter.image_mem_map hI_mem, ?_⟩
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    have hs₁_ico : s₁ ∈ Ico u₀ u₁ := ⟨le_trans hu_ε_ico.1 hs₁.1.le, hs₁.2⟩
    have hs₂_ico : s₂ ∈ Ico u₀ u₁ := ⟨le_trans hu_ε_ico.1 hs₂.1.le, hs₂.2⟩
    have hVs₁ : L_sup - ε / 2 < V s₁ ∧ V s₁ ≤ L_sup :=
      ⟨lt_of_lt_of_le hu_ε_gt (hV_mono hu_ε_ico.1 hs₁.1.le hs₁.2),
       le_csSup hS_bdd ⟨s₁, hs₁_ico, rfl⟩⟩
    have hVs₂ : L_sup - ε / 2 < V s₂ ∧ V s₂ ≤ L_sup :=
      ⟨lt_of_lt_of_le hu_ε_gt (hV_mono hu_ε_ico.1 hs₂.1.le hs₂.2),
       le_csSup hS_bdd ⟨s₂, hs₂_ico, rfl⟩⟩
    dsimp only [Function.comp_apply]
    rw [dist_eq_norm]
    rcases le_total s₁ s₂ with hle | hge
    · have hseg := (hσ_seg s₂ hs₂_ico).restrict hs₁_ico.1 hle le_rfl
      have h1 := (aux.causalSegment_aux_props hseg).2.2.2.2.1 j i
      rw [norm_sub_rev, ← hV_diff hs₁_ico.1 hle hs₂.2] at h1
      linarith [h1, hVs₁.1, hVs₂.2, hε]
    · have hseg := (hσ_seg s₁ hs₁_ico).restrict hs₂_ico.1 hge le_rfl
      have h1 := (aux.causalSegment_aux_props hseg).2.2.2.2.1 j i
      rw [← hV_diff hs₂_ico.1 hge hs₁.2] at h1
      linarith [h1, hVs₂.1, hVs₁.2, hε]
  have hev_K : ∀ᶠ u in nhdsWithin u₁ (Iio u₁), σ u ∈ K_amb := by
    filter_upwards [Ioo_mem_nhdsLT hu₀₁] with u hu
    exact hσ_K u ⟨hu.1.le, hu.2⟩
  obtain ⟨m_lim, hm_K, hm_tend⟩ :=
    aux.tendsto_of_compact_and_tendsto_F_aux hK_amb hev_K hF_tend
  refine ⟨m_lim, hm_K, hm_tend, ?_⟩
  -- Step 2: Single good-ball geodesic velocity Grönwall around `m_lim`!
  obtain ⟨j₀, i₀, _, hm_B_src, hm_B_dist⟩ := aux.exists_first_shell_ball m_lim
  let B := aux.ball j₀ i₀
  let W_B : Set M := B.e.source ∩ B.e ⁻¹' Metric.ball B.x₀ (B.r / 2)
  have hWB_open : IsOpen W_B :=
    B.e.continuousOn.isOpen_inter_preimage B.e.open_source Metric.isOpen_ball
  have hm_WB : m_lim ∈ W_B :=
    ⟨hm_B_src, Metric.mem_ball.mpr (lt_trans hm_B_dist (by linarith [B.hr_pos]))⟩
  have hmem_WB : Ioo u₀ u₁ ∩ σ ⁻¹' W_B ∈ nhdsWithin u₁ (Iio u₁) :=
    Filter.inter_mem (Ioo_mem_nhdsLT hu₀₁) (hm_tend (hWB_open.mem_nhds hm_WB))
  rw [Metric.mem_nhdsWithin_iff] at hmem_WB
  obtain ⟨δ_near, hδnear_pos, hδnear_prop⟩ := hmem_WB
  let u_near : ℝ := max ((u₀ + u₁) / 2) (u₁ - δ_near / 2)
  have hunear_gt : u₀ < u_near := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hunear_lt : u_near < u₁ := max_lt (by linarith) (by linarith)
  have htail_WB : ∀ u ∈ Ico u_near u₁, σ u ∈ W_B := by
    intro u hu
    refine (hδnear_prop ⟨?_, hu.2⟩).2
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : u₁ - δ_near / 2 ≤ u_near := le_max_right _ _
    exact ⟨by linarith [hu.1, h1, hδnear_pos], by linarith [hu.2, hδnear_pos]⟩
  let q : ℝ → SpacetimePt4 := B.e ∘ σ
  -- `q` is `C²` on `Ioo u_near u₁` and satisfies the geodesic ODE of `g_B := dev.gChart B.e`!
  have hq_c2 : ContDiffOn ℝ 2 q (Ioo u_near u₁) := by
    intro u hu
    obtain ⟨δ_u, _, hδu_sub, _, hcd_u, _⟩ :=
      hσ_geo u ⟨lt_trans hunear_gt hu.1, hu.2⟩ B.e B.he (htail_WB u ⟨hu.1.le, hu.2⟩).1
    have hnhds_u : Ioo (u - δ_u) (u + δ_u) ∈ nhds u :=
      Ioo_mem_nhds (by linarith [‹0 < δ_u›]) (by linarith [‹0 < δ_u›])
    exact (hcd_u.contDiffAt hnhds_u).contDiffWithinAt
  have hq_geo : ∀ u ∈ Ioo u_near u₁,
      let v : Fin 4 → ℝ := fun α => deriv (fun τ => q τ α) u
      dotProduct v ((dev.gChart B.e (q u)).mulVec v) = -1 ∧
      dotProduct v ((dev.gChart B.e (q u)).mulVec (dev.timeVec B.e (q u))) < 0 ∧
      ∀ ρ : Fin 4,
        deriv (deriv (fun τ => q τ ρ)) u +
          ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 (dev.gChart B.e) (q u) ρ α β * v α * v β = 0 := by
    intro u hu
    obtain ⟨δ_u, hδu_pos, _, _, _, hgeo_u⟩ :=
      hσ_geo u ⟨lt_trans hunear_gt hu.1, hu.2⟩ B.e B.he (htail_WB u ⟨hu.1.le, hu.2⟩).1
    exact hgeo_u u ⟨by linarith, by linarith⟩
  -- Bound `|christoffel4 (dev.gChart B.e) x ρ α β| ≤ C_Γ` on `closedBall B.x₀ (B.r / 2)`.
  have hcb_sub_tgt : Metric.closedBall B.x₀ (B.r / 2) ⊆ B.e.target :=
    (Metric.closedBall_subset_closedBall (by linarith [B.hr_pos])).trans B.hball_sub
  have hex_CΓ : ∃ C_Γ : ℝ, 0 ≤ C_Γ ∧
      ∀ x ∈ Metric.closedBall B.x₀ (B.r / 2), ∀ ρ α β : Fin 4,
        |christoffel4 (dev.gChart B.e) x ρ α β| ≤ C_Γ := by
    have hinv_cd : ∀ α β : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (dev.gChart B.e x)⁻¹ α β) B.e.target :=
      contDiffOn_inv_matrix4 (fun α β => dev.smooth_g B.e B.he α β)
        fun x hx => ne_of_lt ((dev.vacuum_g B.e B.he).lorentzian.det_neg x hx)
    have hdg_cd : ∀ γ α β : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (pderivE4 γ (fun y => dev.gChart B.e y α β)) B.e.target :=
      fun γ α β => contDiffOn_infty.mpr fun m =>
        contDiffOn_pderivE4 B.e.open_target (n := m)
          ((dev.smooth_g B.e B.he α β).of_le (by simp)) γ
    have hΓ_cont : ContinuousOn
        (fun x => ∑ ρ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          |christoffel4 (dev.gChart B.e) x ρ α β|)
        (Metric.closedBall B.x₀ (B.r / 2)) := by
      refine (continuousOn_finsetSum _ fun ρ _ =>
        continuousOn_finsetSum _ fun α _ =>
          continuousOn_finsetSum _ fun β _ => ?_).mono hcb_sub_tgt
      unfold christoffel4
      exact (continuousOn_const.mul (continuousOn_finsetSum _ fun σ_idx _ =>
        (hinv_cd ρ σ_idx).continuousOn.mul
          (((hdg_cd α β σ_idx).continuousOn.add (hdg_cd β α σ_idx).continuousOn).sub
            (hdg_cd σ_idx α β).continuousOn))).abs
    obtain ⟨x_max, _, hmax⟩ := (isCompact_closedBall B.x₀ (B.r / 2)).exists_isMaxOn
      ⟨B.x₀, Metric.mem_closedBall_self (by linarith [B.hr_pos])⟩ hΓ_cont
    refine ⟨∑ ρ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      |christoffel4 (dev.gChart B.e) x_max ρ α β|,
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _,
      fun x hx ρ α β => ?_⟩
    have hle_sum : |christoffel4 (dev.gChart B.e) x ρ α β| ≤
        ∑ ρ' : Fin 4, ∑ α' : Fin 4, ∑ β' : Fin 4,
          |christoffel4 (dev.gChart B.e) x ρ' α' β'| := by
      have h1 : |christoffel4 (dev.gChart B.e) x ρ α β| ≤
          ∑ β' : Fin 4, |christoffel4 (dev.gChart B.e) x ρ α β'| :=
        Finset.single_le_sum (f := fun β' => |christoffel4 (dev.gChart B.e) x ρ α β'|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ β)
      have h2 : (∑ β' : Fin 4, |christoffel4 (dev.gChart B.e) x ρ α β'|) ≤
          ∑ α' : Fin 4, ∑ β' : Fin 4, |christoffel4 (dev.gChart B.e) x ρ α' β'| :=
        Finset.single_le_sum
          (f := fun α' => ∑ β' : Fin 4, |christoffel4 (dev.gChart B.e) x ρ α' β'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ α)
      have h3 : (∑ α' : Fin 4, ∑ β' : Fin 4, |christoffel4 (dev.gChart B.e) x ρ α' β'|) ≤
          ∑ ρ' : Fin 4, ∑ α' : Fin 4, ∑ β' : Fin 4,
            |christoffel4 (dev.gChart B.e) x ρ' α' β'| :=
        Finset.single_le_sum
          (f := fun ρ' => ∑ α' : Fin 4, ∑ β' : Fin 4,
            |christoffel4 (dev.gChart B.e) x ρ' α' β'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.mem_univ ρ)
      exact le_trans h1 (le_trans h2 h3)
    exact le_trans hle_sum (isMaxOn_iff.mp hmax x hx)
  obtain ⟨C_Γ, hCΓ_nn, hCΓ_le⟩ := hex_CΓ
  -- Pick base point `u_base := (u_near + u₁) / 2 ∈ Ioo u_near u₁`.
  let u_base : ℝ := (u_near + u₁) / 2
  have hubase_in : u_base ∈ Ioo u_near u₁ := ⟨by dsimp [u_base]; linarith, by dsimp [u_base]; linarith⟩
  -- For all `u ∈ [u_base, u₁)`, `∫ s in u_base..u, ‖q'(s)‖ ≤ B_len` because `χ_aux j₀ i₀ = 1` on `W_B`!
  let vel_norm : ℝ → ℝ := fun s =>
    Real.sqrt (∑ α : Fin 4, (deriv (fun τ => q τ α) s) ^ 2)
  have hcoord_c1_deriv : ∀ α : Fin 4,
      ContDiffOn ℝ 1 (deriv (fun τ => q τ α)) (Ioo u_near u₁) := by
    intro α
    have hα_c2 : ContDiffOn ℝ 2 (fun τ => q τ α) (Ioo u_near u₁) :=
      ((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp_contDiffOn hq_c2
    have hfd_c1 : ContDiffOn ℝ 1
        (fderivWithin ℝ (fun τ => q τ α) (Ioo u_near u₁)) (Ioo u_near u₁) :=
      hα_c2.fderivWithin isOpen_Ioo.uniqueDiffOn (m := (1 : ℕ)) (by norm_num)
    have happ_c1 : ContDiffOn ℝ 1
        (fun s => fderivWithin ℝ (fun τ => q τ α) (Ioo u_near u₁) s 1) (Ioo u_near u₁) :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.of_le le_top).comp_contDiffOn hfd_c1
    refine happ_c1.congr fun s hs => ?_
    dsimp only
    rw [fderivWithin_of_isOpen isOpen_Ioo hs, fderiv_apply_one_eq_deriv]
  have hvel_cont : ContinuousOn vel_norm (Ioo u_near u₁) :=
    Real.continuous_sqrt.comp_continuousOn
      (continuousOn_finsetSum _ fun α _ => (hcoord_c1_deriv α).continuousOn.pow 2)
  have hint_vel_le : ∀ u ∈ Ico u_base u₁,
      (∫ s in u_base..u, vel_norm s) ≤ B_len := by
    intro u hu
    have hub_u0 : u₀ ≤ u_base := le_trans hunear_gt.le hubase_in.1.le
    have hseg_bu := (hσ_seg u ⟨le_trans hub_u0 hu.1, hu.2⟩).restrict hub_u0 hu.1 le_rfl
    have hspd_int := (aux.causalSegment_aux_props hseg_bu).2.1
    have hvel_int : IntervalIntegrable vel_norm volume u_base u :=
      (hvel_cont.mono (Icc_subset_Ioo hubase_in.1 hu.2)).intervalIntegrable_of_Icc hu.1
    have h1 : (∫ s in u_base..u, vel_norm s) ≤ aux.auxLength u_base u σ := by
      refine intervalIntegral.integral_mono_on hu.1 hvel_int hspd_int fun s hs => ?_
      have hs_ioo : s ∈ Ioo u_near u₁ := ⟨lt_of_lt_of_le hubase_in.1 hs.1, lt_of_le_of_lt hs.2 hu.2⟩
      have hs_WB := htail_WB s ⟨hs_ioo.1.le, hs_ioo.2⟩
      -- On `Ioo u_near u₁`, `χ_aux j₀ i₀ (σ r) = 1`, so coord `α + 1` of `F_aux j₀ i₀ (σ r)` is `q r α - B.x₀ α`!
      have hF0_diff : DifferentiableAt ℝ (aux.F_aux j₀ i₀ ∘ σ) s := by
        have hev_comp : (aux.F_aux j₀ i₀ ∘ σ) =ᶠ[nhds s]
            ((aux.F_aux j₀ i₀ ∘ B.e.symm) ∘ q) := by
          filter_upwards [Ioo_mem_nhds hs_ioo.1 hs_ioo.2] with r hr
          dsimp only [Function.comp_apply, q]
          rw [B.e.left_inv (htail_WB r ⟨hr.1.le, hr.2⟩).1]
        have hcd1 : ContDiffOn ℝ (1 : ℕ) (aux.F_aux j₀ i₀ ∘ B.e.symm) B.e.target :=
          (aux.hF_smooth_chart j₀ i₀ B.e
            (isCompatibleOrientedChart4_of_mem_atlas dev.atlas B.he)).of_le (by simp)
        have hdF : DifferentiableAt ℝ (aux.F_aux j₀ i₀ ∘ B.e.symm) (q s) :=
          (hcd1.differentiableOn (by norm_num)).differentiableAt
            (B.e.open_target.mem_nhds (hcb_sub_tgt (Metric.ball_subset_closedBall hs_WB.2)))
        have hdq : DifferentiableAt ℝ q s :=
          (hq_c2.differentiableOn (by norm_num)).differentiableAt
            (isOpen_Ioo.mem_nhds hs_ioo)
        exact (hdF.comp s hdq).congr_of_eventuallyEq hev_comp
      have hcoord_F0 : ∀ α : Fin 4,
          (deriv (aux.F_aux j₀ i₀ ∘ σ) s) ⟨α.val + 1, by omega⟩ =
            deriv (fun τ => q τ α) s := by
        intro α
        let pα : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ :=
          EuclideanSpace.proj ⟨α.val + 1, by omega⟩
        have h1_d := (pα.hasFDerivAt.comp_hasDerivAt s hF0_diff.hasDerivAt).deriv
        have hev_α : (pα ∘ (aux.F_aux j₀ i₀ ∘ σ)) =ᶠ[nhds s]
            fun r => q r α - B.x₀ α := by
          filter_upwards [Ioo_mem_nhds hs_ioo.1 hs_ioo.2] with r hr
          have hr_WB := htail_WB r ⟨hr.1.le, hr.2⟩
          have hχr : aux.χ_aux j₀ i₀ (σ r) = 1 :=
            aux.hχ_one_half j₀ i₀ _ hr_WB.1 (le_of_lt (Metric.mem_ball.mp hr_WB.2))
          change aux.F_aux j₀ i₀ (σ r) ⟨α.val + 1, by omega⟩ = _
          rw [aux.hF_chart_coord j₀ i₀ _ α hr_WB.1, hχr, one_mul]
          rfl
        change pα (deriv (aux.F_aux j₀ i₀ ∘ σ) s) = _
        rw [← h1_d, hev_α.deriv_eq, deriv_sub_const]
      have hvel_le_F0 : vel_norm s ≤ ‖deriv (aux.F_aux j₀ i₀ ∘ σ) s‖ := by
        dsimp only [vel_norm]
        rw [EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt ?_
        have hsq : ∀ α : Fin 4,
            (deriv (fun τ => q τ α) s) ^ 2 =
              ‖(deriv (aux.F_aux j₀ i₀ ∘ σ) s) ⟨α.val + 1, by omega⟩‖ ^ 2 := by
          intro α; rw [hcoord_F0 α, Real.norm_eq_abs, sq_abs]
        simp_rw [hsq]
        rw [Fin.sum_univ_four, Fin.sum_univ_five]
        let w5 := deriv (aux.F_aux j₀ i₀ ∘ σ) s
        change ‖w5 1‖ ^ 2 + ‖w5 2‖ ^ 2 + ‖w5 3‖ ^ 2 + ‖w5 4‖ ^ 2 ≤
          ‖w5 0‖ ^ 2 + ‖w5 1‖ ^ 2 + ‖w5 2‖ ^ 2 + ‖w5 3‖ ^ 2 + ‖w5 4‖ ^ 2
        linarith [sq_nonneg ‖w5 0‖]
      -- Compare `‖deriv (aux.F_aux j₀ i₀ ∘ σ) s‖` with `aux.auxSpeed σ s`.
      obtain ⟨J_s, hJs⟩ := aux.hK_cover (σ s)
      have hmem_m : σ s ∈ interior (aux.K_exh (max J_s j₀ + 1)) :=
        interior_mono (aux.K_exh_mono (Nat.add_le_add_right (le_max_left J_s j₀) 1)) hJs
      let u_mid : ℝ := (s + u₁) / 2
      have humid_ico : u_mid ∈ Ico u₀ u₁ :=
        ⟨by dsimp [u_mid]; linarith [hunear_gt, hs_ioo.1, hs_ioo.2],
         by dsimp [u_mid]; linarith [hs_ioo.2]⟩
      have hcont_σ_s : ContinuousAt σ s :=
        (hσ_seg u_mid humid_ico).continuousOn.continuousAt
          (Icc_mem_nhds (lt_trans hunear_gt hs_ioo.1) (by dsimp [u_mid]; linarith [hs_ioo.2]))
      have hspd_m := aux.auxSpeed_eq_finsetSum_of_continuousAt hcont_σ_s hmem_m
      rw [hspd_m]
      have hle1 : ‖deriv (aux.F_aux j₀ i₀ ∘ σ) s‖ ≤
          ∑ i' : Fin (aux.numBalls j₀), ‖deriv (aux.F_aux j₀ i' ∘ σ) s‖ :=
        Finset.single_le_sum (f := fun i' => ‖deriv (aux.F_aux j₀ i' ∘ σ) s‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ i₀)
      have hj₀_mem : j₀ ∈ Finset.range (max J_s j₀ + 2) :=
        Finset.mem_range.mpr (lt_of_le_of_lt (le_max_right J_s j₀) (by omega))
      have hle2 : (∑ i' : Fin (aux.numBalls j₀), ‖deriv (aux.F_aux j₀ i' ∘ σ) s‖) ≤
          ∑ j' ∈ Finset.range (max J_s j₀ + 2),
            ∑ i' : Fin (aux.numBalls j'), ‖deriv (aux.F_aux j' i' ∘ σ) s‖ :=
        Finset.single_le_sum
          (f := fun j' => ∑ i' : Fin (aux.numBalls j'), ‖deriv (aux.F_aux j' i' ∘ σ) s‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hj₀_mem
      exact le_trans hvel_le_F0 (le_trans hle1 hle2)
    have hadd_len := aux.auxLength_add_adjacent hub_u0 hu.1
      (hσ_seg u ⟨le_trans hub_u0 hu.1, hu.2⟩)
    have hnn_pre := (aux.causalSegment_aux_props
      ((hσ_seg u ⟨le_trans hub_u0 hu.1, hu.2⟩).restrict le_rfl hub_u0 hu.1)).2.2.2.1
    have htot_le := hσ_len u ⟨le_trans hub_u0 hu.1, hu.2⟩
    linarith
  -- Step 3: Logarithmic Grönwall on `E_vel s := (∑ α, (q'_α s)^2) + 1` over `[u_base, u₁)`.
  have hcoord_cont_d2 : ∀ α : Fin 4,
      ContinuousOn (deriv (deriv (fun τ => q τ α))) (Ioo u_near u₁) := by
    intro α
    have hfd_c0 : ContDiffOn ℝ (0 : ℕ)
        (fderivWithin ℝ (deriv (fun τ => q τ α)) (Ioo u_near u₁)) (Ioo u_near u₁) :=
      (hcoord_c1_deriv α).fderivWithin isOpen_Ioo.uniqueDiffOn (m := (0 : ℕ)) le_rfl
    have happ_c0 : ContDiffOn ℝ (0 : ℕ)
        (fun s => fderivWithin ℝ (deriv (fun τ => q τ α)) (Ioo u_near u₁) s 1) (Ioo u_near u₁) :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.of_le le_top).comp_contDiffOn hfd_c0
    refine (contDiffOn_zero.mp happ_c0).congr fun s hs => ?_
    dsimp only
    rw [fderivWithin_of_isOpen isOpen_Ioo hs, fderiv_apply_one_eq_deriv]
  let E_vel : ℝ → ℝ := fun s => (∑ α : Fin 4, (deriv (fun τ => q τ α) s) ^ 2) + 1
  have hE_pos : ∀ s : ℝ, 0 < E_vel s := fun s => by
    dsimp only [E_vel]
    linarith [Finset.sum_nonneg fun α (_ : α ∈ (Finset.univ : Finset (Fin 4))) =>
      sq_nonneg (deriv (fun τ => q τ α) s)]
  have hcoord_le_vel : ∀ (s : ℝ) (α : Fin 4), |deriv (fun τ => q τ α) s| ≤ vel_norm s := by
    intro s α
    dsimp only [vel_norm]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (f := fun α' : Fin 4 => (deriv (fun τ => q τ α') s) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ α))
  have hacc_bound : ∀ s ∈ Ioo u_near u₁, ∀ ρ : Fin 4,
      |deriv (deriv (fun τ => q τ ρ)) s| ≤ 16 * C_Γ * (vel_norm s) ^ 2 := by
    intro s hs ρ
    have hge := (hq_geo s hs).2.2 ρ
    have heq_neg : deriv (deriv (fun τ => q τ ρ)) s =
        - ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 (dev.gChart B.e) (q s) ρ α β *
              deriv (fun τ => q τ α) s * deriv (fun τ => q τ β) s := by linarith
    have hqs_cb : q s ∈ Metric.closedBall B.x₀ (B.r / 2) :=
      Metric.ball_subset_closedBall (htail_WB s ⟨hs.1.le, hs.2⟩).2
    rw [heq_neg, abs_neg]
    calc |∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 (dev.gChart B.e) (q s) ρ α β *
              deriv (fun τ => q τ α) s * deriv (fun τ => q τ β) s|
        ≤ ∑ α : Fin 4, ∑ β : Fin 4,
            |christoffel4 (dev.gChart B.e) (q s) ρ α β *
              deriv (fun τ => q τ α) s * deriv (fun τ => q τ β) s| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun α _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _α : Fin 4, ∑ _β : Fin 4, C_Γ * (vel_norm s) * (vel_norm s) := by
          refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ?_
          rw [abs_mul, abs_mul]
          have h1 := mul_le_mul (hCΓ_le (q s) hqs_cb ρ α β) (hcoord_le_vel s α)
            (abs_nonneg _) hCΓ_nn
          exact mul_le_mul h1 (hcoord_le_vel s β) (abs_nonneg _)
            (mul_nonneg hCΓ_nn (Real.sqrt_nonneg _))
      _ = 16 * C_Γ * (vel_norm s) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  let g_drv : ℝ → ℝ := fun s =>
    (∑ α : Fin 4, 2 * deriv (fun τ => q τ α) s * deriv (deriv (fun τ => q τ α)) s) / E_vel s
  have hg_drv_cont : ContinuousOn g_drv (Ioo u_near u₁) := by
    refine ContinuousOn.div
      (continuousOn_finsetSum _ fun α _ =>
        (continuousOn_const.mul (hcoord_c1_deriv α).continuousOn).mul (hcoord_cont_d2 α))
      ((continuousOn_finsetSum _ fun α _ => ((hcoord_c1_deriv α).continuousOn.pow 2)).add
        continuousOn_const)
      fun s _ => (hE_pos s).ne'
  have hlog_deriv : ∀ s ∈ Ioo u_near u₁,
      HasDerivAt (fun r => Real.log (E_vel r)) (g_drv s) s := by
    intro s hs
    have hd_sum : HasDerivAt (fun r => ∑ α : Fin 4, (deriv (fun τ => q τ α) r) ^ 2)
        (∑ α : Fin 4, 2 * deriv (fun τ => q τ α) s * deriv (deriv (fun τ => q τ α)) s) s := by
      refine HasDerivAt.fun_sum fun α _ => ?_
      have hd1 : DifferentiableAt ℝ (deriv (fun τ => q τ α)) s :=
        ((hcoord_c1_deriv α).differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hs)
      have hmul_d : HasDerivAt
          (fun r => deriv (fun τ => q τ α) r * deriv (fun τ => q τ α) r) _ s :=
        hd1.hasDerivAt.mul hd1.hasDerivAt
      convert hmul_d using 1
      · funext r; exact sq _
      · ring
    exact (hd_sum.add_const 1).log (hE_pos s).ne'
  have hg_drv_le : ∀ s ∈ Ioo u_near u₁, g_drv s ≤ 128 * C_Γ * vel_norm s := by
    intro s hs
    dsimp only [g_drv]
    rw [div_le_iff₀ (hE_pos s)]
    have hnum : (∑ α : Fin 4, 2 * deriv (fun τ => q τ α) s *
        deriv (deriv (fun τ => q τ α)) s) ≤ 128 * C_Γ * vel_norm s * (vel_norm s) ^ 2 := by
      calc (∑ α : Fin 4, 2 * deriv (fun τ => q τ α) s * deriv (deriv (fun τ => q τ α)) s)
          ≤ ∑ α : Fin 4, |2 * deriv (fun τ => q τ α) s * deriv (deriv (fun τ => q τ α)) s| :=
            Finset.sum_le_sum fun α _ => le_abs_self _
        _ ≤ ∑ _α : Fin 4, 2 * vel_norm s * (16 * C_Γ * (vel_norm s) ^ 2) := by
            refine Finset.sum_le_sum fun α _ => ?_
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact mul_le_mul
              (mul_le_mul_of_nonneg_left (hcoord_le_vel s α) (by norm_num))
              (hacc_bound s hs α) (abs_nonneg _)
              (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        _ = 128 * C_Γ * vel_norm s * (vel_norm s) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hsq_le_E : (vel_norm s) ^ 2 ≤ E_vel s := by
      dsimp only [vel_norm, E_vel]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun α _ => sq_nonneg _)]
      linarith
    have hcoef_nn : 0 ≤ 128 * C_Γ * vel_norm s :=
      mul_nonneg (mul_nonneg (by norm_num) hCΓ_nn) (Real.sqrt_nonneg _)
    exact le_trans hnum (mul_le_mul_of_nonneg_left hsq_le_E hcoef_nn)
  let B_pos : ℝ := max B_len 0
  let M_E : ℝ := Real.exp (Real.log (E_vel u_base) + 128 * C_Γ * B_pos)
  let M_v : ℝ := Real.sqrt M_E
  have hvel_le_Mv : ∀ u ∈ Ico u_base u₁, vel_norm u ≤ M_v := by
    intro u hu
    have hsub_ioo : uIcc u_base u ⊆ Ioo u_near u₁ := by
      rw [uIcc_of_le hu.1]
      exact Icc_subset_Ioo hubase_in.1 hu.2
    have hg_int : IntervalIntegrable g_drv volume u_base u :=
      (hg_drv_cont.mono (Icc_subset_Ioo hubase_in.1 hu.2)).intervalIntegrable_of_Icc hu.1
    have hv_int : IntervalIntegrable (fun s => 128 * C_Γ * vel_norm s) volume u_base u :=
      ((hvel_cont.mono (Icc_subset_Ioo hubase_in.1 hu.2)).intervalIntegrable_of_Icc
        hu.1).const_mul (128 * C_Γ)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hlog_deriv s (hsub_ioo hs)) hg_int
    have hmono : (∫ s in u_base..u, g_drv s) ≤ ∫ s in u_base..u, 128 * C_Γ * vel_norm s :=
      intervalIntegral.integral_mono_on hu.1 hg_int hv_int fun s hs =>
        hg_drv_le s ⟨lt_of_lt_of_le hubase_in.1 hs.1, lt_of_le_of_lt hs.2 hu.2⟩
    rw [intervalIntegral.integral_const_mul] at hmono
    have hint_le : (∫ s in u_base..u, vel_norm s) ≤ B_pos :=
      le_trans (hint_vel_le u hu) (le_max_left B_len 0)
    have hlog_le : Real.log (E_vel u) ≤ Real.log (E_vel u_base) + 128 * C_Γ * B_pos := by
      have hmul_le := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ 128 * C_Γ)
      linarith [hftc, hmono, hmul_le]
    have hE_le : E_vel u ≤ M_E := by
      rw [← Real.exp_log (hE_pos u)]
      exact Real.exp_le_exp.mpr hlog_le
    dsimp only [M_v, vel_norm]
    refine Real.sqrt_le_sqrt ?_
    have hsum_le : (∑ α : Fin 4, (deriv (fun τ => q τ α) u) ^ 2) ≤ E_vel u := by
      dsimp only [E_vel]; linarith
    exact le_trans hsum_le hE_le
  -- Uniform acceleration bound `|q''_ρ| ≤ 16 * C_Γ * M_v^2` on `(u_base, u₁)` gives Cauchy convergence of `q'`.
  let M_acc : ℝ := 16 * C_Γ * M_v ^ 2
  have hvB_exist : ∀ α : Fin 4, ∃ w : ℝ,
      Tendsto (fun u => deriv (fun τ => q τ α) u) (nhdsWithin u₁ (Iio u₁)) (nhds w) := by
    intro α
    rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    let δ_v : ℝ := ε / (M_acc + 1)
    have hδv_pos : 0 < δ_v := div_pos hε (by dsimp [M_acc]; positivity)
    let u_c : ℝ := max u_base (u₁ - δ_v / 2)
    have huc_lt : u_c < u₁ := max_lt hubase_in.2 (by linarith)
    refine ⟨(fun u => deriv (fun τ => q τ α) u) '' Ioo u_c u₁,
      Filter.image_mem_map (Ioo_mem_nhdsLT huc_lt), ?_⟩
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    have hs₁_ioo : s₁ ∈ Ioo u_base u₁ := ⟨lt_of_le_of_lt (le_max_left _ _) hs₁.1, hs₁.2⟩
    have hs₂_ioo : s₂ ∈ Ioo u_base u₁ := ⟨lt_of_le_of_lt (le_max_left _ _) hs₂.1, hs₂.2⟩
    have hlip_v := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := fun u => deriv (fun τ => q τ α) u) (C := M_acc) (s := Ioo u_base u₁)
      (fun s hs => ((hcoord_c1_deriv α).differentiableOn (by norm_num)).differentiableAt
        (isOpen_Ioo.mem_nhds ⟨lt_trans hubase_in.1 hs.1, hs.2⟩))
      (fun s hs => by
        rw [Real.norm_eq_abs]
        have hs' : s ∈ Ioo u_near u₁ := ⟨lt_trans hubase_in.1 hs.1, hs.2⟩
        have hmv := hvel_le_Mv s ⟨hs.1.le, hs.2⟩
        have hsq : (vel_norm s) ^ 2 ≤ M_v ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hmv 2
        exact le_trans (hacc_bound s hs' α)
          (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 16 * C_Γ)))
      (convex_Ioo u_base u₁) hs₂_ioo hs₁_ioo
    rw [dist_eq_norm, Real.norm_eq_abs] at *
    have hds : |s₁ - s₂| < δ_v := by
      have h1 : u₁ - δ_v / 2 ≤ u_c := le_max_right _ _
      rw [abs_lt]
      exact ⟨by linarith [hs₁.1, hs₂.2, h1], by linarith [hs₂.1, hs₁.2, h1]⟩
    have hM_nn : 0 ≤ M_acc := by dsimp [M_acc]; positivity
    calc |deriv (fun τ => q τ α) s₁ - deriv (fun τ => q τ α) s₂|
        ≤ M_acc * |s₁ - s₂| := hlip_v
      _ ≤ (M_acc + 1) * |s₁ - s₂| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (M_acc + 1) * δ_v := mul_lt_mul_of_pos_left hds (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  choose v_B hvB_tend using hvB_exist
  have hq_tend : Tendsto q (nhdsWithin u₁ (Iio u₁)) (nhds (B.e m_lim)) :=
    (B.e.continuousOn.continuousAt (B.e.open_source.mem_nhds hm_WB.1)).tendsto.comp hm_tend
  -- Verify `g_B(v_B, v_B) = -1` and `g_B(v_B, timeVec B.e (B.e m_lim)) < 0`.
  have hvB_unit : dotProduct v_B ((dev.gChart B.e (B.e m_lim)).mulVec v_B) = -1 := by
    have ht : Tendsto
        (fun u => dotProduct (fun α => deriv (fun τ => q τ α) u)
          ((dev.gChart B.e (q u)).mulVec (fun α => deriv (fun τ => q τ α) u)))
        (nhdsWithin u₁ (Iio u₁))
        (nhds (dotProduct v_B ((dev.gChart B.e (B.e m_lim)).mulVec v_B))) := by
      dsimp only [dotProduct, Matrix.mulVec]
      refine tendsto_finsetSum _ fun α _ => (hvB_tend α).mul
        (tendsto_finsetSum _ fun β _ =>
          (((dev.smooth_g B.e B.he α β).continuousOn.continuousAt
            (B.e.open_target.mem_nhds (B.e.map_source hm_WB.1))).tendsto.comp hq_tend).mul
          (hvB_tend β))
    have hev_m1 : ∀ᶠ u in nhdsWithin u₁ (Iio u₁),
        dotProduct (fun α => deriv (fun τ => q τ α) u)
          ((dev.gChart B.e (q u)).mulVec (fun α => deriv (fun τ => q τ α) u)) = -1 := by
      filter_upwards [Ioo_mem_nhdsLT hunear_lt] with u hu
      exact (hq_geo u hu).1
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hev_m1.mono fun _ h => h.symm))
  have hvB_tp_neg :
      dotProduct v_B ((dev.gChart B.e (B.e m_lim)).mulVec (dev.timeVec B.e (B.e m_lim))) < 0 := by
    have hm_tgt : B.e m_lim ∈ B.e.target := B.e.map_source hm_WB.1
    have ht : Tendsto
        (fun u => dotProduct (fun α => deriv (fun τ => q τ α) u)
          ((dev.gChart B.e (q u)).mulVec (dev.timeVec B.e (q u))))
        (nhdsWithin u₁ (Iio u₁))
        (nhds (dotProduct v_B
          ((dev.gChart B.e (B.e m_lim)).mulVec (dev.timeVec B.e (B.e m_lim))))) := by
      dsimp only [dotProduct, Matrix.mulVec]
      refine tendsto_finsetSum _ fun α _ => (hvB_tend α).mul
        (tendsto_finsetSum _ fun β _ =>
          (((dev.smooth_g B.e B.he α β).continuousOn.continuousAt
            (B.e.open_target.mem_nhds hm_tgt)).tendsto.comp hq_tend).mul
          (((dev.smooth_timeVec B.e B.he β).continuousOn.continuousAt
            (B.e.open_target.mem_nhds hm_tgt)).tendsto.comp hq_tend))
    have hle0 : dotProduct v_B
        ((dev.gChart B.e (B.e m_lim)).mulVec (dev.timeVec B.e (B.e m_lim))) ≤ 0 := by
      refine le_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsLT hunear_lt] with u hu
      exact (hq_geo u hu).2.1.le
    obtain ⟨hunit_props_1, hunit_props_2, _, _⟩ := devUnitTimeVec4_props dev
    obtain ⟨c₀, _, hc₀_pos, _, hcone_B, _⟩ :=
      lorentzian_observer_cone_and_orthProj (dev.vacuum_g B.e B.he).lorentzian hm_tgt
        (hunit_props_2 B.e B.he (B.e m_lim) hm_tgt)
    let vB_pt : SpacetimePt4 := WithLp.toLp 2 v_B
    have hvB_ne : vB_pt ≠ 0 := by
      intro h0
      have hv0 : v_B = 0 := by ext α; exact congrArg (fun w : SpacetimePt4 => w α) h0
      rw [hv0] at hvB_unit
      simp at hvB_unit
    have hdu_le0 : dotProduct (fun μ => vB_pt μ)
        ((dev.gChart B.e (B.e m_lim)).mulVec (devUnitTimeVec4 dev B.e (B.e m_lim))) ≤ 0 := by
      dsimp only [vB_pt, devUnitTimeVec4]
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle0
    have hdu_pos := lt_of_lt_of_le (mul_pos hc₀_pos (norm_pos_iff.mpr hvB_ne))
      (hcone_B vB_pt (by dsimp only [vB_pt]; linarith [hvB_unit]) hdu_le0)
    dsimp only [vB_pt, devUnitTimeVec4] at hdu_pos
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] at hdu_pos
    have hsc_pos : 0 < (Real.sqrt (- dotProduct (dev.timeVec B.e (B.e m_lim))
        ((dev.gChart B.e (B.e m_lim)).mulVec (dev.timeVec B.e (B.e m_lim)))))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr (dev.timelike_timeVec B.e B.he _ hm_tgt)))
    nlinarith [hdu_pos, hsc_pos]
  -- Step 4: Push `v_B` forward to any compatible oriented chart `e` with `m_lim ∈ e.source`.
  intro e he_compat hm_e_src
  have he_tend : Tendsto (e ∘ σ) (nhdsWithin u₁ (Iio u₁)) (nhds (e m_lim)) :=
    (e.continuousOn.continuousAt (e.open_source.mem_nhds hm_e_src)).tendsto.comp hm_tend
  let V_ov : Set SpacetimePt4 := B.e.symm ⁻¹' e.source ∩ B.e.target
  have hVov_open : IsOpen V_ov := by
    rw [show V_ov = B.e.target ∩ B.e.symm ⁻¹' e.source from inter_comm _ _]
    exact B.e.continuousOn_symm.isOpen_inter_preimage B.e.open_target e.open_source
  have hm_Vov : B.e m_lim ∈ V_ov :=
    ⟨by simpa only [mem_preimage, B.e.left_inv hm_WB.1] using hm_e_src,
      B.e.map_source hm_WB.1⟩
  let Φ_tr : SpacetimePt4 → SpacetimePt4 := e ∘ B.e.symm
  have hΦ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ_tr V_ov := he_compat.contDiff_from_atlas B.e B.he
  let v_lim : Fin 4 → ℝ := (jacMatrix4 Φ_tr (B.e m_lim)).mulVec v_B
  -- Coordinate derivative `(e ∘ σ)'` equals `(jacMatrix4 Φ_tr (q u)).mulVec (q' u)` near `u₁`.
  have hev_deriv_e : ∀ᶠ u in nhdsWithin u₁ (Iio u₁),
      ∀ μ : Fin 4,
        deriv (fun τ => e (σ τ) μ) u =
          ((jacMatrix4 Φ_tr (q u)).mulVec (fun α => deriv (fun τ => q τ α) u)) μ := by
    have hev_all : ∀ᶠ u in nhdsWithin u₁ (Iio u₁),
        u ∈ Ioo u_near u₁ ∧ σ u ∈ W_B ∩ e.source :=
      (eventually_mem_set.mpr (Ioo_mem_nhdsLT hunear_lt)).and
        (hm_tend.eventually ((hWB_open.inter e.open_source).mem_nhds ⟨hm_WB, hm_e_src⟩))
    rw [eventually_nhdsWithin_iff] at hev_all ⊢
    filter_upwards [eventually_eventually_nhds.mpr hev_all] with u hu hu_lt
    have hu_now : u ∈ Ioo u_near u₁ ∧ σ u ∈ W_B ∩ e.source := hu.self_of_nhds hu_lt
    intro μ
    have hev_eq : (fun τ => e (σ τ) μ) =ᶠ[nhds u] (fun τ => Φ_tr (q τ) μ) := by
      have hev_lt : ∀ᶠ τ in nhds u, τ < u₁ := isOpen_Iio.mem_nhds hu_lt
      filter_upwards [hu, hev_lt] with τ hτ hτ_lt
      dsimp only [Φ_tr, q, Function.comp_apply]
      rw [B.e.left_inv (hτ hτ_lt).2.1.1]
    rw [hev_eq.deriv_eq]
    have hqu_Vov : q u ∈ V_ov :=
      ⟨by simpa only [q, Function.comp_apply, mem_preimage, B.e.left_inv hu_now.2.1.1]
          using hu_now.2.2,
        B.e.map_source hu_now.2.1.1⟩
    let pμ : SpacetimePt4 →L[ℝ] ℝ := EuclideanSpace.proj μ
    have hΦμ_diff : DifferentiableAt ℝ (fun y => Φ_tr y μ) (q u) :=
      (((pμ.contDiff.of_le le_top).comp_contDiffOn hΦ_cd).differentiableOn
        (by simp)).differentiableAt (hVov_open.mem_nhds hqu_Vov)
    have hdq : DifferentiableAt ℝ q u :=
      (hq_c2.differentiableOn (by norm_num)).differentiableAt
        (isOpen_Ioo.mem_nhds hu_now.1)
    have hcomp_d : HasDerivAt (fun τ => Φ_tr (q τ) μ)
        (fderiv ℝ (fun y => Φ_tr y μ) (q u) (deriv q u)) u :=
      hΦμ_diff.hasFDerivAt.comp_hasDerivAt u hdq.hasDerivAt
    rw [hcomp_d.deriv]
    have hsum_dq : deriv q u = ∑ α : Fin 4, (deriv (fun τ => q τ α) u) • basisE4 α := by
      conv_lhs => rw [spacetimePt4_eq_sum_basisE4 (deriv q u)]
      refine Finset.sum_congr rfl fun α _ => ?_
      congr 1
      exact ((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u
        hdq.hasDerivAt).deriv.symm
    rw [hsum_dq, map_sum]
    dsimp only [Matrix.mulVec, dotProduct, jacMatrix4, pderivE4]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_smul, smul_eq_mul, Matrix.of_apply, mul_comm]
  have hv_e_tend : Tendsto (fun u => fun μ : Fin 4 => deriv (fun τ => e (σ τ) μ) u)
      (nhdsWithin u₁ (Iio u₁)) (nhds v_lim) := by
    rw [tendsto_pi_nhds]
    intro μ
    have ht_rhs : Tendsto
        (fun u => ((jacMatrix4 Φ_tr (q u)).mulVec (fun α => deriv (fun τ => q τ α) u)) μ)
        (nhdsWithin u₁ (Iio u₁)) (nhds (v_lim μ)) := by
      dsimp only [v_lim, Matrix.mulVec, dotProduct, jacMatrix4, Matrix.of_apply]
      refine tendsto_finsetSum _ fun α _ => ?_
      have hpd_cd : ContDiffOn ℝ (0 : ℕ) (pderivE4 α (fun y => Φ_tr y μ)) V_ov :=
        contDiffOn_pderivE4 hVov_open (n := (0 : ℕ))
          (((EuclideanSpace.proj μ : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp_contDiffOn
            (hΦ_cd.of_le (by simp))) α
      exact (((contDiffOn_zero.mp hpd_cd).continuousAt
        (hVov_open.mem_nhds hm_Vov)).tendsto.comp hq_tend).mul (hvB_tend α)
    exact ht_rhs.congr' (by filter_upwards [hev_deriv_e] with u hu; exact (hu μ).symm)
  -- Inverse transition identity `(jacMatrix4 (B.e ∘ e.symm) (e m_lim)).mulVec v_lim = v_B`.
  let U_ov_e : Set SpacetimePt4 := e.symm ⁻¹' B.e.source ∩ e.target
  have hUove_open : IsOpen U_ov_e := by
    rw [show U_ov_e = e.target ∩ e.symm ⁻¹' B.e.source from inter_comm _ _]
    exact e.continuousOn_symm.isOpen_inter_preimage e.open_target B.e.open_source
  have hm_Uove : e m_lim ∈ U_ov_e :=
    ⟨by simpa only [mem_preimage, e.left_inv hm_e_src] using hm_WB.1,
      e.map_source hm_e_src⟩
  let Ψ_tr : SpacetimePt4 → SpacetimePt4 := B.e ∘ e.symm
  have hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_tr U_ov_e := he_compat.contDiff_to_atlas B.e B.he
  have hinv_mulVec : (jacMatrix4 Ψ_tr (e m_lim)).mulVec v_lim = v_B := by
    have hΦ_diff : DifferentiableAt ℝ Φ_tr (B.e m_lim) :=
      (hΦ_cd.differentiableOn (by simp)).differentiableAt
        (hVov_open.mem_nhds hm_Vov)
    have hΨ_diff : DifferentiableAt ℝ Ψ_tr (e m_lim) :=
      (hΨ_cd.differentiableOn (by simp)).differentiableAt
        (hUove_open.mem_nhds hm_Uove)
    have hΦ_at : Φ_tr (B.e m_lim) = e m_lim := by
      dsimp only [Φ_tr, Function.comp_apply]; rw [B.e.left_inv hm_WB.1]
    have hev_id : (Ψ_tr ∘ Φ_tr) =ᶠ[nhds (B.e m_lim)] id := by
      have hV'_open : IsOpen (V_ov ∩ Φ_tr ⁻¹' e.target) :=
        hΦ_cd.continuousOn.isOpen_inter_preimage hVov_open e.open_target
      have hm_V' : B.e m_lim ∈ V_ov ∩ Φ_tr ⁻¹' e.target :=
        ⟨hm_Vov, by simp only [mem_preimage, hΦ_at, e.map_source hm_e_src]⟩
      filter_upwards [hV'_open.mem_nhds hm_V'] with y hy
      dsimp only [Ψ_tr, Φ_tr, Function.comp_apply, id_eq]
      rw [e.left_inv hy.1.1, B.e.right_inv hy.1.2]
    ext ρ
    let pρ : SpacetimePt4 →L[ℝ] ℝ := EuclideanSpace.proj ρ
    have hfderiv_id :
        pρ.comp ((fderiv ℝ Ψ_tr (e m_lim)).comp (fderiv ℝ Φ_tr (B.e m_lim))) = pρ := by
      have hcomp_fd : (fderiv ℝ Ψ_tr (e m_lim)).comp (fderiv ℝ Φ_tr (B.e m_lim)) =
          ContinuousLinearMap.id ℝ SpacetimePt4 := by
        have h1 : HasFDerivAt (Ψ_tr ∘ Φ_tr)
            ((fderiv ℝ Ψ_tr (e m_lim)).comp (fderiv ℝ Φ_tr (B.e m_lim))) (B.e m_lim) := by
          have hΨ_fd : HasFDerivAt Ψ_tr (fderiv ℝ Ψ_tr (e m_lim)) (Φ_tr (B.e m_lim)) := by
            rw [hΦ_at]; exact hΨ_diff.hasFDerivAt
          exact hΨ_fd.comp (B.e m_lim) hΦ_diff.hasFDerivAt
        have h2 : HasFDerivAt (Ψ_tr ∘ Φ_tr)
            (ContinuousLinearMap.id ℝ SpacetimePt4) (B.e m_lim) :=
          (hasFDerivAt_id (B.e m_lim)).congr_of_eventuallyEq hev_id
        exact h1.unique h2
      rw [hcomp_fd]; rfl
    let wB : SpacetimePt4 := ∑ α : Fin 4, v_B α • basisE4 α
    have hrhs_ρ : pρ wB = v_B ρ := by
      dsimp only [wB, pρ]
      rw [map_sum]
      simp [basisE4]
    rw [← hrhs_ρ, ← ContinuousLinearMap.ext_iff.mp hfderiv_id wB]
    dsimp only [ContinuousLinearMap.comp_apply, wB]
    rw [map_sum]
    have hΦ_sum : ∑ x : Fin 4, (fderiv ℝ Φ_tr (B.e m_lim)) (v_B x • basisE4 x) =
        ∑ μ : Fin 4, v_lim μ • basisE4 μ := by
      conv_lhs =>
        arg 2; ext α
        rw [spacetimePt4_eq_sum_basisE4 ((fderiv ℝ Φ_tr (B.e m_lim)) (v_B α • basisE4 α))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      dsimp only [v_lim, Matrix.mulVec, dotProduct, jacMatrix4, Matrix.of_apply, pderivE4]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_smul]
      have hpμ : ((fderiv ℝ Φ_tr (B.e m_lim)) (basisE4 α)) μ =
          fderiv ℝ (fun y => Φ_tr y μ) (B.e m_lim) (basisE4 α) := by
        let pμ : SpacetimePt4 →L[ℝ] ℝ := EuclideanSpace.proj μ
        exact (pμ.hasFDerivAt.comp (B.e m_lim) hΦ_diff.hasFDerivAt).fderiv.symm ▸ rfl
      rw [PiLp.smul_apply, smul_eq_mul, hpμ, mul_comm]
    rw [hΦ_sum, map_sum, map_sum]
    dsimp only [Matrix.mulVec, dotProduct, jacMatrix4, Matrix.of_apply, pderivE4]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_smul, map_smul, smul_eq_mul]
    have hpρ : pρ ((fderiv ℝ Ψ_tr (e m_lim)) (basisE4 μ)) =
        fderiv ℝ (fun y => Ψ_tr y ρ) (e m_lim) (basisE4 μ) :=
      (pρ.hasFDerivAt.comp (e m_lim) hΨ_diff.hasFDerivAt).fderiv.symm ▸ rfl
    rw [hpρ, mul_comm]
  -- Evaluate `pullbackMetric` and `pullbackTimePairing` of `e.symm` at `(e m_lim, v_lim)`.
  have hpm_eq := pullbackMetric_eq_chart_pullback dev he_compat e.open_target Subset.rfl
    (fun _ _ => rfl) (e.map_source hm_e_src) B.he (by rw [e.left_inv hm_e_src]; exact hm_WB.1)
  have hpt_eq := pullbackTimePairing_eq_chart_pullback dev he_compat e.open_target Subset.rfl
    (fun _ _ => rfl) (e.map_source hm_e_src) B.he (by rw [e.left_inv hm_e_src]; exact hm_WB.1)
    v_lim
  have hΨ_at : Ψ_tr (e m_lim) = B.e m_lim := by
    dsimp only [Ψ_tr, Function.comp_apply]; rw [e.left_inv hm_e_src]
  refine ⟨v_lim, he_tend, hv_e_tend, ?_, ?_⟩
  · rw [hpm_eq, ← pullbackSym2Field4_quad_eq]
    change dotProduct ((jacMatrix4 Ψ_tr (e m_lim)).mulVec v_lim)
      ((dev.gChart B.e (Ψ_tr (e m_lim))).mulVec ((jacMatrix4 Ψ_tr (e m_lim)).mulVec v_lim)) = -1
    rw [hinv_mulVec, hΨ_at]
    exact hvB_unit
  · rw [hpt_eq]
    change dotProduct ((jacMatrix4 Ψ_tr (e m_lim)).mulVec v_lim)
      ((dev.gChart B.e (Ψ_tr (e m_lim))).mulVec (dev.timeVec B.e (Ψ_tr (e m_lim)))) < 0
    rw [hinv_mulVec, hΨ_at]
    exact hvB_tp_neg

end TruthMines.VacuumShrinkingEndContinuation

end


